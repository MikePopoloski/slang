//------------------------------------------------------------------------------
// DiagnosticEngine.cpp
// Primary interface for managing diagnostic reporting
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/diagnostics/DiagnosticEngine.h"

#include <algorithm>
#include <fmt/args.h>

#include "slang/diagnostics/DiagArgFormatter.h"
#include "slang/diagnostics/DiagnosticClient.h"
#include "slang/diagnostics/MetaDiags.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/text/Glob.h"
#include "slang/text/Path.h"
#include "slang/text/SourceManager.h"
#include "slang/util/SmallMap.h"
#include "slang/util/String.h"

namespace fs = std::filesystem;

namespace slang {

// These are defined in the generated DiagCode.cpp file.
std::string_view getDefaultMessage(DiagCode code);
DiagnosticSeverity getDefaultSeverity(DiagCode code);
std::string_view getDefaultOptionName(DiagCode code);
std::span<const DiagCode> findDiagsFromOptionName(std::string_view name);
const DiagGroup* findDefaultDiagGroup(std::string_view name);

DiagnosticEngine::SymbolPathCB DiagnosticEngine::defaultSymbolPathCB;
DiagnosticEngine::FormatterMap DiagnosticEngine::defaultFormatters;

DiagnosticEngine::DiagnosticEngine(const SourceManager& sourceManager) :
    sourceManager(sourceManager), symbolPathCB(defaultSymbolPathCB), formatters(defaultFormatters) {
}

DiagnosticEngine::~DiagnosticEngine() = default;

void DiagnosticEngine::addClient(const std::shared_ptr<DiagnosticClient>& client) {
    client->setEngine(*this);
    clients.push_back(client);
}

void DiagnosticEngine::removeClient(const std::shared_ptr<DiagnosticClient>& client) {
    std::erase(clients, client);
}

void DiagnosticEngine::clearClients() {
    clients.clear();
}

void DiagnosticEngine::clearCounts() {
    numErrors = 0;
    numWarnings = 0;
    clients.clear();
}

void DiagnosticEngine::setSeverity(DiagCode code, DiagnosticSeverity severity) {
    severityTable[code] = severity;
}

void DiagnosticEngine::setBaselineSeverity(DiagCode code, DiagnosticSeverity severity) {
    baselineSeverityTable[code] = severity;
    severityTable[code] = severity;
}

DiagnosticSeverity DiagnosticEngine::getSeverity(DiagCode code, SourceLocation location) const {
    // Check if we have an in-source severity configured.
    if (auto sev = findMappedSeverity(code, location); sev.has_value())
        return *sev;

    // Check per-buffer warning state from compilation unit listing options.
    bool overrideWarnAsError = false;
    if (auto sev = findPerBufferSeverity(code, location, overrideWarnAsError); sev.has_value())
        return *sev;

    if (auto it = severityTable.find(code); it != severityTable.end()) {
        auto sev = it->second;
        if (sev == DiagnosticSeverity::Warning && overrideWarnAsError)
            return DiagnosticSeverity::Error;
        return sev;
    }

    auto result = getDefaultSeverity(code);
    switch (result) {
        case DiagnosticSeverity::Ignored:
            break;
        case DiagnosticSeverity::Note:
            if (ignoreAllNotes)
                return DiagnosticSeverity::Ignored;
            break;
        case DiagnosticSeverity::Warning:
            if (ignoreAllWarnings)
                return DiagnosticSeverity::Ignored;
            if (warningsAsErrors || overrideWarnAsError)
                return DiagnosticSeverity::Error;
            break;
        case DiagnosticSeverity::Error:
            if (errorsAsFatal)
                return DiagnosticSeverity::Fatal;
            break;
        case DiagnosticSeverity::Fatal:
            if (fatalsAsErrors)
                return DiagnosticSeverity::Error;
            break;
    }
    return result;
}

bool DiagnosticEngine::isEnabledAnywhere(DiagCode code) const {
    if (getSeverity(code, SourceLocation::NoLocation) != DiagnosticSeverity::Ignored)
        return true;

    if (auto it = diagMappings.find(code); it != diagMappings.end()) {
        for (auto& [_, mappings] : it->second) {
            for (auto& mapping : mappings) {
                if (mapping.severity && *mapping.severity != DiagnosticSeverity::Ignored)
                    return true;
            }
        }
    }

    const bool isDefaultWarning = getDefaultSeverity(code) == DiagnosticSeverity::Warning;
    for (auto& [_, options] : perBufferSeverity) {
        if (auto it = options.overrides.find(code); it != options.overrides.end()) {
            if (it->second != DiagnosticSeverity::Ignored)
                return true;
        }
        else if (isDefaultWarning && options.enableAll && !options.ignoreAll) {
            return true;
        }
    }

    return false;
}

void DiagnosticEngine::setMessage(DiagCode code, const std::string& message) {
    messageTable[code] = message;
}

std::string_view DiagnosticEngine::getMessage(DiagCode code) const {
    if (auto it = messageTable.find(code); it != messageTable.end())
        return it->second;
    return getDefaultMessage(code);
}

std::string_view DiagnosticEngine::getOptionName(DiagCode code) const {
    return getDefaultOptionName(code);
}

std::span<const DiagCode> DiagnosticEngine::findFromOptionName(std::string_view optionName) const {
    return findDiagsFromOptionName(optionName);
}

const DiagGroup* DiagnosticEngine::findDiagGroup(std::string_view name) const {
    return findDefaultDiagGroup(name);
}

void DiagnosticEngine::clearMappings() {
    severityTable.clear();
    baselineSeverityTable.clear();
    messageTable.clear();
}

void DiagnosticEngine::clearMappings(DiagnosticSeverity severity) {
    erase_if(severityTable, [severity](auto& pair) { return pair.second == severity; });
    erase_if(baselineSeverityTable, [severity](auto& pair) { return pair.second == severity; });
}

std::error_code DiagnosticEngine::addIgnorePaths(std::string_view pattern) {
    std::error_code ec;
    if (pattern.starts_with("..."sv)) {
        ignoreWarnPatterns.emplace_back(pattern);
        return ec;
    }

    if (auto p = canonicalizePath(fs::path(pattern)))
        ignoreWarnPatterns.emplace_back(std::move(*p));
    else
        ec = p.error();

    return ec;
}

std::error_code DiagnosticEngine::addIgnoreMacroPaths(std::string_view pattern) {
    std::error_code ec;
    if (pattern.starts_with("..."sv)) {
        ignoreMacroWarnPatterns.emplace_back(pattern);
        return ec;
    }

    if (auto p = canonicalizePath(fs::path(pattern)))
        ignoreMacroWarnPatterns.emplace_back(std::move(*p));
    else
        ec = p.error();

    return ec;
}

void DiagnosticEngine::setWaiverManager(std::shared_ptr<WaiverManager> manager) {
    waiverManager = std::move(manager);
}

// Checks that all of the given ranges are in the same macro argument expansion as `loc`
static bool checkMacroArgRanges(const DiagnosticEngine& engine, SourceLocation loc,
                                std::span<const SourceRange> ranges) {
    const SourceManager& sm = engine.getSourceManager();
    if (!sm.isMacroArgLoc(loc))
        return false;

    loc = sm.getExpansionLoc(loc);

    SmallVector<SourceRange, 8> mappedRanges;
    engine.mapSourceRanges(loc, ranges, mappedRanges, false);

    if (ranges.size() > mappedRanges.size())
        return false;

    for (auto& range : mappedRanges) {
        SLANG_ASSERT(range.start().buffer() == loc.buffer());
        SLANG_ASSERT(range.end().buffer() == loc.buffer());

        if (loc < range.start() || loc >= range.end())
            return false;
    }

    return true;
}

void DiagnosticEngine::issue(const Diagnostic& diagnostic) {
    if (issuedOverLimitErr)
        return;

    const DiagnosticSeverity severity = getSeverity(diagnostic.code, diagnostic.location);
    if (severity == DiagnosticSeverity::Ignored)
        return;

    // A diagnostic suppressed by path or waived is never shown,
    // so it must not count toward the error limit.
    auto info = getReportedDiag(diagnostic);
    if (!info)
        return;

    const bool isError = severity == DiagnosticSeverity::Error ||
                         severity == DiagnosticSeverity::Fatal;
    if (isError && errorLimit && numErrors >= errorLimit) {
        Diagnostic diag(diag::TooManyErrors, SourceLocation::NoLocation);
        ReportedDiagnostic report(diag, DiagnosticSeverity::Fatal);
        report.location = diag.location;
        report.formattedMessage = formatMessage(diag);
        for (auto& client : clients)
            client->report(report);
        issuedOverLimitErr = true;
        return;
    }

    ReportedDiagnostic report(std::move(*info), severity);

    for (const Diagnostic& note : diagnostic.notes) {
        // Notes shouldn't have subnotes. We should change this shape too eventually, unless we
        // want to support that.
        SLANG_ASSERT(note.notes.empty());

        // Notes are ignored if location is "NoLocation" since they frequently make no
        // sense without location information.
        if (note.location == SourceLocation::NoLocation && !note.code.showNoteWithNoLocation())
            continue;

        auto noteSeverity = getSeverity(note.code, note.location);
        if (noteSeverity == DiagnosticSeverity::Ignored)
            continue;

        SLANG_ASSERT(noteSeverity == DiagnosticSeverity::Note);

        auto noteInfo = getReportedDiag(note);
        SLANG_ASSERT(noteInfo);
        report.notes.emplace_back(std::move(*noteInfo));
    }

    for (auto& client : clients)
        client->report(report);

    if (severity == DiagnosticSeverity::Warning)
        numWarnings++;
    else if (isError)
        numErrors++;
}

void DiagnosticEngine::issue(const Diagnostics& diagnostics) {
    for (auto& diag : diagnostics)
        issue(diag);
}

std::optional<ReportedDiagnosticInfo> DiagnosticEngine::getReportedDiag(
    const Diagnostic& diagnostic) {
    // Walk out until we find a location for this diagnostic that isn't inside a macro.
    SmallVector<SourceLocation, 8> expansionLocs;
    SourceLocation loc = diagnostic.location;
    bool showIncludeStack = false;

    if (loc != SourceLocation::NoLocation) {
        while (sourceManager.isMacroLoc(loc)) {
            SourceLocation prevLoc = loc;
            if (sourceManager.isMacroArgLoc(loc))
                expansionLocs.push_back(sourceManager.getExpansionLoc(loc));
            else
                expansionLocs.push_back(loc);

            loc = sourceManager.getMacroCallerLoc(loc);

            if (checkMacroArgRanges(*this, prevLoc, diagnostic.ranges))
                expansionLocs.clear();
        }

        showIncludeStack = reportedIncludeStack.emplace(loc.buffer()).second;

        auto checkSuppressed = [&](const std::vector<std::string>& patterns,
                                   SourceLocation location) {
            if (patterns.empty())
                return false;

            auto canonicalPath = sourceManager.getCanonicalPath(location);
            for (auto& pattern : patterns) {
                if (svGlobMatches(canonicalPath, pattern))
                    return true;
            }
            return false;
        };

        if (getDefaultSeverity(diagnostic.code) == DiagnosticSeverity::Warning) {
            if (checkSuppressed(ignoreWarnPatterns, loc))
                return std::nullopt;

            if (!expansionLocs.empty() && !ignoreMacroWarnPatterns.empty()) {
                auto originalLoc = sourceManager.getFullyOriginalLoc(expansionLocs.front());

                if (checkSuppressed(ignoreMacroWarnPatterns, originalLoc))
                    return std::nullopt;
            }
        }

        if (waiverManager && (getDefaultSeverity(diagnostic.code) != DiagnosticSeverity::Note) &&
            waiverManager->shouldWaive(diagnostic, loc, sourceManager, *this)) {
            return std::nullopt;
        }
    }

    ReportedDiagnosticInfo report(diagnostic);
    report.expansionLocs = std::move(expansionLocs);
    report.ranges = diagnostic.ranges;
    report.location = loc;
    report.formattedMessage = formatMessage(diagnostic);
    report.shouldShowIncludeStack = showIncludeStack;
    return report;
}

const DiagnosticEngine::FormatterMap& DiagnosticEngine::getFormatters() const {
    if (formatters.empty())
        formatters = defaultFormatters;
    return formatters;
}

std::string DiagnosticEngine::formatMessage(const Diagnostic& diag) const {
    // If we have no arguments, the format string is the entire message.
    if (diag.args.empty())
        return std::string(getMessage(diag.code));

    // Let each formatter have a look at the diagnostic before we begin.
    if (formatters.empty())
        formatters = defaultFormatters;

    for (auto& [key, formatter] : formatters)
        formatter->startMessage(diag);

    // Dynamically build up the list of arguments to pass to the formatting routines.
    fmt::dynamic_format_arg_store<fmt::format_context> args;
    for (auto& arg : diag.args) {
        // Unwrap the argument type (stored as a variant).
        std::visit(
            [&](auto&& t) {
                using T = std::decay_t<decltype(t)>;
                if constexpr (std::is_same_v<Diagnostic::CustomArgType, T>) {
                    args.push_back(formatArg(t));
                }
                else if constexpr (std::is_same_v<ConstantValue, T>) {
                    if (t.isReal())
                        args.push_back(double(t.real()));
                    else if (t.isShortReal())
                        args.push_back(float(t.shortReal()));
                    else
                        args.push_back(t.toString());
                }
                else {
                    args.push_back(t);
                }
            },
            arg);
    }

    return fmt::vformat(getMessage(diag.code), args);
}

std::string DiagnosticEngine::formatArg(const Diagnostic::CustomArgType& arg) const {
    getFormatters();
    if (auto it = formatters.find(arg.first); it != formatters.end())
        return it->second->format(arg.second);

    SLANG_THROW(std::runtime_error("No diagnostic formatter for type"));
}

std::string DiagnosticEngine::formatArg(const Diagnostic::Arg& arg) const {
    return std::visit(
        [&](auto&& t) {
            using T = std::decay_t<decltype(t)>;
            if constexpr (std::is_same_v<Diagnostic::CustomArgType, T>) {
                return formatArg(t);
            }
            else if constexpr (std::is_same_v<ConstantValue, T>) {
                if (t.isReal())
                    return fmt::to_string(double(t.real()));
                else if (t.isShortReal())
                    return fmt::to_string(float(t.shortReal()));
                else
                    return t.toString();
            }
            else {
                return fmt::to_string(t);
            }
        },
        arg);
}

// Walks up a chain of macro argument expansions and collects their buffer IDs.
static void getMacroArgExpansions(const SourceManager& sm, SourceLocation loc, bool isStart,
                                  SmallVectorBase<BufferID>& results) {
    while (sm.isMacroLoc(loc)) {
        if (sm.isMacroArgLoc(loc)) {
            results.push_back(loc.buffer());
            loc = sm.getOriginalLoc(loc);
        }
        else {
            auto range = sm.getExpansionRange(loc);
            loc = isStart ? range.start() : range.end();
        }
    }
}

// Finds all macro argument expansions that are common in both start and end.
static void getCommonMacroArgExpansions(const SourceManager& sm, SourceLocation start,
                                        SourceLocation end, std::vector<BufferID>& results) {
    SmallVector<BufferID> startArgExpansions;
    SmallVector<BufferID> endArgExpansions;
    getMacroArgExpansions(sm, start, true, startArgExpansions);
    getMacroArgExpansions(sm, end, false, endArgExpansions);
    std::ranges::stable_sort(startArgExpansions);
    std::ranges::stable_sort(endArgExpansions);

    std::ranges::set_intersection(startArgExpansions, endArgExpansions,
                                  std::back_inserter(results));
}

// Recursively tries to find an expansion location of `loc` that is in the
// same buffer as `contextLoc`, taking into account macros and macro arguments.
static SourceLocation getMatchingMacroLoc(const SourceManager& sm, SourceLocation loc,
                                          SourceLocation contextLoc, bool isStart,
                                          std::span<const BufferID> commonArgs) {
    if (loc.buffer() == contextLoc.buffer())
        return loc;

    if (!sm.isMacroLoc(loc))
        return {};

    SourceRange macroRange;
    SourceRange macroArgRange;
    if (sm.isMacroArgLoc(loc)) {
        // Only look at the original location of this argument if the other location
        // in the range is also present in the expansion.
        if (std::ranges::binary_search(commonArgs, loc.buffer())) {
            SourceLocation orig = sm.getOriginalLoc(loc);
            macroRange = SourceRange(orig, orig);
        }
        macroArgRange = sm.getExpansionRange(loc);
    }
    else {
        macroRange = sm.getExpansionRange(loc);

        SourceLocation orig = sm.getOriginalLoc(loc);
        macroArgRange = SourceRange(orig, orig);
    }

    SourceLocation macroLoc = isStart ? macroRange.start() : macroRange.end();
    if (macroLoc) {
        macroLoc = getMatchingMacroLoc(sm, macroLoc, contextLoc, isStart, commonArgs);
        if (macroLoc)
            return macroLoc;
    }

    SourceLocation argLoc = isStart ? macroArgRange.start() : macroArgRange.end();
    return getMatchingMacroLoc(sm, argLoc, contextLoc, isStart, commonArgs);
}

void DiagnosticEngine::mapSourceRanges(SourceLocation loc, std::span<const SourceRange> ranges,
                                       SmallVectorBase<SourceRange>& mapped,
                                       bool mapOriginalLocations) const {
    const SourceManager& sm = sourceManager;

    mapped.clear();
    for (auto& range : ranges) {
        SourceLocation start = range.start();
        SourceLocation end = range.end();

        // Find a common parent for start and end. Start with `start` and
        // walk upwards until we find `end`s buffer or run out of expansions.
        SmallMap<BufferID, SourceLocation, 8> startMap;
        while (start.buffer() != end.buffer() && sm.isMacroLoc(start)) {
            startMap[start.buffer()] = start;
            start = sm.getExpansionLoc(start);
        }

        // If `end` wasn't in a direct parent of any of `start`s expansions,
        // repeat the process walking up `end`s expansions.
        if (start.buffer() != end.buffer()) {
            while (sm.isMacroLoc(end) && !startMap.count(end.buffer()))
                end = sm.getExpansionRange(end).end();

            if (sm.isMacroLoc(end))
                start = startMap[end.buffer()];
        }

        // We now have a common macro location; find common argument expansions.
        std::vector<BufferID> commonArgs;
        getCommonMacroArgExpansions(sm, start, end, commonArgs);

        // Backtrack on both start and end until we find a location common with
        // the given context location.
        start = getMatchingMacroLoc(sm, start, loc, true, commonArgs);
        end = getMatchingMacroLoc(sm, end, loc, false, commonArgs);
        if (!start || !end)
            continue;

        // We found common locations, return their actual textual locations.
        if (mapOriginalLocations) {
            start = sm.getFullyOriginalLoc(start);
            end = sm.getFullyOriginalLoc(end);
        }
        mapped.emplace_back(start, end);
    }
}

std::string DiagnosticEngine::reportAll(const SourceManager& sourceManager,
                                        std::span<const Diagnostic> diags) {
    DiagnosticEngine engine(sourceManager);

    auto client = std::make_shared<TextDiagnosticClient>();
    engine.addClient(client);

    for (auto& diag : diags)
        engine.issue(diag);

    return client->getString();
}

// The state of a single diagnostic while a set of -W options is being applied.
struct DiagnosticOptionState {
    // The severity it had before these options were applied, from either the API or the baseline.
    std::optional<DiagnosticSeverity> initial;
    std::optional<bool> isOn;
    std::optional<bool> isErrorByName;
    std::optional<bool> isErrorByGroup;
    bool onByDefault = false;

    // Whether the diagnostic is enabled and whether it's an error are computed
    // separately. A diagnostic that starts as an error stays enabled as an error,
    // even with -Wnone, unless it's downgraded by name with -Wno-error=, in which
    // case it's treated like any other warning.
    std::optional<DiagnosticSeverity> resolve(bool warningsAsErrors) const {
        const bool startsAsError = initial == DiagnosticSeverity::Error;
        const bool isError = isErrorByName.value_or(startsAsError ||
                                                    isErrorByGroup.value_or(warningsAsErrors));

        bool on;
        if (isOn)
            on = *isOn;
        else if (startsAsError)
            on = isError || onByDefault;
        else if (initial)
            return initial;
        else if (onByDefault)
            on = true;
        else
            return std::nullopt;

        if (!on)
            return DiagnosticSeverity::Ignored;
        return isError ? DiagnosticSeverity::Error : DiagnosticSeverity::Warning;
    }
};

void DiagnosticEngine::parseWarningOptions(std::span<const std::string> options, Diagnostics& diags,
                                           bool includeDefault, ParsedOptions& results) {
    std::vector<std::pair<const DiagGroup*, bool>> groupEnables;
    std::vector<std::pair<DiagCode, bool>> codeEnables;
    std::vector<std::pair<const DiagGroup*, bool>> groupErrors;
    flat_hash_map<DiagCode, bool> codeErrors;

    auto findAndSet = [&](std::string_view name, bool set, const char* errorPrefix,
                          bool isExplicitError) {
        if (auto group = findDiagGroup(name)) {
            if (isExplicitError)
                groupErrors.emplace_back(group, set);
            else
                groupEnables.emplace_back(group, set);

            // -Werror= also turns on the group.
            if (isExplicitError && set)
                groupEnables.emplace_back(group, true);
        }
        else if (auto codes = findFromOptionName(name); !codes.empty()) {
            for (auto code : codes) {
                if (isExplicitError)
                    codeErrors[code] = set;
                else
                    codeEnables.emplace_back(code, set);

                // -Werror= also turns on the code.
                if (isExplicitError && set)
                    codeEnables.emplace_back(code, true);
            }
        }
        else {
            auto& diag = diags.add(diag::UnknownWarningOption, SourceLocation::NoLocation);
            diag << std::string(errorPrefix) + std::string(name);
        }
    };

    for (auto& arg : options) {
        if (arg == "everything") {
            results.enableAll = true;
            results.ignoreAll = false;
        }
        else if (arg == "none") {
            includeDefault = false;
            results.enableAll = false;
            results.ignoreAll = true;
        }
        else if (arg == "error") {
            results.warningsAsErrors = true;
        }
        else if (arg.starts_with("error=")) {
            findAndSet(arg.substr(6), /* set */ true, "-Werror=", /* isExplicitError */ true);
        }
        else if (arg.starts_with("no-error=")) {
            findAndSet(arg.substr(9), /* set */ false, "-Wno-error=", /* isExplicitError */ true);
        }
        else if (arg.starts_with("no-")) {
            findAndSet(arg.substr(3), /* set */ false, "-Wno-", /* isExplicitError */ false);
        }
        else {
            findAndSet(arg, /* set */ true, "-W", /* isExplicitError */ false);
        }
    }

    // Groups go first so that naming a diagnostic beats naming its group, and
    // within each a later option beats an earlier one.
    flat_hash_map<DiagCode, DiagnosticOptionState> states;
    for (auto& [code, severity] : results.overrides)
        states[code].initial = severity;

    for (auto& [group, set] : groupEnables) {
        for (auto code : group->getDiags())
            states[code].isOn = set;
    }
    for (auto& [group, set] : groupErrors) {
        for (auto code : group->getDiags())
            states[code].isErrorByGroup = set;
    }
    for (auto& [code, set] : codeEnables)
        states[code].isOn = set;
    for (auto& [code, set] : codeErrors)
        states[code].isErrorByName = set;

    // The global options mark everything in the default group as on by default.
    // Per-buffer options only modify the global settings, so they only mark the
    // diagnostics they explicitly mention and leave the rest to the global table.
    if (!results.ignoreAll) {
        auto group = findDiagGroup("default"sv);
        SLANG_ASSERT(group);
        for (auto code : group->getDiags()) {
            if (includeDefault)
                states[code].onByDefault = true;
            else if (auto it = states.find(code); it != states.end())
                it->second.onByDefault = true;
        }
    }

    for (auto& [code, state] : states) {
        if (auto severity = state.resolve(results.warningsAsErrors))
            results.overrides.insert_or_assign(code, *severity);
        else
            results.overrides.erase(code);
    }
}

Diagnostics DiagnosticEngine::setWarningOptions(std::span<const std::string> options) {
    // Pre-fill the override table with our current severity settings.
    // Baseline comes second since anything in the user-specified table
    // takes precedence.
    ParsedOptions results;
    std::swap(results.overrides, severityTable);
    results.overrides.insert(baselineSeverityTable.begin(), baselineSeverityTable.end());

    Diagnostics diags;
    parseWarningOptions(options, diags, /* includeDefault */ true, results);

    // By default a DiagnosticEngine will emit all warnings. Unless the user
    // provided Weverything we don't want this, so turn it all off and let the
    // overrides control instead.
    setIgnoreAllWarnings(!results.enableAll);
    setWarningsAsErrors(results.warningsAsErrors);

    std::swap(results.overrides, severityTable);

    return diags;
}

template<typename TDirective>
void DiagnosticEngine::setMappingsFromPragmasImpl(BufferID buffer,
                                                  std::span<const TDirective> directives,
                                                  Diagnostics& diags) {

    // Store the state of diagnostics each time the user pushes,
    // and restore the state when they pop.
    std::vector<flat_hash_map<DiagCode, DiagnosticSeverity>> mappingStack;
    mappingStack.emplace_back();

    // Tracks the number of currently active waivers for each diagnostic.
    // While a waiver is active, the diagnostic stays ignored regardless of other
    // directives; those directives still update the tracked state so that it can
    // be restored correctly once the waiver ends.
    flat_hash_map<DiagCode, uint32_t> waiverDepth;
    auto isWaived = [&](DiagCode code) {
        auto it = waiverDepth.find(code);
        return it != waiverDepth.end() && it->second > 0;
    };

    // Restores the mapping for the given code to the current state on the stack,
    // or to the default (unset) if there is no current state.
    auto restoreMapping = [&](DiagCode code, size_t offset,
                              const flat_hash_map<DiagCode, DiagnosticSeverity>& state) {
        auto& mappings = diagMappings[code][buffer];
        if (auto it = state.find(code); it != state.end())
            mappings.emplace_back(offset, it->second);
        else
            mappings.emplace_back(offset, std::nullopt);
    };

    auto applyDirective = [&](DiagCode code, auto& directive) {
        switch (directive.kind) {
            case SourceManager::DiagnosticDirectiveInfo::Mapping:
                if (!isWaived(code))
                    diagMappings[code][buffer].emplace_back(directive.offset, directive.severity);
                mappingStack.back()[code] = directive.severity;
                break;
            case SourceManager::DiagnosticDirectiveInfo::WaiverBegin:
                if (waiverDepth[code]++ == 0)
                    diagMappings[code][buffer].emplace_back(directive.offset,
                                                            DiagnosticSeverity::Ignored);
                break;
            case SourceManager::DiagnosticDirectiveInfo::WaiverEnd:
                if (auto it = waiverDepth.find(code); it != waiverDepth.end() && it->second > 0) {
                    if (--it->second == 0)
                        restoreMapping(code, directive.offset, mappingStack.back());
                }
                break;
        }
    };

    for (const SourceManager::DiagnosticDirectiveInfo& directive : directives) {
        auto name = directive.name;
        if (name == "__push__") {
            mappingStack.emplace_back(mappingStack.back());
        }
        else if (name == "__pop__") {
            // If the stack size is 1, push was never called, so just ignore.
            if (mappingStack.size() <= 1)
                continue;

            // Any directives that were set revert to their previous values.
            // If there is no previous value, they go back to the default (unset).
            auto& prev = mappingStack[mappingStack.size() - 2];
            for (auto [code, _] : mappingStack.back()) {
                if (!isWaived(code))
                    restoreMapping(code, directive.offset, prev);
            }
            mappingStack.pop_back();
        }
        else if (name == "__reset__") {
            // Every directive set so far, at any level of the stack,
            // goes back to the default, and the stack is discarded.
            flat_hash_set<DiagCode> codes;
            for (auto& level : mappingStack) {
                for (auto [code, _] : level) {
                    if (codes.insert(code).second)
                        diagMappings[code][buffer].emplace_back(directive.offset, std::nullopt);
                }
            }
            mappingStack.clear();
            mappingStack.emplace_back();
        }
        else {
            if (name.starts_with("-W"sv))
                name = name.substr(2);

            if (auto group = findDiagGroup(name)) {
                for (auto code : group->getDiags())
                    applyDirective(code, directive);
            }
            else if (auto codes = findFromOptionName(name); !codes.empty()) {
                for (auto code : codes)
                    applyDirective(code, directive);
            }
            else if (directive.kind != SourceManager::DiagnosticDirectiveInfo::WaiverEnd) {
                auto& diag = diags.add(diag::UnknownWarningOption,
                                       SourceLocation(buffer, directive.offset));
                diag << name;
            }
        }
    }
}

Diagnostics DiagnosticEngine::setMappingsFromPragmas() {
    Diagnostics diags;
    sourceManager.visitDiagnosticDirectives([&](BufferID buffer, auto& directives) {
        setMappingsFromPragmasImpl<SourceManager::DiagnosticDirectiveInfo>(buffer, directives,
                                                                           diags);
    });

    return diags;
}

Diagnostics DiagnosticEngine::setBufferWarningOptions(
    const flat_hash_map<BufferID, std::vector<std::string>>& options) {
    Diagnostics diags;
    for (auto& [buffer, opts] : options) {
        // Seed the buffer's table with the baseline diagnostics, taking the severity
        // from the global options if they changed it, so that the per-buffer options
        // apply on top of the global ones.
        auto& bws = perBufferSeverity[buffer];
        for (auto& [code, severity] : baselineSeverityTable) {
            if (auto it = severityTable.find(code); it != severityTable.end())
                bws.overrides.emplace(code, it->second);
            else
                bws.overrides.emplace(code, severity);
        }
        parseWarningOptions(opts, diags, /* includeDefault */ false, bws);
    }
    return diags;
}

Diagnostics DiagnosticEngine::setMappingsFromPragmas(BufferID buffer) {
    Diagnostics diags;
    auto directives = sourceManager.getDiagnosticDirectives(buffer);
    if (!directives.empty()) {
        setMappingsFromPragmasImpl<SourceManager::DiagnosticDirectiveInfo>(buffer, directives,
                                                                           diags);
    }

    return diags;
}

std::optional<DiagnosticSeverity> DiagnosticEngine::findMappedSeverity(
    DiagCode code, SourceLocation location) const {
    auto byCode = diagMappings.find(code);
    if (byCode == diagMappings.end())
        return std::nullopt;

    SourceLocation fileLoc = sourceManager.getFullyExpandedLoc(location);
    auto byBuffer = byCode->second.find(fileLoc.buffer());
    if (byBuffer == byCode->second.end())
        return std::nullopt;

    const std::vector<DiagnosticMapping>& mappings = byBuffer->second;
    auto byOffset = std::ranges::upper_bound(mappings, fileLoc.offset(), {},
                                             &DiagnosticMapping::offset);
    if (byOffset == mappings.begin())
        return std::nullopt;

    return (--byOffset)->severity;
}

std::optional<DiagnosticSeverity> DiagnosticEngine::findPerBufferSeverity(
    DiagCode code, SourceLocation location, bool& overrideWarnAsError) const {
    if (perBufferSeverity.empty())
        return std::nullopt;

    // An included file's text is part of the unit that includes it, so a buffer
    // without options of its own takes those of the buffer that included it.
    auto buffer = sourceManager.getFullyExpandedLoc(location).buffer();
    auto bwsIt = perBufferSeverity.find(buffer);
    while (bwsIt == perBufferSeverity.end()) {
        auto includedFrom = sourceManager.getIncludedFrom(buffer);
        if (!includedFrom.buffer())
            return std::nullopt;

        buffer = sourceManager.getFullyExpandedLoc(includedFrom).buffer();
        bwsIt = perBufferSeverity.find(buffer);
    }

    const auto& bws = bwsIt->second;
    if (auto it = bws.overrides.find(code); it != bws.overrides.end())
        return it->second;

    const bool isDefaultWarning = getDefaultSeverity(code) == DiagnosticSeverity::Warning;
    if (isDefaultWarning) {
        if (bws.ignoreAll)
            return DiagnosticSeverity::Ignored;
        if (bws.enableAll)
            return bws.warningsAsErrors ? DiagnosticSeverity::Error : DiagnosticSeverity::Warning;

        // If the buffer has -Werror but no explicit override for this warning
        // we will return back and let the default severity table control whether
        // we issue the warning at all, but if we do we will upgrade it to an error.
        if (bws.warningsAsErrors)
            overrideWarnAsError = true;
    }

    return std::nullopt;
}

void DiagnosticEngine::clearIncludeStack() {
    reportedIncludeStack.clear();
}

} // namespace slang
