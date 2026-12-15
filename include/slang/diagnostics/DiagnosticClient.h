//------------------------------------------------------------------------------
//! @file DiagnosticClient.h
//! @brief Client interface for diagnostic rendering
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/util/Util.h"

namespace slang {

#define COLUMN_UNIT(x) x(Byte) x(Display)
SLANG_ENUM(ColumnUnit, COLUMN_UNIT)
#undef COLUMN_UNIT

/// A base class for diagnostic clients, which receive issued diagnostics
/// and present them to the user in some form.
class SLANG_EXPORT DiagnosticClient {
public:
    virtual ~DiagnosticClient() = default;

    /// Called when a diagnostic is issued by the engine.
    virtual void report(const ReportedDiagnostic& diagnostic) = 0;

    /// Sets the engine that this client is associated with.
    /// This is called by the engine when the client is added to it.
    void setEngine(const DiagnosticEngine& engine);

    /// @brief Sets whether displayed filenames for diagnostics should use canonical paths.
    ///
    /// When enabled, physical file names resolve via `SourceManager::getCanonicalPath()`
    /// regardless of `SourceManager::setDisableProximatePaths()`. Virtual buffers retain
    /// their assigned or synthetic names (which may be relative), and `` `line `` directive
    /// filename remapping is bypassed while `` `line `` line numbers still apply.
    ///
    /// @param set If true, display canonical paths; otherwise display proximate/source names.
    void showAbsPaths(bool set) { absPaths = set; }

    /// Sets the unit used for displaying column numbers.
    void setColumnUnit(ColumnUnit unit) { columnUnit = unit; }

protected:
    const DiagnosticEngine* engine = nullptr;
    const SourceManager* sourceManager = nullptr;
    ColumnUnit columnUnit = ColumnUnit::Byte;
    bool absPaths = false;

    /// @brief Returns the display file name for @a location.
    ///
    /// @param location Source location whose file name to retrieve.
    /// @returns A non-owning view valid for the lifetime of the associated `SourceManager`.
    std::string_view getFileName(SourceLocation location) const;
    void getIncludeStack(BufferID buffer, SmallVectorBase<SourceLocation>& stack) const;
    size_t getColumnNumber(SourceLocation location) const;
    static std::string_view getSeverityString(DiagnosticSeverity severity);
};

} // namespace slang
