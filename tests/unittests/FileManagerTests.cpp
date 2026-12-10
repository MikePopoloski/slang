// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <string_view>
#include <type_traits>
#include <vector>

#include "slang/text/DirectoryEntry.h"
#include "slang/text/FileEntry.h"

TEST_CASE("DirectoryEntry - metadata and comparator") {
    static_assert(sizeof(DirectoryEntryRef) == sizeof(void*));
    static_assert(std::is_trivially_copyable_v<DirectoryEntryRef>);
    static_assert(sizeof(FileEntryRef) ==
                  sizeof(const FileEntry*) + sizeof(std::string_view) + sizeof(DirectoryEntryRef));
    static_assert(std::is_trivially_copyable_v<FileEntryRef>);

    DirectoryEntryRef nullRef;
    CHECK(!nullRef);
    CHECK(nullRef.getDirectoryEntry() == nullptr);

    UniqueID dirUid{11, 22};
    auto dirModTime = std::filesystem::file_time_type(std::chrono::seconds(654321));
    DirectoryEntry dirA(dirUid, dirModTime);
    CHECK(dirA.getUniqueID() == dirUid);
    CHECK(bool(dirA.getModificationTime() == dirModTime));
    CHECK(!dirA.isIndexAvailable());

    DirectoryEntryRef::MapEntry mapEntryA{"/workspace/inc", &dirA};
    DirectoryEntryRef::MapEntry mapEntryAlias{"/workspace/inc_link", &dirA};
    DirectoryEntryRef refA(&mapEntryA);
    DirectoryEntryRef refAlias(&mapEntryAlias);
    CHECK(static_cast<bool>(refA));
    CHECK(refA.getDirectoryEntry() == &dirA);
    CHECK(refAlias.getDirectoryEntry() == &dirA);
    CHECK(refA.getPath() == "/workspace/inc");
    CHECK(refAlias.getPath() == "/workspace/inc_link");
    CHECK(refA->getUniqueID() == dirUid);
    CHECK(bool(refA->getModificationTime() == dirModTime));
    CHECK(!refA->isIndexAvailable());

    std::vector<std::string_view> names = {"Gamma.svh", "Alpha.svh", "beta.svh", "ab",
                                           "a",         "_a.svh",    "A.svh"};
    std::ranges::sort(names, slang::detail::PathEntryLess{});
    CHECK(std::ranges::binary_search(names, "Alpha.svh", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "beta.svh", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "Gamma.svh", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "a", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "ab", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "_a.svh", slang::detail::PathEntryLess{}));
    CHECK(!std::ranges::binary_search(names, "missing.svh", slang::detail::PathEntryLess{}));

    slang::detail::PathEntryLess less;
    CHECK(less("a", "ab"));
    CHECK(!less("ab", "a"));
    CHECK(!less("a", "a"));
    // High-bit unsigned byte ordering: 0x7F < 0x80.
    CHECK(less("\x7F", "\x80"));
    CHECK(!less("\x80", "\x7F"));
    // Punctuation around ASCII letter boundaries: '@' (0x40), '[' (0x5B), '_' (0x5F),
    // '`' (0x60), '{' (0x7B).
    CHECK(less("@", "["));
    CHECK(less("[", "`"));
    CHECK(less("`", "{"));
#if defined(_WIN32) || defined(__APPLE__)
    CHECK(less("_a.svh", "A.svh"));
    CHECK(less("@", "A"));
    CHECK(less("[", "a"));
    CHECK(less("`", "A"));
    CHECK(less("Z", "{"));
    CHECK(!less("Alpha.svh", "alpha.svh"));
    CHECK(!less("alpha.svh", "Alpha.svh"));
    CHECK(std::ranges::binary_search(names, "alpha.svh", less));
    CHECK(std::ranges::binary_search(names, "BETA.SVH", less));
    CHECK(std::ranges::binary_search(names, "gamma.SVH", less));
    CHECK(DirectoryEntry::canFilterName("header.svh"));
    CHECK(DirectoryEntry::canFilterName(".hidden.svh"));
    CHECK(DirectoryEntry::canFilterName("\x7F"));
    CHECK(!DirectoryEntry::canFilterName("\x80"));
    CHECK(!DirectoryEntry::canFilterName("caf\xC3\xA9.svh"));
#else
    CHECK(less("A.svh", "_a.svh"));
    CHECK(less("@", "A"));
    CHECK(less("Z", "["));
    CHECK(less("`", "a"));
    CHECK(less("z", "{"));
    CHECK(less("Alpha.svh", "alpha.svh"));
    CHECK(!less("alpha.svh", "Alpha.svh"));
    CHECK(!std::ranges::binary_search(names, "alpha.svh", less));
    CHECK(!std::ranges::binary_search(names, "BETA.SVH", less));
    CHECK(DirectoryEntry::canFilterName("header.svh"));
    CHECK(DirectoryEntry::canFilterName(".hidden.svh"));
    CHECK(DirectoryEntry::canFilterName("\x7F"));
    CHECK(DirectoryEntry::canFilterName("\x80"));
    CHECK(DirectoryEntry::canFilterName("caf\xC3\xA9.svh"));
#endif
    CHECK(!DirectoryEntry::canFilterName(""));
    CHECK(!DirectoryEntry::canFilterName("."));
    CHECK(!DirectoryEntry::canFilterName(".."));
    CHECK(!DirectoryEntry::canFilterName("/"));
    CHECK(!DirectoryEntry::canFilterName("a/b"));
    CHECK(!DirectoryEntry::canFilterName(std::string_view("a\0b", 3)));
#if defined(_WIN32)
    CHECK(!DirectoryEntry::canFilterName("\\"));
    CHECK(!DirectoryEntry::canFilterName("\\\\"));
    CHECK(!DirectoryEntry::canFilterName("a\\b"));
    CHECK(!DirectoryEntry::canFilterName("C:"));
    CHECK(!DirectoryEntry::canFilterName("C:\\"));
    CHECK(!DirectoryEntry::canFilterName("file.sv:stream"));
    CHECK(!DirectoryEntry::canFilterName("header.svh."));
    CHECK(!DirectoryEntry::canFilterName("header.svh "));
    CHECK(!DirectoryEntry::canFilterName("HEADER~1.SVH"));
#else
    CHECK(DirectoryEntry::canFilterName("header.svh."));
    CHECK(DirectoryEntry::canFilterName("header.svh "));
    CHECK(DirectoryEntry::canFilterName("HEADER~1.SVH"));
    CHECK(DirectoryEntry::canFilterName("a\\b"));
    CHECK(DirectoryEntry::canFilterName("foo:bar"));
#endif
}

TEST_CASE("FileEntry and FileEntryRef - metadata and handle accessors") {
    FileEntryRef nullRef;
    CHECK(!nullRef);
    CHECK(nullRef.getFileEntry() == nullptr);

    DirectoryEntry dir;
    DirectoryEntryRef::MapEntry dirAlias{"/src", &dir};
    UniqueID uidA{7, 42};
    auto modTime = std::filesystem::file_time_type(std::chrono::seconds(123456));
    constexpr uint64_t LargeFileSize = (uint64_t(1) << 33) + 7;
    FileEntry entryA(uidA, modTime, LargeFileSize);
    CHECK(entryA.getUniqueID() == uidA);
    CHECK(bool(entryA.getModificationTime() == modTime));
    CHECK(entryA.getContentCache() == nullptr);
    CHECK(entryA.getSize() == LargeFileSize);

    FileEntryRef refA(&entryA, "src/a.sv", DirectoryEntryRef(&dirAlias));
    FileEntryRef refAlias(&entryA, "src/link_a.sv", DirectoryEntryRef(&dirAlias));
    FileEntryRef refNoDir(&entryA, "bare.sv");
    CHECK(static_cast<bool>(refA));
    CHECK(refA.getPath() == "src/a.sv");
    CHECK(refAlias.getPath() == "src/link_a.sv");
    CHECK(refA.getFileEntry() == &entryA);
    CHECK(refA->getUniqueID() == uidA);
    CHECK(bool(refA->getModificationTime() == modTime));
    CHECK(refA->getContentCache() == nullptr);
    CHECK(refAlias.getFileEntry() == &entryA);
    CHECK(refA.getDirectory().getDirectoryEntry() == &dir);
    CHECK(!refNoDir.getDirectory());
    CHECK(refNoDir.getPath() == "bare.sv");
    CHECK(refA.getSize() == LargeFileSize);
    CHECK(!refA.isOpen());
    CHECK(!refA.isVirtualFile());
}
