// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <filesystem>
#include <fstream>
#include <string>
#include <string_view>

#if defined(_WIN32)
#    ifndef WIN32_LEAN_AND_MEAN
#        define WIN32_LEAN_AND_MEAN
#    endif
#    ifndef NOMINMAX
#        define NOMINMAX
#    endif
#    include <windows.h>
#endif

#include "slang/text/Path.h"
#include "slang/util/FlatMap.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"

TEST_CASE("Path - PathID default value and size invariants") {
    static_assert(sizeof(PathID) == 4);
    static_assert(!PathID{});
    static_assert(PathID{}.getId() == 0);

    PathID empty;
    PathID empty2;
    CHECK(!empty);
    CHECK(empty.getId() == 0);
    CHECK(empty == empty2);
    CHECK(!(empty != empty2));
    CHECK(!(empty < empty2));
    CHECK((empty <=> empty2) == std::strong_ordering::equal);
    CHECK(std::hash<PathID>{}(empty) == std::hash<PathID>{}(empty2));

    slang::flat_hash_map<PathID, int> idMap;
    idMap[empty] = 7;
    auto it = idMap.find(empty2);
    REQUIRE(it != idMap.end());
    CHECK(it->second == 7);
}

TEST_CASE(
    "Path - joinPathInto, isAbsolutePath, getFirstPathComponent, and stripTrailingPathSeparators") {
    SECTION("joinPathInto") {
        SmallVector<char, 32> buf;
        buf.append_range("stale_prefix"sv);
        joinPathInto("foo", "bar", buf);
#if defined(_WIN32)
        CHECK(std::string_view(buf.data(), buf.size()) == "foo\\bar");
#else
        CHECK(std::string_view(buf.data(), buf.size()) == "foo/bar");
#endif
        joinPathInto("foo/", "bar", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "foo/bar");
        joinPathInto("", "foo/bar", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "foo/bar");
        joinPathInto("foo", "", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "foo");
        joinPathInto("foo", "/bar", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "/bar");
        joinPathInto("", "/bar", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "/bar");
        joinPathInto("", "", buf);
        CHECK(buf.empty());
    }

    SECTION("isAbsolutePath") {
#if !defined(_WIN32)
        CHECK(isAbsolutePath("/usr/bin"));
#endif
        CHECK(!isAbsolutePath("usr/bin"));
        CHECK(!isAbsolutePath(""));
    }

    SECTION("getFirstPathComponent") {
        CHECK(getFirstPathComponent("foo/bar/baz.svh") == "foo");
        CHECK(getFirstPathComponent("file.svh") == "file.svh");
        CHECK(getFirstPathComponent("/foo/bar/baz.svh") == "/");
        CHECK(getFirstPathComponent("/") == "/");
        CHECK(getFirstPathComponent("///foo") == "/");
        CHECK(getFirstPathComponent("") == "");
    }

    SECTION("stripTrailingPathSeparators") {
        CHECK(stripTrailingPathSeparators("") == "");
        CHECK(stripTrailingPathSeparators("/") == "/");
        CHECK(stripTrailingPathSeparators("a/b/") == "a/b");
        CHECK(stripTrailingPathSeparators("a/b///") == "a/b");
        CHECK(stripTrailingPathSeparators("file.sv") == "file.sv");
    }
}

#if defined(_WIN32)
TEST_CASE("Path - Windows drive, backslash, and UNC paths") {
    SECTION("joinPathInto") {
        SmallVector<char, 64> buf;
        buf.append_range("stale"sv);
        joinPathInto("C:\\dir", "phys.sv", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "C:\\dir\\phys.sv");
        joinPathInto("C:\\dir\\", "a.sv", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "C:\\dir\\a.sv");
        joinPathInto("C:", "foo", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "C:foo");
        joinPathInto("C:\\a", "D:\\b", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "D:\\b");
        joinPathInto("C:/a", "C:b", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "C:/a\\b");
        joinPathInto("C:/a", "D:b", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "D:b");
        joinPathInto("C:/proj/sub", "/foo.sv", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "C:/foo.sv");
        joinPathInto("\\\\server\\share\\sub", "\\foo.sv", buf);
        // Matches MSVC std::filesystem::path::operator/ (root_name is "\\\\server").
        CHECK(std::string_view(buf.data(), buf.size()) == "\\\\server\\foo.sv");
        joinPathInto("\\\\?\\C:\\proj", "sub\\hdr.svh", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "\\\\?\\C:\\proj\\sub\\hdr.svh");
    }

    SECTION("isAbsolutePath") {
        CHECK(isAbsolutePath("C:\\"));
        CHECK(isAbsolutePath("C:/foo"));
        CHECK(isAbsolutePath("d:\\bar"));
        CHECK(isAbsolutePath("\\\\server\\share"));
        CHECK(isAbsolutePath("//server/share"));
        CHECK(isAbsolutePath("\\\\?\\C:\\foo"));
        CHECK(isAbsolutePath("\\\\.\\NUL"));
        CHECK(!isAbsolutePath("/foo"));
        CHECK(!isAbsolutePath("\\foo"));
        CHECK(!isAbsolutePath("\\\\server"));
        CHECK(!isAbsolutePath("///foo"));
        CHECK(!isAbsolutePath("\\??\\C:\\foo"));
        CHECK(!isAbsolutePath("C:foo"));
        CHECK(!isAbsolutePath("relative\\path"));
    }

    SECTION("getFirstPathComponent") {
        CHECK(getFirstPathComponent("abc\\def") == "abc");
        CHECK(getFirstPathComponent("\\foo") == "\\");
        CHECK(getFirstPathComponent("\\\\server\\share\\a.sv") == "\\\\");
        CHECK(getFirstPathComponent("\\\\?\\C:\\foo") == "\\\\");
        CHECK(getFirstPathComponent("C:\\foo\\bar.svh") == "C:\\");
        CHECK(getFirstPathComponent("C:/foo") == "C:/");
        CHECK(getFirstPathComponent("C:foo\\bar.svh") == "C:");
    }

    SECTION("stripTrailingPathSeparators") {
        CHECK(stripTrailingPathSeparators("\\") == "\\");
        CHECK(stripTrailingPathSeparators("//") == "//");
        CHECK(stripTrailingPathSeparators("\\\\") == "\\\\");
        CHECK(stripTrailingPathSeparators("///") == "/");
        CHECK(stripTrailingPathSeparators("\\\\\\") == "\\");
        CHECK(stripTrailingPathSeparators("C:/") == "C:/");
        CHECK(stripTrailingPathSeparators("C:\\") == "C:\\");
        CHECK(stripTrailingPathSeparators("C:\\\\") == "C:\\");
        CHECK(stripTrailingPathSeparators("\\\\?\\") == "\\\\?\\");
        CHECK(stripTrailingPathSeparators("\\\\.\\") == "\\\\.\\");
        CHECK(stripTrailingPathSeparators("\\\\?\\C:\\") == "\\\\?\\C:\\");
        CHECK(stripTrailingPathSeparators("\\\\?\\C:\\\\") == "\\\\?\\C:\\");
        CHECK(stripTrailingPathSeparators("\\\\.\\C:\\") == "\\\\.\\C:\\");
        CHECK(stripTrailingPathSeparators("\\\\?\\C:\\dir\\") == "\\\\?\\C:\\dir");
        CHECK(stripTrailingPathSeparators("C:\\dir\\") == "C:\\dir");
        CHECK(stripTrailingPathSeparators("C:/dir///") == "C:/dir");
    }
}
#else
TEST_CASE("Path - POSIX literal backslash and colon handling") {
    SECTION("joinPathInto") {
        SmallVector<char, 32> buf;
        joinPathInto("foo\\", "bar", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "foo\\/bar");
        joinPathInto("C:", "foo", buf);
        CHECK(std::string_view(buf.data(), buf.size()) == "C:/foo");
    }

    SECTION("isAbsolutePath") {
        CHECK(!isAbsolutePath("C:/foo"));
    }

    SECTION("getFirstPathComponent") {
        CHECK(getFirstPathComponent("abc\\def") == "abc\\def");
        CHECK(getFirstPathComponent("\\foo") == "\\foo");
        CHECK(getFirstPathComponent("\\foo/bar") == "\\foo");
    }

    SECTION("stripTrailingPathSeparators") {
        CHECK(stripTrailingPathSeparators("///") == "/");
        CHECK(stripTrailingPathSeparators("foo\\") == "foo\\");
    }
}
#endif

TEST_CASE("Path - removeSingleDots") {
    // Matches Clang's llvm::sys::path::remove_dots(..., /*remove_dot_dot=*/false):
    // strips redundant '.' segments and duplicate separators while preserving '..'
    // components so paths traversing out of symlinks on POSIX remain valid.
    CHECK(getU8Str(removeSingleDots(std::filesystem::path{})) == "");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("."))) == ".");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("./"))) == ".");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("./."))) == ".");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("././."))) == ".");

    CHECK(getU8Str(removeSingleDots(std::filesystem::path("./foo"))) == "foo");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path(".."))) == "..");

#if defined(_WIN32)
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo/./bar"))) == "foo\\bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo/bar/."))) == "foo\\bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo/bar/"))) == "foo\\bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo//bar"))) == "foo\\bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo///./bar//./baz/."))) ==
          "foo\\bar\\baz");

    // Preserve '..' components (never collapse '<dir>/..' pairs, matching Clang's
    // llvm::sys::path::remove_dots(..., /*remove_dot_dot=*/false)).
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("../foo"))) == "..\\foo");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("./../foo"))) == "..\\foo");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("ip/axi/../common/types.svh"))) ==
          "ip\\axi\\..\\common\\types.svh");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("C:\\."))) == "C:\\");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("C:\\.\\foo\\.\\bar"))) ==
          "C:\\foo\\bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("C:\\ip\\axi\\..\\common\\types.svh"))) ==
          "C:\\ip\\axi\\..\\common\\types.svh");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("\\\\server\\share\\.\\ip\\..\\a.sv"))) ==
          "\\\\server\\share\\ip\\..\\a.sv");
#else
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo/./bar"))) == "foo/bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo/bar/."))) == "foo/bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo/bar/"))) == "foo/bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo//bar"))) == "foo/bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("foo///./bar//./baz/."))) ==
          "foo/bar/baz");

    // Preserve '..' components (never collapse '<dir>/..' pairs, matching Clang's
    // llvm::sys::path::remove_dots(..., /*remove_dot_dot=*/false)).
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("../foo"))) == "../foo");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("./../foo"))) == "../foo");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("ip/axi/../common/types.svh"))) ==
          "ip/axi/../common/types.svh");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path(
              "./ip/./axi/./.././common/./types.svh"))) == "ip/axi/../common/types.svh");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("ip//axi//..//common//types.svh"))) ==
          "ip/axi/../common/types.svh");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("/"))) == "/");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("///"))) == "/");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("/."))) == "/");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("/./."))) == "/");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("/./foo/./bar"))) == "/foo/bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("///foo//./bar/."))) == "/foo/bar");
    CHECK(getU8Str(removeSingleDots(std::filesystem::path("/ws/ip/axi/../common/types.svh"))) ==
          "/ws/ip/axi/../common/types.svh");
#endif
}

TEST_CASE("Path - canonicalizePath") {
    auto emptyRes = canonicalizePath(std::filesystem::path{});
    REQUIRE(!emptyRes.has_value());
    CHECK(emptyRes.error() == std::errc::invalid_argument);

    TempDir tempDir("slang_path_canon");
    std::error_code ec;
    REQUIRE(std::filesystem::create_directories(tempDir.path / "sub", ec));

    auto file = tempDir.path / "a.sv";
    {
        std::ofstream out(file, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module m; endmodule\n";
    }

    auto dotPath = tempDir.path / "sub" / ".." / "a.sv";
    auto canonRes = canonicalizePath(dotPath);
    REQUIRE(canonRes.has_value());
    CHECK(*canonRes == getU8Str(std::filesystem::weakly_canonical(file, ec)));

    // Weak canonicalization still succeeds for a non-existent leaf under an existing dir.
    auto missingLeaf = tempDir.path / "sub" / ".." / "future.sv";
    auto missingRes = canonicalizePath(missingLeaf);
    REQUIRE(missingRes.has_value());
    CHECK(*missingRes ==
          getU8Str(std::filesystem::weakly_canonical(tempDir.path / "future.sv", ec)));

#if defined(_WIN32)
    // Verbatim prefix input exercises root_name() mismatch fallback (preserving verbatim root).
    {
        auto canonDir = std::filesystem::weakly_canonical(tempDir.path, ec);
        REQUIRE(!ec);
        std::filesystem::path verbatimDot(L"\\\\?\\" + canonDir.wstring() + L"\\sub\\..\\a.sv");
        auto verbatimRes = canonicalizePath(verbatimDot);
        REQUIRE(verbatimRes.has_value());
        CHECK(*verbatimRes == getU8Str(verbatimDot.lexically_normal()));
    }

    // Subst-mapped drive letter via DefineDosDeviceW must preserve the virtual drive root.
    {
        DWORD driveMask = ::GetLogicalDrives();
        wchar_t driveLetter = 0;
        for (wchar_t ch = L'Z'; ch >= L'M'; --ch) {
            if ((driveMask & (1u << (ch - L'A'))) == 0) {
                driveLetter = ch;
                break;
            }
        }
        if (driveLetter != 0) {
            std::wstring devName = {driveLetter, L':'};
            auto canonDir = std::filesystem::weakly_canonical(tempDir.path, ec);
            REQUIRE(!ec);
            if (::DefineDosDeviceW(0, devName.c_str(), canonDir.c_str())) {
                ScopeGuard removeDrive(
                    [&] { ::DefineDosDeviceW(DDD_REMOVE_DEFINITION, devName.c_str(), nullptr); });
                std::filesystem::path substPath = std::filesystem::path(devName + L"\\") / "sub" /
                                                  ".." / "a.sv";
                auto substRes = canonicalizePath(substPath);
                REQUIRE(substRes.has_value());
                CHECK(substRes->size() >= 2);
                CHECK(((*substRes)[0] == static_cast<char>(driveLetter) ||
                       (*substRes)[0] == static_cast<char>(driveLetter - L'A' + L'a')));
                CHECK((*substRes)[1] == ':');
                CHECK(*substRes == getU8Str(substPath.lexically_normal()));
            }
        }
    }
#elif !defined(__wasi__)
    auto symFile = tempDir.path / "link.sv";
    std::filesystem::create_symlink(file, symFile, ec);
    REQUIRE(!ec);
    auto symRes = canonicalizePath(symFile);
    REQUIRE(symRes.has_value());
    CHECK(*symRes == *canonRes);

    auto loopA = tempDir.path / "loop_a";
    auto loopB = tempDir.path / "loop_b";
    std::filesystem::create_symlink(loopB, loopA, ec);
    REQUIRE(!ec);
    std::filesystem::create_symlink(loopA, loopB, ec);
    REQUIRE(!ec);
    auto loopRes = canonicalizePath(loopA);
    CHECK(!loopRes.has_value());
#endif
}
