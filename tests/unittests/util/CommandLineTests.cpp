// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <array>

#include "slang/text/SourceManager.h"
#include "slang/util/CommandLine.h"
#include "slang/util/String.h"

// Test enum for enum command line option testing using SLANG_ENUM
#define TM(x) x(Fast) x(Normal) x(Slow) x(VeryDetailedMode)

SLANG_ENUM(TestMode, TM)
#undef TM

TEST_CASE("Test CommandLine -- basic") {
    std::optional<bool> a, b, longFlag, longFlag2;
    std::optional<std::string> c;
    std::optional<int32_t> d;
    std::optional<uint64_t> ext;
    std::optional<double> ext2;
    std::optional<uint32_t> unused1;
    std::optional<int64_t> unused2;
    std::optional<uint32_t> used1;
    std::optional<int64_t> used2;
    std::vector<std::string> multi;
    std::vector<std::string> vals;
    int someCounter = 0;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "SDF");
    cmdLine.add("-b", b, "SDF");
    cmdLine.add("-z,-y,-x,--longFlag", longFlag, "This flag does fun stuff");
    cmdLine.add("--longFlag2", longFlag2, "Another\ngood\nthing");
    cmdLine.add("-c", c, "SDF");
    cmdLine.add("-d", d, "SDF");
    cmdLine.add("-e,--ext", ext, "Definitely should set me");
    cmdLine.add("-f,--ext2", ext2, "Me too!", "<value>");
    cmdLine.add("--biz,--baz", unused1, "SDF", "<entry>");
    cmdLine.add("--buz,--boz", unused2, "SDF", "=<val>");
    cmdLine.add("--fiz,--faz", used1, "SDF");
    cmdLine.add("--fuz,--foz", used2, "SDF");
    cmdLine.add("-m,+multi", multi, "SDF");
    cmdLine.add(
        "--count",
        [&](std::string_view) {
            someCounter++;
            return "";
        },
        "asdf");
    cmdLine.setPositional(vals, "vals");

    CHECK(cmdLine.parse(
        "prog -a -b --longFlag=False pos1 pos2 -c asdf -d -1234 --ext=9876 "
        "--ext2 9999.1234e12 pos3 --fiz=4321 --foz=-4321    - pos5 "
        "--longFlag2=true -ma +multi+b+cd+ef --count=foo --count=bar -- --buz --boz"sv));

    CHECK(cmdLine.getProgramName() == "prog");
    cmdLine.setProgramName("asdf");
    CHECK(cmdLine.getProgramName() == "asdf");

    CHECK(a);
    CHECK(b);
    CHECK(longFlag);
    CHECK(longFlag2);
    CHECK(c);
    CHECK(d);
    CHECK(ext);
    CHECK(ext2);
    CHECK(!unused1);
    CHECK(!unused2);
    CHECK(used1);
    CHECK(used2);

    CHECK(*a == true);
    CHECK(*b == true);
    CHECK(*longFlag == false);
    CHECK(*longFlag2 == true);
    CHECK(*c == "asdf");
    CHECK(*d == -1234);
    CHECK(*ext == 9876);
    CHECK(*ext2 == 9999.1234e12);
    CHECK(used1 == 4321u);
    CHECK(used2 == -4321);
    CHECK(someCounter == 2);

    REQUIRE(multi.size() == 4);
    CHECK(multi[0] == "a");
    CHECK(multi[1] == "b");
    CHECK(multi[2] == "cd");
    CHECK(multi[3] == "ef");

    REQUIRE(vals.size() == 7);
    CHECK(vals[0] == "pos1");
    CHECK(vals[1] == "pos2");
    CHECK(vals[2] == "pos3");
    CHECK(vals[3] == "-");
    CHECK(vals[4] == "pos5");
    CHECK(vals[5] == "--buz");
    CHECK(vals[6] == "--boz");

    auto help = "\n" + cmdLine.getHelpText("prog - A fun program!!", 100);
    CHECK(help == R"(
OVERVIEW: prog - A fun program!!

USAGE: asdf [options] vals...

OPTIONS:
  -a                   SDF
  -b                   SDF
  -z,-y,-x,--longFlag  This flag does fun stuff
  --longFlag2          Another
                       good
                       thing
  -c                   SDF
  -d                   SDF
  -e,--ext             Definitely should set me
  -f,--ext2 <value>    Me too!
  --biz,--baz <entry>  SDF
  --buz,--boz=<val>    SDF
  --fiz,--faz          SDF
  --fuz,--foz          SDF
  -m,+multi            SDF
  --count              asdf
)");

    std::vector<std::pair<std::string, std::string>> expected = {
        {"-a", "SDF"},
        {"-b", "SDF"},
        {"-z,-y,-x,--longFlag", "This flag does fun stuff"},
        {"--longFlag2", "Another\ngood\nthing"},
        {"-c", "SDF"},
        {"-d", "SDF"},
        {"-e,--ext", "Definitely should set me"},
        {"-f,--ext2 <value>", "Me too!"},
        {"--biz,--baz <entry>", "SDF"},
        {"--buz,--boz=<val>", "SDF"},
        {"--fiz,--faz", "SDF"},
        {"--fuz,--foz", "SDF"},
        {"-m,+multi", "SDF"},
        {"--count", "asdf"},
    };
    CHECK(cmdLine.getHelpOptions() == expected);
}

TEST_CASE("Test CommandLine -- help text groups") {
    std::optional<bool> a, b, c, d, e;

    CommandLine cmdLine;
    cmdLine.setProgramName("prog");

    // Start with a named group so that the default group isn't the first one seen.
    cmdLine.setGroup("First Group");
    cmdLine.add("--one", a, "in first group");

    cmdLine.setGroup("Second Group");
    cmdLine.add("--two", b, "in second group");

    // Registering back into the first group should cluster with --one.
    cmdLine.setGroup("First Group");
    cmdLine.add("--three", c, "also first group");

    // Setting an empty group name reverts to the default section, which is always
    // displayed at the top of the list, before any named groups.
    cmdLine.setGroup("");
    cmdLine.add("--four", d, "ungrouped");
    cmdLine.add("--five", e, "also ungrouped");

    auto help = "\n" + cmdLine.getHelpText("grouped program", 100);
    CHECK(help == R"(
OVERVIEW: grouped program

USAGE: prog [options]

OPTIONS:
  --four   ungrouped
  --five   also ungrouped

First Group:
  --one    in first group
  --three  also first group

Second Group:
  --two    in second group
)");
}

TEST_CASE("Test CommandLine -- help text description wrapping") {
    std::optional<bool> a;

    CommandLine cmdLine;
    cmdLine.setProgramName("prog");
    cmdLine.add("--a-very-long-option-name-here", a,
                "one two three four five six seven eight nine ten eleven twelve thirteen fourteen");

    auto help = cmdLine.getHelpText("", 100);

    // The description is word-wrapped, with continuation lined up under the
    // description column and no word split across lines.
    std::string expected = "USAGE: prog [options]\n\nOPTIONS:\n"
                           "  --a-very-long-option-name-here  "
                           "one two three four five six seven eight nine ten eleven twelve\n" +
                           std::string(34, ' ') + "thirteen fourteen\n";
    CHECK(help == expected);

    // No line may exceed the maximum column width.
    size_t pos = 0;
    while (pos < help.size()) {
        size_t nl = help.find('\n', pos);
        size_t end = (nl == std::string::npos) ? help.size() : nl;
        CHECK(end - pos <= 100);
        if (nl == std::string::npos)
            break;
        pos = nl + 1;
    }
}

TEST_CASE("Test CommandLine -- backslash at EOL") {
    std::optional<bool> a, b, c;
    CommandLine cmdLine;
    cmdLine.add("-a", a, "SDF");
    cmdLine.add("-b", b, "SDF");
    cmdLine.add("-c", c, "SDF");

    // Check for backslash at EOL
    // Check for backslash plus whitespace(s) at EOL
    // Check for backslash at end of command line args
    CHECK(cmdLine.parse("prog -a\\\n -b -c\\"sv));
    CHECK(cmdLine.getProgramName() == "prog");
    CHECK(a);
    CHECK(b);
    CHECK(c);
}

TEST_CASE("Test CommandLine -- nonspan") {
    std::optional<bool> a;
    CommandLine cmdLine;
    cmdLine.add("-a", a, "SDF");

    std::array args = {"prog", "-a"};
    CHECK(cmdLine.parse((int)args.size(), args.data()));

    CHECK(a == true);
}

TEST_CASE("Test CommandLine -- vectors") {
    std::vector<int32_t> groupa;
    std::vector<int64_t> groupb;
    std::vector<uint32_t> groupc;
    std::vector<uint64_t> groupd;
    std::vector<double> groupe;
    std::vector<std::string> groupf;

    CommandLine cmdLine;
    cmdLine.add("-a,--longa", groupa, "SDF");
    cmdLine.add("-b,--longb", groupb, "SDF");
    cmdLine.add("-c,--longc", groupc, "SDF");
    cmdLine.add("-d,--longd", groupd, "SDF");
    cmdLine.add("-e,--longe", groupe, "SDF");
    cmdLine.add("-f,--longf", groupf, "SDF");

    CHECK(cmdLine.parse("prog -a 1 --longa 99 -f fff --longf=ffff -e 4.1 "
                        "-d 5 -d 5 -d 5 --longc 8 -c 9 -b -42 -b -43"sv));

    CHECK(groupa == std::vector<int32_t>{1, 99});
    CHECK(groupb == std::vector<int64_t>{-42ll, -43ll});
    CHECK(groupc == std::vector<uint32_t>{8u, 9u});
    CHECK(groupd == std::vector<uint64_t>{5ull, 5ull, 5ull});
    CHECK(groupe == std::vector{4.1});
    CHECK(groupf == std::vector{"fff"s, "ffff"s});
}

TEST_CASE("Test CommandLine -- vectors with comma lists") {
    std::vector<int32_t> groupa;
    std::vector<double> groupb;
    std::vector<std::string> groupc;

    CommandLine cmdLine;
    cmdLine.add("-a,--longa", groupa, "SDF", "", CommandLineFlags::CommaList);
    cmdLine.add("-b,--longb", groupb, "SDF", "", CommandLineFlags::CommaList);
    cmdLine.add(
        "-c,--longc",
        [&](std::string_view val) {
            groupc.push_back(std::string(val));
            return "";
        },
        "SDF", "", CommandLineFlags::CommaList);

    CHECK(cmdLine.parse("prog -a 1,2,3 --longa=4,5,6 -b 3.14,4.15 -c foo,bar,baz"sv));

    CHECK(groupa == std::vector<int32_t>{1, 2, 3, 4, 5, 6});
    CHECK(groupb == std::vector{3.14, 4.15});
    CHECK(groupc == std::vector{"foo"s, "bar"s, "baz"s});
}

TEST_CASE("Test CommandLine -- splitting") {
    std::vector<std::string> stuff;

    CommandLine cmdLine;
    cmdLine.add("-a,--longa", stuff, "SDF", "val");

    auto args = R"(prog -a \ -a \-a asdf '--longa=bar baz bif \' -a "f foo \" biz \\" -a 1)"sv;
    CHECK(cmdLine.parse(args));

    CHECK(stuff == std::vector{" -a"s, "asdf"s, "bar baz bif \\"s, "f foo \" biz \\"s, "1"s});
}

TEST_CASE("Test CommandLine -- comments") {
    std::vector<std::string> stuff;

    CommandLine cmdLine;
    cmdLine.add("-a,--longa", stuff, "SDF", "val");

    CommandLine::ParseOptions options;
    options.supportComments = true;

    auto args = R"(prog -a
foo#comment!!
-a foo/bar//not_comment //this is a comment!
-a foo/bar/*/not_comment/* -a
/*comment! / * /* asdf*/ value#asdf
)"sv;
    CHECK(cmdLine.parse(args, options));

    CHECK(stuff ==
          std::vector{"foo"s, "foo/bar//not_comment"s, "foo/bar/*/not_comment/*"s, "value"s});
}

TEST_CASE("Test CommandLine -- env vars") {
    std::vector<std::string> stuff;

    CommandLine cmdLine;
    cmdLine.add("-a,--longa", stuff, "SDF", "val");
    cmdLine.setPositional(stuff, "stuff");

    CommandLine::ParseOptions options;
    options.ignoreProgramName = true;
    options.expandEnvVars = true;

    putenv((char*)"FOO_456=abc 123");
    putenv((char*)"BAR#=some string");
    putenv((char*)"BAZ=987654");

    auto args = R"qq(
$&
asdf/$FOO_456/bar "$(BAR#)" ${UNK} ${BAZ} ${
$)qq"sv;
    CHECK(cmdLine.parse(args, options));

    CHECK(stuff ==
          std::vector{"$&"s, "asdf/abc"s, "123/bar"s, "some string"s, "987654"s, "${"s, "$"s});
}

#if __cpp_exceptions
TEST_CASE("Test CommandLine -- programmer errors") {
    std::optional<bool> foo;

    CommandLine cmdLine;

    CHECK_THROWS(cmdLine.parse("prog"));
    CHECK_THROWS(cmdLine.add("", foo, "SDF"));
    CHECK_THROWS(cmdLine.add(",--asdf1", foo, "SDF"));
    CHECK_THROWS(cmdLine.add("--asdf2,--asdf3,", foo, "SDF"));
    CHECK_THROWS(cmdLine.add("--asdf6,--asdf6", foo, "SDF"));
    CHECK_THROWS(cmdLine.add("foo", foo, "SDF"));
    CHECK_THROWS(cmdLine.add("-", foo, "SDF"));
    CHECK_THROWS(cmdLine.add("--", foo, "SDF"));
    CHECK_THROWS(cmdLine.add("-foo", foo, "SDF"));

    std::vector<std::string> vals;
    cmdLine.setPositional(vals, "vals");
    CHECK_THROWS(cmdLine.setPositional(vals, "vals2"));

    CHECK_THROWS(cmdLine.parse(std::string_view()));
}
#endif

TEST_CASE("Test CommandLine -- user errors") {
    std::optional<int32_t> foo;
    std::optional<double> bar;
    std::optional<bool> frob;
    std::vector<std::string> multi;

    CommandLine cmdLine;
    cmdLine.add("--foo", foo, "");
    cmdLine.add("--bar", bar, "");
    cmdLine.add("--frob", frob, "");
    cmdLine.add("-m,+multi", multi, "SDF");

    CHECK(!cmdLine.parse("prog --foo \"\" --foo 123f4 --bar \"\" --bar 123.45g "
                         "--frob=asdf --foo 1 --foo 2 asdf -D --frib --bar"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 9);
    CHECK(errors[0].message == "expected value for argument '--foo'"s);
    CHECK(errors[1].message == "invalid value '123f4' for integer argument '--foo'"s);
    CHECK(errors[2].message == "expected value for argument '--bar'"s);
    CHECK(errors[3].message == "invalid value '123.45g' for float argument '--bar'"s);
    CHECK(errors[4].message == "invalid value 'asdf' for boolean argument '--frob=asdf'"s);
    CHECK(errors[5].message == "more than one value provided for argument '--foo'"s);
    CHECK(errors[6].message == "unknown command line argument '-D'"s);
    CHECK(errors[7].message == "unknown command line argument '--frib', did you mean '--frob'?"s);
    CHECK(errors[8].message == "no value provided for argument '--bar'"s);
}

TEST_CASE("Test CommandLine -- grouping") {
    std::optional<bool> a;
    std::optional<bool> b;
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "");
    cmdLine.add("-b", b, "");
    cmdLine.add("-c", foo, "");

    CHECK(cmdLine.parse("prog -abcasdf"));

    CHECK(a == true);
    CHECK(b == true);
    CHECK(foo == "asdf");
}

TEST_CASE("Test CommandLine -- grouping with space") {
    std::optional<bool> a;
    std::optional<bool> b;
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "");
    cmdLine.add("-b", b, "");
    cmdLine.add("-c", foo, "");

    CHECK(cmdLine.parse("prog -abc asdf"));

    CHECK(a == true);
    CHECK(b == true);
    CHECK(foo == "asdf");
}

TEST_CASE("Test CommandLine -- grouping with equals") {
    std::optional<bool> a;
    std::optional<bool> b;
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "");
    cmdLine.add("-b", b, "");
    cmdLine.add("-c", foo, "");

    CHECK(cmdLine.parse("prog -abc=asdf"));

    CHECK(a == true);
    CHECK(b == true);
    CHECK(foo == "asdf");
}

TEST_CASE("Test CommandLine -- grouping no value") {
    std::optional<bool> a;
    std::optional<bool> b;
    std::optional<bool> c;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "");
    cmdLine.add("-b", b, "");
    cmdLine.add("-c", c, "");

    CHECK(cmdLine.parse("prog -abc"));

    CHECK(a == true);
    CHECK(b == true);
    CHECK(c == true);
}

TEST_CASE("Test CommandLine -- grouping error") {
    std::optional<bool> a;
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "");
    cmdLine.add("-c", foo, "");

    CHECK(!cmdLine.parse("prog -abc"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 1);
    CHECK(errors[0].message == "unknown command line argument '-abc', did you mean '-a'?"s);
}

TEST_CASE("Test CommandLine -- grouping trailing error") {
    std::optional<bool> a;
    std::optional<bool> b;
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("-a", a, "");
    cmdLine.add("-b", b, "");
    cmdLine.add("-c", foo, "");

    CHECK(!cmdLine.parse("prog -abc"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 1);
    CHECK(errors[0].message == "no value provided for argument 'c'"s);
}

TEST_CASE("Test CommandLine -- nearest match tests") {
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("--foo", foo, "");

    CHECK(!cmdLine.parse("prog --asdfasdf=asdfasdf --fooey asdf"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 2);
    CHECK(errors[0].message == "unknown command line argument '--asdfasdf=asdfasdf'"s);
    CHECK(errors[1].message == "unknown command line argument '--fooey', did you mean '--foo'?"s);
}

TEST_CASE("Test CommandLine -- positional not allowed") {
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("--foo", foo, "");

    CHECK(!cmdLine.parse("prog asdf baz bar"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 1);
    CHECK(errors[0].message == "positional arguments are not allowed (see e.g. 'asdf')"s);
}

TEST_CASE("Test CommandLine -- plusarg errors") {
    std::optional<bool> flag;
    std::optional<std::string> foo;
    std::optional<double> num;

    CommandLine cmdLine;
    cmdLine.add("+flag", flag, "");
    cmdLine.add("+foo", foo, "");
    cmdLine.add("+num", num, "");

    CHECK(!cmdLine.parse("prog +unknown+asdf +foo +flag +num+asdf"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 3);
    CHECK(errors[0].message == "unknown command line argument '+unknown'"s);
    CHECK(errors[1].message == "no value provided for argument '+foo'"s);
    CHECK(errors[2].message == "invalid value 'asdf' for float argument '+num'"s);
}

TEST_CASE("Test CommandLine -- file names") {
    std::optional<std::string> foo;

    CommandLine cmdLine;
    cmdLine.add("+foo", foo, "", "", CommandLineFlags::FilePath);

    CHECK(cmdLine.parse("prog +foo+../something/bar/baz"));

    // On WASI, it is not possible to expand a path starting with `..` into
    // an absolute path.
#if !defined(__wasi__)
    CHECK(fs::path(*foo).is_absolute());
#endif
}

TEST_CASE("Test CommandLine -- ignore duplicates") {
    std::optional<int32_t> foo;

    CommandLine cmdLine;
    cmdLine.add("--foo", foo, "");

    CommandLine::ParseOptions options;
    options.ignoreDuplicates = true;

    CHECK(cmdLine.parse("prog --foo 123 --foo 456", options));

    CHECK(foo == 123);
}

TEST_CASE("Test CommandLine -- command line overrides command files") {
    // The -f option stands for a command file, parsed the way the driver parses one.
    struct Parsed {
        std::optional<int32_t> num;
        std::optional<TestMode> mode;
        CommandLine cmdLine;
        bool ok;

        explicit Parsed(std::string_view args) {
            cmdLine.add("--num", num, "");
            cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "");
            cmdLine.add(
                "-f",
                [this](std::string_view) {
                    CommandLine::ParseOptions options;
                    options.ignoreProgramName = true;
                    options.ignoreDuplicates = true;
                    cmdLine.parse("--num 1 --mode fast"sv, options);
                    return ""s;
                },
                "");
            ok = cmdLine.parse(args);
        }
    };

    for (auto args : {"prog -f x --num 2 --mode slow"sv, "prog --num 2 --mode slow -f x"sv}) {
        Parsed parsed(args);
        CHECK(parsed.ok);
        CHECK(parsed.num == 2);
        CHECK(parsed.mode == TestMode::Slow);
    }

    Parsed fileOnly("prog -f x"sv);
    CHECK(fileOnly.ok);
    CHECK(fileOnly.num == 1);
    CHECK(fileOnly.mode == TestMode::Fast);
}

TEST_CASE("Test CommandLine -- check setIgnoreCommand()") {
    std::optional<int32_t> foo;

    CommandLine cmdLine;
    cmdLine.add("--foo", foo, "");
    cmdLine.addIgnoreCommand("--xxx,0");
    cmdLine.addIgnoreCommand("--yyy,2");
    cmdLine.addIgnoreCommand("+zzz,0");
    cmdLine.addIgnoreCommand("-baz,0");

    CHECK(cmdLine.parse("prog --yyy --foo 456 --foo 123 --xxx +zzz+123+abc+456 -baz=blah"));
    // --foo 456 is skipped because it's not a real flag, it's --yyy's two parameters,
    // which are ignored
    CHECK(foo == 123);

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.empty());
}

TEST_CASE("Test CommandLine -- check setRenameCommand()") {
    std::optional<int32_t> foo;
    std::optional<int32_t> bar;
    std::vector<std::string> ext;
    std::vector<std::string> biz;

    CommandLine cmdLine;
    cmdLine.add("--foo", foo, "");
    cmdLine.add("--bar", bar, "");
    cmdLine.add("--ext", ext, "");
    cmdLine.add("+biz", biz, "");
    cmdLine.addRenameCommand("--xxx,--foo");
    cmdLine.addRenameCommand("--yyy,--bar");
    cmdLine.addRenameCommand("+ext,--ext");
    cmdLine.addRenameCommand("--qqq,+biz");

    CHECK(cmdLine.parse("prog --xxx 123 --yyy=456 +ext+lib+v --qqq=asdf --qqq=qwerty"));
    CHECK(foo == 123);
    CHECK(bar == 456);
    CHECK(ext == std::vector<std::string>{"lib", "v"});
    CHECK(biz == std::vector<std::string>{"asdf", "qwerty"});

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.empty());
}

TEST_CASE("Test CommandLine -- ignore and rename errors") {
    CommandLine cmdLine;
    CHECK(contains(cmdLine.addRenameCommand("--xxx"), "missing or extra comma"));
    CHECK(cmdLine.addIgnoreCommand("--yyy,--bar,baz").find("missing or extra comma") !=
          std::string::npos);
}

TEST_CASE("Test CommandLine enum options basic") {
    std::optional<TestMode> mode;

    CommandLine cmdLine;
    cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "Test mode selection");

    CHECK(cmdLine.parse("prog --mode fast"));
    CHECK(mode == TestMode::Fast);

    // Test help text includes valid options
    auto help = cmdLine.getHelpText("Test program", 100);
    CHECK(help.find("Valid options: 'fast', 'normal', 'slow', 'very-detailed-mode'") !=
          std::string::npos);
}

TEST_CASE("Test CommandLine -- enum options all values") {
    std::optional<TestMode> mode;

    CommandLine cmdLine;
    cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "Test mode");

    // Test all valid kebab-case values
    CHECK(cmdLine.parse("prog --mode fast"));
    CHECK(mode == TestMode::Fast);

    CHECK(cmdLine.parse("prog --mode normal"));
    CHECK(mode == TestMode::Normal);

    CHECK(cmdLine.parse("prog --mode slow"));
    CHECK(mode == TestMode::Slow);

    CHECK(cmdLine.parse("prog --mode very-detailed-mode"));
    CHECK(mode == TestMode::VeryDetailedMode);
}

TEST_CASE("Test CommandLine -- enum options invalid value") {
    std::optional<TestMode> mode;

    CommandLine cmdLine;
    cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "Test mode");

    CHECK(!cmdLine.parse("prog --mode invalid"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 1);
    CHECK(errors[0].message == "invalid value 'invalid', valid options are: 'fast', 'normal', "
                               "'slow', 'very-detailed-mode'");
}

TEST_CASE("Test CommandLine -- enum options case sensitive") {
    std::optional<TestMode> mode;

    CommandLine cmdLine;
    cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "Test mode");

    // CamelCase should not work
    CHECK(!cmdLine.parse("prog --mode Fast"));

    auto errors = cmdLine.getErrors();
    REQUIRE(errors.size() == 1);
    CHECK(errors[0].message == "invalid value 'Fast', valid options are: 'fast', 'normal', 'slow', "
                               "'very-detailed-mode'");
}

TEST_CASE("Test CommandLine -- enum options default value") {
    std::optional<TestMode> mode;

    CommandLine cmdLine;
    cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "Test mode");

    // No mode specified, should remain unset
    CHECK(cmdLine.parse("prog"));
    CHECK(!mode.has_value());
}

TEST_CASE("Test CommandLine -- enum options with short name") {
    std::optional<TestMode> mode;

    CommandLine cmdLine;
    cmdLine.addEnum<TestMode, TestMode_traits>("-m,--mode", mode, "Test mode");

    CHECK(cmdLine.parse("prog -m fast"));
    CHECK(mode == TestMode::Fast);

    CHECK(cmdLine.parse("prog --mode slow"));
    CHECK(mode == TestMode::Slow);
}

TEST_CASE("Test CommandLine -- enum options invalid value with valid prefix") {
    // Test invalid value that has a valid prefix
    {
        std::optional<TestMode> mode;
        CommandLine cmdLine;
        cmdLine.addEnum<TestMode, TestMode_traits>("--mode", mode, "Test mode");

        CHECK(!cmdLine.parse("prog --mode fast-invalid"));
        auto errors = cmdLine.getErrors();
        REQUIRE(errors.size() == 1);
        CHECK(errors[0].message ==
              "invalid value 'fast-invalid', valid options are: 'fast', 'normal', "
              "'slow', 'very-detailed-mode'");
    }
}

TEST_CASE("Test CommandLine -- ParseOptions::basePath") {
    std::error_code ec;
    fs::path testRoot = fs::path(findTestDir());
    fs::path nestedDir = testRoot / "nested";
    fs::path relFile = nestedDir / "file.svh";
    fs::path absFile = testRoot / "test.sv";

    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);

    std::optional<std::string> relOpt;
    std::optional<std::string> absOpt;
    std::optional<std::string> dashOpt;
    std::optional<std::string> globOpt;
    std::optional<std::string> rawOpt;

    CommandLine cmdLine;
    cmdLine.add("--rel-file", relOpt, "Rel file", "<file>", CommandLineFlags::FilePath);
    cmdLine.add("--abs-file", absOpt, "Abs file", "<file>", CommandLineFlags::FilePath);
    cmdLine.add("--dash-file", dashOpt, "Dash file", "<file>", CommandLineFlags::FilePath);
    cmdLine.add("--glob-file", globOpt, "Glob file", "<file>", CommandLineFlags::FilePath);
    cmdLine.add("--raw-str", rawOpt, "Raw string");

    CommandLine::ParseOptions parseOpts;
    parseOpts.ignoreProgramName = true;
    parseOpts.basePath = nestedDir;

    std::string absFileStr = getU8Str(absFile);
    std::array<std::string_view, 10> args = {"--rel-file",  "file.svh", "--abs-file",  absFileStr,
                                             "--dash-file", "-",        "--glob-file", ".../foo.sv",
                                             "--raw-str",   "file.svh"};
    REQUIRE(cmdLine.parse(args, parseOpts));

    // Process CWD must remain untouched.
    fs::path postCwd = fs::current_path(ec);
    REQUIRE(!ec);
    CHECK(postCwd == origCwd);

    fs::path canonRel = fs::weakly_canonical(relFile, ec);
    REQUIRE(!ec);
    fs::path canonAbs = fs::weakly_canonical(absFile, ec);
    REQUIRE(!ec);

    REQUIRE(relOpt.has_value());
    CHECK(*relOpt == getU8Str(canonRel));
    REQUIRE(absOpt.has_value());
    CHECK(*absOpt == getU8Str(canonAbs));
    REQUIRE(dashOpt.has_value());
    CHECK(*dashOpt == "-");
    REQUIRE(globOpt.has_value());
    CHECK(*globOpt == ".../foo.sv");
    REQUIRE(rawOpt.has_value());
    CHECK(*rawOpt == "file.svh");

    // An engaged empty basePath behaves like std::nullopt and resolves relative to process CWD.
    {
        CommandLine::ParseOptions emptyOpts;
        emptyOpts.ignoreProgramName = true;
        emptyOpts.basePath = fs::path{};

        std::optional<std::string> cwdRelOpt;
        CommandLine emptyCmd;
        emptyCmd.add("--rel-file", cwdRelOpt, "Rel file", "<file>", CommandLineFlags::FilePath);
        REQUIRE(emptyCmd.parse("--rel-file file.svh", emptyOpts));

        fs::path expectedCwdRel = fs::weakly_canonical(fs::path("file.svh"), ec);
        REQUIRE(!ec);
        REQUIRE(cwdRelOpt.has_value());
        CHECK(*cwdRelOpt == getU8Str(expectedCwdRel));
    }

    // When weakly_canonical fails (e.g. ELOOP on a cyclic symlink), FilePath falls back to
    // the basePath-joined path instead of discarding basePath.
    TempDir tempDir("slang_cl_basepath_test");
    fs::path loopLink = tempDir.path / "loop";
    std::error_code symEc;
    fs::create_symlink("loop", loopLink, symEc);
    if (!symEc) {
        std::error_code fallbackEc;
        fs::path canonLoop = fs::weakly_canonical(loopLink, fallbackEc);
#if !defined(_WIN32) && !defined(__wasi__)
        REQUIRE(fallbackEc);
#endif
        CommandLine::ParseOptions loopOpts;
        loopOpts.ignoreProgramName = true;
        loopOpts.basePath = tempDir.path;

        std::optional<std::string> fallbackOpt;
        CommandLine fallbackCmd;
        fallbackCmd.add("--fallback-file", fallbackOpt, "Fallback file", "<file>",
                        CommandLineFlags::FilePath);
        REQUIRE(fallbackCmd.parse("--fallback-file loop", loopOpts));
        REQUIRE(fallbackOpt.has_value());
        CHECK(*fallbackOpt == getU8Str(fallbackEc ? loopLink : canonLoop));
    }
}
