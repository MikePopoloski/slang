# slang-tidy

A SystemVerilog linter

## Configuration File

slang-tidy is configured with a [TOML](https://toml.io) file, `.slang-tidy.toml`. The file can be
given with the `--config-file` argument; otherwise `slang-tidy` searches for it from the directory
where it has been called up to the root directory, and uses the first one it finds.

An example of a configuration file:

```toml
# Rules applied in order on top of the default set of checks
checks = [
    "-*",
    "synthesis-only-assigned-on-reset",
    # "synthesis-register-has-no-reset",
    "style-enforce-port-suffix=error",
]

[config]
clkName = "clk"
clkNameRegexString = 'clk_signal\S*|clock_port\S*'
resetName = "rst_i"
resetIsActiveHigh = true # rst_i is active high
inputPortSuffix = ["_k"]
outputPortSuffix = ["_p"]
```

Both `checks` and `[config]` are optional. Because of the way TOML works, `checks` must come
before the `[config]` header: every key after a table header belongs to that table.

### Checks

`checks` is an array of rules that enable or disable a check or a group of checks. The rules are
applied in order on top of the defaults, so a later rule overrides an earlier one, severity
included. A single rule can also be written as a string, eg `checks = "-*"`:

```
Enable a check:   "synthesis-only-assigned-on-reset"
Disable a check:  "-synthesis-only-assigned-on-reset"
Enable a group:   "synthesis-*"
Disable a group:  "-synthesis-*"
Enable all:       "*"
Disable all:      "-*"
```

Each check identifier is composed of a group name, eg `style`, followed by a
hyphen `-` and the check name in lower case with hyphens, keeping acronyms as
one word (eg `style-always-ff-blocking` for `AlwaysFFBlocking`). See the output of
`--print-descriptions` to see the available checks and their config keys. Case and
hyphens in the check name are ignored, so `style-alwaysffblocking` works too. The
spelling with acronyms split letter by letter used by older versions (eg
`style-always-f-f-blocking`) is still accepted, with a warning.

Additionally, each check or group of checks can specify a severity level that
diagnostics are reported with, eg `"synthesis-*=error"`. These levels are `ignored`, `note`,
`warning`, `error` and `fatal`. Rules that enable or disable all checks (`"*"` and `"-*"`)
clear the severities set by earlier rules.

### Check configs

The `[config]` table sets options shared by the checks. The available options are:

|            Config             |   Type   |      Default         |
|:-----------------------------:|:--------:|:--------------------:|
|          **clkName**          |  string  |       "clk_i"        |
|    **clkNameRegexString**     |  string  | 'clk\S*\|clock\S*'   |
|         **resetName**         |  string  |       "rst_ni"       |
|     **resetIsActiveHigh**     |   bool   |        false         |
|      **inputPortSuffix**      | [string] |       ["_i"]         |
|     **outputPortSuffix**      | [string] |       ["_o"]         |
|      **inoutPortSuffix**      | [string] |       ["_io"]        |
| **moduleInstantiationPrefix** |  string  |        "i_"          |
|      **inputPortPrefix**      | [string] |        [""]          |
|     **outputPortPrefix**      | [string] |        [""]          |
|      **inoutPortPrefix**      | [string] |        [""]          |
|      **allowNestedAnon**      |   bool   |        false         |
|   **covergroupRegexString**   |  string  |     '^cg_\S*'        |
|   **coverpointRegexString**   |  string  |     '^cp_\S*'        |
|     **crossRegexString**      |  string  |    '^cross_\S*'      |
|      **enumRegexString**      |  string  |   '[a-z_0-9]+_e'     |
|     **structRegexString**     |  string  |   '[a-z_0-9]+_t'     |
|     **unionRegexString**      |  string  |   '[a-z_0-9]+_t'     |
|    **typedefRegexString**     |  string  |   '[a-z_0-9]+_t'     |

Values must have the type in the table: booleans are `true` or `false`, and a single string is
accepted for a list of strings. Write regexes as TOML literal strings, in single quotes, so that
their backslashes are kept as they are: in a double-quoted string `"clk\S*"` is an invalid escape
sequence and must be written `"clk\\S*"`.

**resetIsActiveHigh** describes the reset polarity of the design under test: set it to
`true` when the reset named by **resetName** is asserted high, and `false` when it is
asserted low. It defaults to `false` to match the default **resetName** of `rst_ni`.
The synthesis checks use it to work out which branch of an `if` inside an `always_ff`
is the reset branch.

`style-typedef-name` applies to all typedefs. If `style-enum-name`, `style-struct-name`,
or `style-union-name` are enabled, those checks take precedence for the corresponding
typedefs.

`--dump-config` prints the configuration in use as a TOML config file. The `checks` array
holds the rules of the config file, in order, with check names in their current spelling; rules
for checks that don't exist are dropped. The check configs that the file doesn't set are printed
as comments with their default value.

### Legacy configuration file

Older versions of slang-tidy used a custom format in a file named `.slang-tidy`:

```
Checks:
    -*,
    synthesis-only-assigned-on-reset,
    style-enforce-port-suffix=error

CheckConfigs:
    clkName: clk,
    clkNameRegexString: "clk_signal\S*|clock_port\S*",
    inputPortSuffix: [_k]
```

This format is deprecated and will be removed in a future release. It is still read, with a
warning, when the file is named `.slang-tidy`, or more generally when the file given with
`--config-file` does not end in `.toml`. When searching for the config file, a `.slang-tidy.toml`
is preferred to a `.slang-tidy` in the same directory, with a warning that the legacy file is
ignored. To convert a legacy file:

```
slang-tidy --config-file .slang-tidy --dump-config > .slang-tidy.toml
```

The converted file has the same rules as the legacy one, so a config that starts with `-*` still
disables the checks added in later versions. Delete the legacy file once it has been converted.

Note that the TOML format is stricter than the legacy one: booleans must be `true` or `false`
(not `1` or `0`), strings must be quoted, and a severity can't be empty (`style-*=` is
`style-*` in the legacy format).

## How to add a new check

1. Create a new `cpp` file with the name of the check in CamelCase format inside the check kind folder.
2. Inside the new `cpp` file create a class that inherits from `TidyChecks`. Use the `check` function to implement
   the code that will perform the check in the AST.
3. Use the `REGISTER` macro to register the new check in the factory.
4. Create the new tidy diagnostic in the `TidyDiags.h` file.
5. Add the new check to the corresponding map in the `TidyConfig` constructor.
6. Update the documentation accordingly
7. Add the new `cpp` file to CMakeLists.txt
