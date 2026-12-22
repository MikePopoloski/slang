# Change Log
All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](http://keepachangelog.com/)
and this project adheres to [Semantic Versioning](http://semver.org/).

## [Unreleased]
### Language Compatibility
* Many more LRM restrictions are now enforced, mostly as errors. These generally affect code that other tools reject as well. The main areas are:
  * Classes and randomization: `randomize` arguments must be simple names of properties of the object being randomized, instance constants (`const` properties without an initializer) can only be assigned in their class's constructor, `const ref` and `ref static` arguments must match exactly in overrides and prototypes, and operands of `foreach`, `solve before`, and `disable soft` constraints are checked
  * Expressions and types: `new` is only allowed as a variable initializer or the right-hand side of a blocking assignment, `$bits` requires a bitstream type, operators on enum operands produce the base type (so assigning the result back to an enum requires a cast), methods that modify an array or string require a modifiable lvalue, bounded queues with different bounds and signed packed arrays vs. unsigned arrays of signed elements are no longer matching types, and `void` values are rejected wherever a value is required
  * Concurrent assertions: clocking events, sampled value functions, sequence match items, assertion local variables, multiclocked sequences, and the clocking of `matched` and `triggered`
  * Coverage: bin values, counts, and transitions, `binsof` targets, covergroup methods called through the covergroup type, and changes to options that can only be set in the covergroup definition through `ref` arguments or assignments of whole option structs
  * Checkers and programs: writes to `input` checker formals, references to the enclosing scope from checker assertions, automatic checker output actuals, binding programs, and references to any item declared in a program from outside it. This reverts a change in v12.2 that allowed references to program parameters and subroutines; `defparam`s can still target program parameters
  * Primitives, specify blocks, and timing checks: UDP table rows and output fields, specify path terminals, timing check arguments and notifiers, and switch terminals
  * Ports and nets: duplicate port names, `reg` after a net type keyword, `vectored`, `scalared`, and strengths on interconnect nets, and resolution functions on nettype aliases
  * Procedural code: nonblocking assignments in constant functions, timing controls and task calls in `randsequence` code blocks, intra-assignment timing controls on compound assignments, and `defparam`s targeting their own instance array
  * Compiler directives inside primitives, checkers, and configs or in the middle of another directive, and unmatched `` `begin_keywords ``
* The following diagnostics are new or were previously hard errors. They are errors by default but can be downgraded, since other tools accept the corresponding code, and many are warnings in the compat modes:
  * [-Wnonstandard-instance-array-query](https://sv-lang.com/warning-ref.html#nonstandard-instance-array-query): array query functions (`$size`, `$left`, etc) on arrays of instances (thanks to @likeamahoney)
  * [-Wmissing-global-clocking](https://sv-lang.com/warning-ref.html#missing-global-clocking): global clock tasks like `$global_clock` without a global clocking block in scope (thanks to @Timmmm)
  * [-Wqualified-pure-virtual-call](https://sv-lang.com/warning-ref.html#qualified-pure-virtual-call): calls to a pure virtual method through `super` or a superclass scope (thanks to @hankhsu1996)
  * [-Wvirtual-visibility-mismatch](https://sv-lang.com/warning-ref.html#virtual-visibility-mismatch): changing the visibility of an inherited virtual method
  * [-Wautomatic-class-property](https://sv-lang.com/warning-ref.html#automatic-class-property): class properties declared `automatic`
  * [-Wnonrand-struct-member](https://sv-lang.com/warning-ref.html#nonrand-struct-member): non-`rand` members of unpacked structs and unions in `solve before`, `unique`, and `disable soft` constraints
  * [-Wtype-ref-var](https://sv-lang.com/warning-ref.html#type-ref-var): type references used as a variable's type without a preceding `var` keyword (now also checked for `for` loop variables)
  * [-Wnonprocedural-assign](https://sv-lang.com/warning-ref.html#nonprocedural-assign): assignment, increment, and decrement operators in module, generate block, and class scope variable initializers and in coverpoint expressions
  * [-Wblocking-in-always-ff](https://sv-lang.com/warning-ref.html#blocking-in-always-ff): `wait`, `wait_order`, and `expect` statements in `always_ff` procedures
  * [-Wlhs-pattern-width](https://sv-lang.com/warning-ref.html#lhs-pattern-width) and [-Wlhs-pattern-rhs-width](https://sv-lang.com/warning-ref.html#lhs-pattern-rhs-width): width mismatches in left-hand assignment patterns
  * [-Wnonstandard-config-select](https://sv-lang.com/warning-ref.html#nonstandard-config-select): generate loop selects in config instance paths, like `instance top.g[0].u`
  * [-Wtimescale-repeat-adds](https://sv-lang.com/warning-ref.html#timescale-repeat-adds): repeated `timeunit` declarations that add a value not given previously
  * [-Wedge-path-no-data-source](https://sv-lang.com/warning-ref.html#edge-path-no-data-source): edge identifiers on specify paths without a data source, like `(posedge clk => q)`
  * [-Wudp-init-val-form](https://sv-lang.com/warning-ref.html#udp-init-val-form): UDP initial values not written as `1'b0`, `1'b1`, `1'bx`, `1`, or `0`
  * [-Wiface-method-default-not-const](https://sv-lang.com/warning-ref.html#iface-method-default-not-const): non-constant default argument values in interface class methods
* Added new warnings for questionable but legal code: [-Wconst-reassign](https://sv-lang.com/warning-ref.html#const-reassign), [-Winvalid-clocking-delay](https://sv-lang.com/warning-ref.html#invalid-clocking-delay), [-Wcoverage-bin-value](https://sv-lang.com/warning-ref.html#coverage-bin-value), [-Wcoverage-bin-count](https://sv-lang.com/warning-ref.html#coverage-bin-count), [-Wplusargs-format](https://sv-lang.com/warning-ref.html#plusargs-format), and [-Wnotifier-width](https://sv-lang.com/warning-ref.html#notifier-width). The new [-Wsolve-before-type](https://sv-lang.com/warning-ref.html#solve-before-type) (thanks to @hankhsu1996) and [-Wnonstandard-pattern-type](https://sv-lang.com/warning-ref.html#nonstandard-pattern-type) are only enabled by `-Wpedantic`
* The following are now allowed:
  * Attributes on generate regions
  * Packages with the same name in different libraries; references resolve to the referencing code's own library first, then to the highest priority library
  * Indexing interface instance arrays reached through a virtual interface
  * Assigning interface instances within a configuration to virtual interfaces, unless a config rule changes the definition or parameters of an instance inside the interface (which `--allow-virtual-iface-with-override` now also allows). Config cell rules also no longer apply to the interface named by a virtual interface type
* The following now behave as the LRM specifies:
  * Untyped parameters assigned an unbased unsized literal (like `'1`) are one bit wide
  * Reversed range selects are treated as entirely out of bounds: reads return the type's default value and writes are ignored
  * Parameters declared in named blocks, tasks, and functions are regular parameters that can be overridden with `defparam`. When multiple `defparam`s target the same parameter, the last one wins
  * Duplicate package and config definitions use the last definition, as modules already did
  * Simple names of tasks, functions, named blocks, and generate blocks are found by upward hierarchical lookup, including `disable` targets and tasks called without parentheses. The scope arguments of `$dumpvars`, `$sdf_annotate`, and the assertion control tasks can also name instances in a parent instance
  * `expect` statements no longer infer their clock from the enclosing procedure, `$global_clock` in named sequences and properties and in checker actual arguments is resolved where it is ultimately used, and reads in immediate assertion conditions no longer prevent clock inference
  * Modules with a `.*` port list take their package imports from the extern declaration, and report errors for their own parameter port lists and header imports
  * Non-first ANSI ports that only specify a direction follow the same net / variable rules as the first port
  * Nettype aliases are the same nettype as their target
  * Coverpoints with no data type take the self-determined type of their expression
  * Untyped sequence and property actual arguments are cast to their self-determined type before substitution
  * Single-value `PATHPULSE$` specparams are pulse control specparams
  * `$typename` prefixes class type names with their defining scope, and `$scale` takes a time value and returns a `real`
  * Format strings of `$sscanf`, `$fscanf`, and `$value$plusargs` are checked at compile time
  * Writes from tasks and class methods called by `always_comb`, `always_latch`, and `always_ff` procedures are attributed to the calling procedure when checking for multiple drivers
  * All declarators of a declaration with an anonymous struct or union type share the same type, so they are assignment compatible and get the same `$typename`

### Notable Breaking Changes
* Enum element ranges (like `enum { A[N] }`) must now be integer literals, as required by the LRM. Non-literal ranges were previously accepted with a warning; they are now a hard error and the `-Wenum-range` warning has been removed
* The misspelled `--allow-bare-value-param-assigment` option has been renamed to `--allow-bare-value-param-assignment` (thanks to @hankhsu1996)
* With `-E --directives`, directives that have already been evaluated (conditionals, macro definitions) and the text of inactive conditional branches are no longer included in the output; only directives that still affect compilation (like `` `timescale ``) are kept (thanks to @AndrewNolte)
* The `IgnoreUninstantiatedModules` and `CheckUninstantiated` compilation flags have been renamed to `IgnoreUnusedCode` and `ElaborateUninstantiated`

### New Features
* Added a family of tautological comparison warnings, modeled after the similarly named clang warnings and controlled by the new `-Wtautological-compare` group:
  * [-Wtautological-self-compare](https://sv-lang.com/warning-ref.html#tautological-self-compare): comparing an expression with itself, like `a < a`
  * [-Wtautological-range-compare](https://sv-lang.com/warning-ref.html#tautological-range-compare): comparing against a constant outside the range of the other side, like `a == 20` for a 4-bit `a`
  * [-Wtautological-limit-compare](https://sv-lang.com/warning-ref.html#tautological-limit-compare): comparing against a constant at the limit of that range, like `a >= 0` for an unsigned `a` (in `-Wextra`)
  * [-Wtautological-bitwise-compare](https://sv-lang.com/warning-ref.html#tautological-bitwise-compare): masks that make an equality impossible, like `(a & 4) == 8`
  * [-Wtautological-overlap-compare](https://sv-lang.com/warning-ref.html#tautological-overlap-compare): combinations like `a != 1 || a != 2`
  * [-Wtautological-negation-compare](https://sv-lang.com/warning-ref.html#tautological-negation-compare): combinations like `a || !a`
* Added [-Wprefer-localparam](https://sv-lang.com/warning-ref.html#prefer-localparam), which warns about using `parameter` where it's a synonym for `localparam` (thanks to @Timmmm)
* Added [-Wqueue-bound](https://sv-lang.com/warning-ref.html#queue-bound), which warns when elements beyond the bound of a bounded queue are discarded
* Added [-Wundriven-port-instance](https://sv-lang.com/warning-ref.html#undriven-port-instance) and [-Wpartially-undriven-port](https://sv-lang.com/warning-ref.html#partially-undriven-port), which warn about output ports that are not driven, or only partially driven, in a specific instance given its parameter values
* Added a `lint_waive` comment directive, which waives a list of warnings for a single line. See the [user manual](https://sv-lang.com/user-manual.html) for details
* Added new options:
  * `--allow-directive-space` allows whitespace between the grave character and a directive or macro name (included in all compat modes)
  * `--allow-bare-cr` keeps a carriage return that isn't followed by a newline from ending a line comment or string literal
  * `--allow-multi-driven-dynamically-sized-arrays` suppresses multiple driver errors for dynamic arrays, associative arrays, and queues (thanks to @hankhsu1996)
  * `--preprocess-lines` emits `` `line `` directives in preprocessed output so that original file names and line numbers are preserved (thanks to @AndrewNolte)
  * `--macro-prefix-map` rewrites path prefixes in the file names that `` `__FILE__ `` expands to (thanks to @hankhsu1996)
  * `--ignore-unused-code` skips semantic checking of modules, interfaces, and programs that are never instantiated and generic classes that are never specialized, matching other tools that only report parse errors for such code
  * `--cst-json-source-info` includes the source file, line, and column of each syntax node in CST JSON output (thanks to @FrankOu2001)

### Improvements
* Width truncation warnings now account for masking with `&`, right shifts by a constant, division and modulus, and leading zeros in concatenations, which removes false positives for code like `logic [3:0] y = x & 8'h0F;`
* The case statement warnings ([-Wcase-dup](https://sv-lang.com/warning-ref.html#case-dup), [-Wcase-enum](https://sv-lang.com/warning-ref.html#case-enum), [-Wcase-outside-range](https://sv-lang.com/warning-ref.html#case-outside-range), etc) now also apply to case generate constructs, case property expressions, and randsequence case productions where relevant
* [-Wuseless-cast](https://sv-lang.com/warning-ref.html#useless-cast) no longer warns about size casts whose width is computed (e.g. from a parameter)
* Sequence and property declarations are now checked for local variable flow and property-typed formal rules even if they are never instantiated
* Performance improvements for constant evaluation of large local variables and expensive function calls
* Improved the wording, details, and locations of many diagnostics, removed duplicate and follow-on errors, and improved parser recovery for some common mistakes. Diagnostics from command files now include the location of the option
* AST JSON source ranges are more accurate for nodes from expanded macros, and include the location of the original macro definition (thanks to @hankhsu1996)
* Release packages now include `slang-hier`, `slang-reflect`, `slang-tidy`, and `slang-unifdef` in addition to the main `slang` binary
* Options given on the command line now always override the same options in a command file, even when the command file comes after them (thanks to @hankhsu1996)

### Fixes
* Fixed many cases of valid code being rejected, including:
  * Classes: interface class method implementations with derived return types
  * Randomization: `randomize` arguments naming inherited properties, `rand_mode()` and `constraint_mode()` called as statements, and members of `rand` packed structs and unions in constraints
  * Assertions: actual arguments that admit an empty match
  * Declarations: `ref static` in non-ANSI ports, and array iterator variables and the `index` method outside procedural code
* Fixed invalid code not being diagnosed, including: package exports of names imported from a different package, references to the first `$unit` item declared after a module, decimal literals like `7'd1z`, `$countdrivers` arguments that aren't scalar nets or bit-selects, implicit port connections using later imports or implicit nets, invalid `randomize` arguments, `randomize() with ()` being treated as unrestricted, `rand_mode()` queries on arrays and structs and its handling of `rand` object handles, self-referential parameters through function types, implementations of `extern` interface methods (thanks to @hankhsu1996), and errors in the default values of parameters overridden from the command line (thanks to @hankhsu1996)
* Fixed a variety of name lookup bugs, involving lookups that allow later declarations, interfaces used as virtual interface types (thanks to @hankhsu1996), names in non-ANSI interface port dimensions, qualified lookup of interface class methods, `this` in `super.randomize()` constraints, and implicit nets created for names that aren't nets
* Fixed constant evaluation and elaboration bugs: x/z indices and part-select bases now follow the LRM (returning the default value with an [-Windex-oob](https://sv-lang.com/warning-ref.html#index-oob) warning), `defparam`s to untyped parameters and with NaN or `$` values, string replications ignoring `--max-constant-size`, default arguments referring to earlier formals, and `$random` binding its argument as an input (thanks to @hankhsu1996)
* Fixed classes: built-in methods on `std` classes and interface classes (thanks to @hankhsu1996), spurious errors in classes with invalid bases, and coverage option structures not having fields
* Fixed preprocessor and parser bugs with 1800-2023 `` `ifdef `` expressions and `__FILE__` after `` `line `` directives
* Fixed false positives in -Wshadow-value, -Wundriven-port, -Wunused-assertion-decl, -Wrandomize-var-shadow, and self-compare and unsequenced access checks. Also fixed missed diagnostics from multiple driver checks through `ref` ports, sequence length and multiclock analysis, and local variable flow through zero-minimum repetitions
* Fixed the arguments of recursive property placeholder instances not being bound and checked (thanks to @hankhsu1996), and assertion arguments written inside another expanded argument (like `q(u(y))`) silently binding as invalid
* Fixed [-Wcase-gen-dup](https://sv-lang.com/warning-ref.html#case-gen-dup) and [-Wcase-gen-none](https://sv-lang.com/warning-ref.html#case-gen-none) printing `<unset>` for type reference conditions, diagnostics from speculatively evaluated calls being reported, and the "in N instances" note miscounting instances
* Fixed crashes, infinite recursion, and internal errors on enums declared inline, interfaces containing a virtual interface of themselves (thanks to @hankhsu1996), class specializations created while visiting the AST, `super` without a member name, and symbols missing names due to parse errors
* Fixed driver and diagnostic option bugs: `-Wnone` with `-Wno-error=` (thanks to @hankhsu1996), non-deterministic ordering of multiple driver diagnostics, data races when constructing `Driver` objects concurrently, and depfile options being offered by tools that ignore them
* Fixed file dependency discovery for depfiles and library loading ignoring `checker` declarations (thanks to @Timmmm), reporting nested or imported declarations as missing, and losing dependencies on interfaces (thanks to @AndrewNolte)
* Fixed DPI import and export checking for packed vs unpacked open arrays and packed types with different signedness
* Fixed the result types of array query functions on associative arrays (thanks to @hankhsu1996)

### Tools & Bindings
#### slang-tidy
* Config files are now written in TOML and named `.slang-tidy.toml`, with a `checks` array that uses the same rule syntax as before and a `[config]` table for check options. Errors and warnings in config files now point to the offending line and column. The legacy format is still read for one release with a deprecation warning; convert an existing file with `slang-tidy --config-file .slang-tidy --dump-config > .slang-tidy.toml`. `--dump-config` now prints the config's rules in order, so a dumped config means the same thing when read back (thanks to @spomata)
* Legacy config files now support `#` comments (thanks to @spomata)
* Check names in config files now keep acronyms together (e.g. `style-always-ff-blocking` instead of `style-always-f-f-blocking`); the old spellings are deprecated but still accepted (thanks to @spomata)
* Added new checks: `ConcurrentAssertHasFailAction` and `ConditionalOperatorPrecedence` (thanks to @vajeetha), `UserClassDerivesFromUVMBase` (thanks to @svenka3), and `ArraySumOverflow`, which finds `sum()` reductions in constraints that can silently wrap (thanks to @vajeetha)
* Added more checks from @vajeetha:
  * Constraints: `RandDynamicArrayHasSizeConstraint` (rand dynamic arrays and queues without a `size()` constraint), `NoRandomSystemFunctionInConstraint` (`$random`, `$urandom`, and similar calls in constraints), `DistItemsOverlap` (overlapping `dist` items), and `NoVoidCastOfRandomize` (`randomize()` results discarded with a void cast)
  * Assertions: `RoseFellOnMultiBitExpression` (`$rose` and `$fell` on expressions wider than one bit)
  * A new DPI group, disabled by default: `NoFourStateDpiArgs` and `NoFourStateDpiReturn` (4-state DPI argument and return types), `DpiFourStateToTwoStateArg` (4-state values passed to 2-state DPI inputs), and `DpiCallInClockedBlock` (DPI calls in clocked `always` blocks)
  * A new Coverage group: `CovergroupNotConstructed` (covergroup class properties that are never constructed)


## [v12.3] - 2026-12-22
### Language Compatibility
* The following were hard errors and are now diagnostics that are errors by default but can be downgraded, since other tools accept the corresponding code. Many are warnings in the compat modes:
  * [-Wqualifier-not-first](https://sv-lang.com/warning-ref.html#qualifier-not-first): out-of-order `pure` and `extern` qualifiers on class members
  * [-Wempty-class-params](https://sv-lang.com/warning-ref.html#empty-class-params): empty parameter assignments (`#()`) on a non-generic class
  * [-Wgeneric-class-scope](https://sv-lang.com/warning-ref.html#generic-class-scope): referring to a generic class with `::` without parameter assignments
  * [-Wrandomize-override-visibility](https://sv-lang.com/warning-ref.html#randomize-override-visibility): `pre_randomize` and `post_randomize` overrides that aren't public
  * [-Wconst-no-initializer](https://sv-lang.com/warning-ref.html#const-no-initializer): `const` variables without an initializer
  * [-Wbind-type-not-found](https://sv-lang.com/warning-ref.html#bind-type-not-found): bind type parameter overrides whose types can't be found in the source scope
  * [-Wformat-type](https://sv-lang.com/warning-ref.html#format-type), [-Wformat-unspecified-type](https://sv-lang.com/warning-ref.html#format-unspecified-type), and [-Wformat-no-arg](https://sv-lang.com/warning-ref.html#format-no-arg): format argument type errors, which no longer invalidate the call expression. Format arguments whose types come from type parameters are no longer checked outside of elaboration tasks
  * [-Wnonstandard-pattern-context](https://sv-lang.com/warning-ref.html#nonstandard-pattern-context): untyped assignment patterns as an operand of an equality comparison, which infer their type from the other operand
  * [-Wnonstandard-stream-size-cast](https://sv-lang.com/warning-ref.html#nonstandard-stream-size-cast): size casts of streaming concatenations, like `16'({>>{x}})`
  * [-Wnonstandard-null-edge](https://sv-lang.com/warning-ref.html#nonstandard-null-edge): `null` as an edge event expression, which never triggers
  * [-Wifnone-edge-sensitive](https://sv-lang.com/warning-ref.html#ifnone-edge-sensitive): edge-sensitive `ifnone` specify paths
  * [-Wudp-row-conflict](https://sv-lang.com/warning-ref.html#udp-row-conflict): conflicting UDP table rows, which are now also detected correctly for rows with a `-` output and a `?` or `b` current state
  * [-Wvirtual-iface-hier-ref](https://sv-lang.com/warning-ref.html#virtual-iface-hier-ref): interfaces used as virtual interface types that contain hierarchical references to objects outside their body
  * [-Wnonstandard-empty-assoc-pattern](https://sv-lang.com/warning-ref.html#nonstandard-empty-assoc-pattern): empty assignment patterns (`'{}`) for associative arrays, which produce an empty array
* [-Wnested-solve-before](https://sv-lang.com/warning-ref.html#nested-solve-before) is no longer an error by default and is now only enabled by `-Wpedantic`
* The following are now allowed:
  * `$timeunit` and `$timeprecision` in constant expressions, and calls to void functions in constant functions
  * Empty arguments in calls to user-defined system tasks and functions
  * Automatic variables in intra-assignment delays of nonblocking assignments, and nonblocking event triggers (`->>`) where blocking timing controls are disallowed
  * Recursive property instances after an implication or followed-by whose antecedent always spans at least two clock ticks, and `matched` on sequences with a different end clock
  * In 1800-2023 mode, constraint subexpressions with operands that are neither integral nor real (such as string comparisons) if they don't involve random variables
  * Module parameters in state-dependent specify path conditions, and non-random state variables in uniqueness constraints
  * Assignments between unpacked arrays whose inner dimensions mix fixed and dynamic sizes, like `int[][]` to `int[2][100:1]`
  * Real and wider index arguments to queue `insert` and `delete`, which are converted like any `integer` argument
  * DPI functions returning enums with a small value base type, like `int`
  * Assignments to pattern variables and to `randsequence` production value variables
  * Checker formals bound to const casts or automatic values in immediate and deferred assertions in checker procedures, and covergroup instances in checker procedures
  * Concatenations of interconnect nets as port connections
  * UDP rows with all `x` inputs and a `-` output when the current state is `x`
  * Member selects on non-name expressions of virtual interface type, such as a function call that returns a virtual interface
  * Struct and union types declared inline as type parameter values
  * Nested negation in 1800-2023 `` `ifdef `` expressions
* The following now behave as the LRM specifies:
  * A name imported through a wildcard import stays visible even if a later wildcard import provides the same name, and a wildcard import no longer collides with the implicit name of an unnamed generate block
  * Default clocking applies to nested module and interface declarations
  * Nested modules and programs with parameter ports that all have defaults are implicitly instantiated
  * Subroutines declared in generate blocks take the default lifetime of their enclosing module or interface
  * Non-ANSI `inout` ports that only specify a data type are nets
  * Interconnect ports and nets with packed dimensions are untyped
  * Coverpoint bin values are cast to the coverpoint's type, and coverpoint and bin names no longer hide outer identifiers in bin expressions
  * `&&` has higher precedence than `||` in cross bins select expressions
  * `%p` prints integral values in decimal without a size or base
  * Parameter overrides in a config `use` clause that selects a nested config apply to that config's top cell
  * The `SV_COV_*` coverage macros can be redefined and undefined, and the `reset` and `resetall` pragmas reset diagnostic state set by `` `pragma diagnostic `` and `lint_off` / `lint_save` comments
  * UDP table rows are checked against whether the primitive is sequential during elaboration, so UDPs with a `.*` port list use the extern declaration's ports
### New Features
* Added the `--relax-array-state-conversions` option, which allows assignments between unpacked arrays whose element types differ only in four-statedness (included in the vcs and all compat modes)
### Improvements
* Performance improvement for sorting many diagnostics inside nested macro expansions (thanks to @vorsicht80)
* Improved parser recovery for mixed `for` loop initializers, misplaced gate strengths, and extra delay values
* Unknown module errors caused by a config's library restrictions now point to definitions in other libraries
### Fixes
* Fixed many cases of valid code being rejected, including:
  * Classes: extern constructor prototypes using `default`, `this` in class covergroups, bit-stream casts of `this` when a base class has local members, streaming unpacks into class handles, `super.new` calls inside `begin`-`end` blocks, class members accessed from cross bin expressions, and block events on class methods named through a class handle
  * Randomization: sized literals as `randsequence` weights
  * Assertions and checkers: immediate assertions in concurrent assertion action blocks, empty clocking event arguments to sampled value functions, a missing semicolon before `endsequence`, bit-stream cast compatible arguments to typed formals, `$inferred_clock` defaults on event-typed formals, `matched` operands combined with operands on a different clock, checker variables in generate blocks, and `for` loop variables in checker procedures
  * System tasks: `$fread` into unpacked structs, integral values as string arguments, `%u` and `%z` with unpacked unions, empty `$assertcontrol` arguments, `ref static` arguments in `$monitor` and members of static structs passed to `ref static` arguments, and `void'($stacktrace)`
  * Declarations and nets: scoped type names as struct pattern keys, attributes on extern prototypes and UDP ports, extern prototypes in interface generate blocks, interconnects on primitive terminals, `[0:0]` vectored nets, packed dimensions on soft unions, struct member selects in net aliases, force and release of nets with a user-defined nettype and driving whole elements of arrays of them, string literal casts to byte arrays, queues as DPI open array actuals, and X/Z-extended values for 4-state enums
* Fixed name lookup bugs involving later variables hidden by top-level instances of the same name and `--allow-use-before-declare` in coverpoints and crosses
* Fixed constant evaluation and elaboration bugs: unsized literals wider than 32 bits with a leading x or z, selects of signed packed arrays losing non-standard dimension bounds, and `%m` in constants of cached instances
* Fixed classes: sharing of generic class specializations with matching integral types, spurious type mismatches in uninstantiated generic classes, built-in methods being reported as hiding inherited interface prototypes, and spurious recursive parameter errors when comparing virtual interface types
* Fixed preprocessor and parser bugs with directives in skipped macro definitions, back-to-back macro pastes, protected envelopes, `--directives` output (thanks to @AndrewNolte), tagged union expressions and patterns, `type(T)'(expr)` casts, `@((a) iff b)`, an infinite loop expanding macro arguments that concatenate a token with an undefined macro usage (thanks to @kjoonha), and `` `include `` names with no closing quote losing their last character (thanks to @kjoonha)
* On Windows, file names that aren't valid UTF-8 in `` `include `` and `` `line `` directives and library map files are now reported as errors instead of causing an internal error (thanks to @kjoonha)
* Fixed false positives from equivalence checks of type reference expressions, the duplicate timing path check, multiple driver checks for streaming `with` ranges (thanks to @hankhsu1996) and user-defined nettype arrays, `always_comb` timing checks for event-typed arguments, set coverage bin type errors on invalid coverpoints, and sequence no-match checks for `intersect` and `within` with goto and nonconsecutive repetitions (thanks to @hankhsu1996). Also fixed missed diagnostics from multiple driver checks for `for` loops with non-constant conditions
* Fixed crashes and internal errors on comparisons of unpacked union constants and misaligned trivia (thanks to @KitaevKN), `this.P` in the type of a class property, invalid event terminals in system timing checks (thanks to @KitaevKN), and enum initializers that exceed the constant size limit (thanks to @KitaevKN)
* Fixed driver and diagnostic option bugs: unit `-W` options not applying to included files or overriding unrelated global options (thanks to @hankhsu1996), `--diag-json` output not being written in `--parse-only` mode (thanks to @FrankOu2001), and diagnostics suppressed by path or waived counting toward the error limit (thanks to @hankhsu1996)
* Fixed instance caching being disabled for whole subtrees when processing hierarchical assignments (thanks to @dannyoler), and `%m` in uninstantiated scopes blocking instance caching
* Fixed DPI signature checking of imports and exports in uninstantiated scopes (thanks to @hankhsu1996)

### Tools & Bindings
#### pyslang
* Added bindings for the `ChargeStrength` and `DriveStrength` enums, `Compilation.simulationTimeUnit`, and `SourceManager` include order settings (thanks to @hankhsu1996)


## [v12.2] - 2026-11-20
### Language Compatibility
* Parameters and other non-signal items declared in a program can now be referenced hierarchically from outside the program (including via `defparam`); only references to nets and variables declared in a program are errors, as specified by the LRM
* Parameters declared in generate regions are now overridable, since generate regions have no semantic meaning
* `export p::*` now exports names that `p` itself wildcard-imported and exported from another package
* Unpacked byte arrays with no format specifier are now formatted as strings in elaboration system tasks

### Improvements
* [-Wunsized-concat](https://sv-lang.com/warning-ref.html#unsized-concat) no longer warns about a single-element concatenation used as the count of a replication, like `{{4}{foo}}`
* Statements in the items of a case statement with a constant case expression that are not selected are now treated as unevaluated, so they no longer report warnings like out of bounds selects, matching the behavior of untaken `if` branches and conditional operators (thanks to @likeamahoney)
* Added `Compilation::DiagnosticCapture` to the API, for capturing diagnostics issued while operating on an already-elaborated compilation (thanks to @povik)
* The UDP edge coverage check no longer takes exponential time for UDPs with many inputs, and its notes listing missing rows are now complete
* AST JSON is no longer written for designs with fatal errors, which could previously hang on large recursive hierarchies

### Fixes
* Fixed a crash when constructing an AST with an invalid class method specifier
* Fixed randsequence `case` productions selecting the wrong production for items after one that lists more than one expression
* Fixed slicing of packed port connections across multidimensional instance arrays whose dimensions have different sizes, which assigned the wrong bits to each instance
* Fixed nested type operators like `type(type(x))` resolving to the type reference itself instead of the type of `x` when used in a type comparison or case statement
* Fixed a crash when evaluating a `foreach` loop in a constant function whose trailing loop dimensions are skipped (e.g. `foreach (arr[i,])`)
* Fixed unsized literals whose high order bit is `x` or `z` (like `'hx3`) being zero-extended instead of extended with `x` or `z` to the size of the expression containing them
* Fixed out of bounds bits of a part-select of a two-state vector reading as `x` instead of `0` in constant expressions
* Fixed replicated assignment patterns for structs (like `'{3{-1}}`) converting every replica to the types of the first members instead of each member's own type, which produced malformed values and could crash constant evaluation. These patterns are now expanded into simple assignment patterns in the AST
* Fixed an internal assertion when a subroutine with more than one statement contains an invalid statement that has nested blocks, such as a `fork`-`join` in a function; statements inside a disallowed `fork` block are now also checked for errors
* Fixed a bug where interfaces that contain a modport with export methods followed by another modport without export methods would lose track of their exports (thanks to @hankhsu1996)
* Fixed calls to functions with static variables being folded to a constant when evaluated speculatively (e.g. as a select index), which gave incorrect results for functions that modify that state
* Fixed the implicit return value variable of static functions to have static lifetime
* Fixed several internal assertions related to invalid syntax and to assignment patterns on the left-hand side of assignments
* Fixed type parameters of class specializations and instances that default to a type declared inline (like an enum or struct) being treated as different types when the default is used in more than one place
* Fixed an internal assertion on a function call cycle through the function's return type
* Fixed false "default value must exactly match" errors for out-of-block method definitions whose default argument values need conversion to the argument type
* Fixed left-justified `%-` format fields of hex, octal, and binary values printing a different number, and of strings padding on the wrong side (thanks to @hankhsu1996)
* Fixed pattern variables declared in conditional expressions being rejected in constant functions as not declared locally
* Fixed `this` being disallowed in enum value initializers inside class methods
* Fixed values of enums declared in an interface not being usable in that interface's modport expressions
* Fixed an internal assertion when a scoped name (like `p::a` or `C::b`) or a member access refers to a symbol from within its own type; this is now reported as a recursive definition
* Fixed an internal assertion when a UDP table row has no input fields
* The prebuilt Windows release binary is now built in the Release configuration; it was previously an unoptimized Debug build (thanks to @dirk-seynhaeve)
* `$past_gclk` and `$future_gclk` now return the type of their argument
* Nested modules are no longer implicitly instantiated when they are instantiated in generate blocks or other nested modules
* Fixed parsing precedence of the conditional operator relative to the `->` and `<->` implication operators
* Fixed constant evaluation of `inside` ranges with `$` bounds outside of parameter initializers
* Fixed index locator methods (`find_index`, etc) returning element offsets instead of actual indices for fixed-size arrays whose range doesn't start at zero or is descending
* Fixed `%0t` not being treated as a minimum width format specifier
* Fixed the string `hextoa`, `octtoa`, and `bintoa` methods to print two's complement bits for negative values instead of a sign
* Fixed `%p` formatting of empty associative arrays and untagged unpacked unions
* Fixed associative array pattern default values not being converted to the element type
* Fixed constant evaluation of if-else-if chains to stop at the first matching condition for plain and priority `if` statements
* Fixed negative `repeat` counts in constant evaluation; they are now treated as zero
* Fixed packed union member reads in constant evaluation not converting to the member's signedness and state
* Fixed real absolute tolerances for integral values being rounded instead of truncated
* Fixed checker formal default values being bound in the wrong scope when filled by a wildcard connection
* Fixed library-specific config cell rules that don't name a use cell (like `cell lib.foo use #(...)`)
* Fixed spurious "minimum is greater than maximum" errors for sequence ranges whose minimum fails to evaluate
* Fixed recursive macros passed as arguments from their own body overflowing the stack
* Fixed an overflow when computing the width of a replication with very large operands
* Fixed glob patterns with a trailing double star (like `foo**`) failing to match an empty tail
* Fixed port direction tokens on interface ports being dropped from the syntax tree
* Fixed a use-after-free when visiting nested generic classes during elaboration (thanks to @vorsicht80)
* Fixed ICE when evaluating a queue `delete` call with a non-constant index
* Fixed ICE in analysis of procedural checker instances with unconnected output ports
* Fixed ICEs on a variety of invalid code, including: case generate conditions with an invalid type reference, invalid primitive instance delays, parenthesized sequence and property operators in event expressions, unnamed DPI arguments, enums with non-integral base types, `randc` methods, `unique` / `priority` if statements matching nothing in constant functions, `let` instances with mismatched typed arguments, range items in uniqueness constraints, randsequence rules with a weight block and no productions, explicit imports matching implicit generate block names, and invalid upward virtual interface name usage

### Tools & Bindings
#### slang-tidy
* Fixed skip paths in config files erroneously matching files in the parent directory and in sibling directories that share a name prefix
* Fixed the return code being zero on failure when run with `--quiet`

#### rewriter
* Fixed the `--exclude-skipped` flag doing the opposite of its description


## [v12.1] - 2026-10-25
### Fixes
* Fixed missing type checking of case property expression items against the case expression; incompatible types are now correctly reported as errors
* `dist` expressions now have a result type of `logic` instead of `void`, matching the `inside` operator
* Fixed `$sdf_annotate` to allow empty optional arguments and to correctly type check all of its string arguments
* Fixed ICE during constant evaluation of `repeat` loop with `real` count (thanks to @sifferman)
* Fixed replication operator to allow a literal zero count when the operand is a string literal, resulting in the empty string (thanks to @hankhsu1996)
* Fixed bit-selects and part-selects of signed packed arrays declared via a typedef incorrectly producing a signed result
* Fixed constant evaluation of slice stores that run past the end of an array or queue writing one element past the end
* Fixed constant conversion of integral values with X/Z bits to strings incorrectly removing bytes that have known 1 bits
* Fixed `$sformatf` to accept unpacked arrays of `byte` for `%s` arguments and for the format string
* Fixed `$sformatf` results incorrectly containing null characters (e.g. from `%c` of 0)
* Fixed the string `atoi` family of methods to require the scan to start with a digit before accepting underscores
* Fixed the string `atoreal` method to only accept a valid real constant, rather than everything `strtod` accepts
* Fixed the string `realtoa` method to produce the shortest representation that reads back as the same value
* Fixed a case where references through an interface port were considered hierarchical references, preventing them from being used in `$bits`, `type()`, and net alias expressions (thanks to @hankhsu1996)
* Fixed instance caching incorrectly sharing bodies for instances that call subroutines or instantiate sequences / properties via upward name lookup (thanks to @hankhsu1996)
* Fixed crashes on struct and union members that declare an inline enum type (thanks to @hankhsu1996)
* Fixed instance caching incorrectly sharing a body between instances given `0.0` and `-0.0` as parameter values (thanks to @hankhsu1996)
* Fixed instance caching incorrectly sharing a body between instances whose implicitly typed parameters are given the same integer at different widths or signedness (thanks to @hankhsu1996)
* Fixed generic class specializations incorrectly being merged when their value parameters compare equal but are not identical (thanks to @hankhsu1996)
* Fixed a race condition when computing line offsets for a file from multiple threads (thanks to @hankhsu1996)
* Fixed sizing of the operand of a cast to an enum type; it now takes the enum's width as its context (thanks to @hankhsu1996)
* Fixed constant evaluation of a conditional operator with an unknown condition to return the operand value when both operands are equal (thanks to @hankhsu1996)
* Fixed struct member default values not being checked to be constant expressions (thanks to @hankhsu1996)
* Fixed struct member default values not being used in the struct's default value (thanks to @hankhsu1996)
* Fixed incorrect sign extension of division and remainder results on some constant integers wider than 64 bits
* Fixed equality comparison of single-word integers with mixed signedness incorrectly sign extending, which also caused missed sign conversion warnings
* Fixed slices of signed integers incorrectly producing a signed result
* Fixed division and remainder of the most negative value of wide signed integers
* Fixed multiplication of very large integers where one operand is less than half the size of the other
* Fixed incorrect rounding when converting some wide integers to floating point
* Fixed decimal literals that overflow a multi-word integer not being correctly truncated
* Fixed several cases where an inline enum declaration would attach its values to the wrong scope (e.g. in ANSI port lists, class extends clauses, generate conditions, and randsequence productions)
* Fixed handling of `defparam`s inside of instance arrays
* Fixed spurious errors on integral uses of replications in uninstantiated module bodies (thanks to @vbtcl)
* Fixed `$rtoi` on negative values
* Fixed the sign of the result of the string `getc` method
* Fixed incorrect precision loss warnings when converting integers wider than 64 bits to `real`
* Fixed invalid constant folding of a conditional expression with a non-constant `matches` clause
* Fixed a crash in `SyntaxTree.fromText` when the text is a lone member keyword like `default` (thanks to @eanorige)
* Fixed the expansion of nested macros defined and referenced within the same outer macro invocation
* Fixed a parse error when the first formal argument of a sequence, property, `let`, or checker is declared `untyped`
* We now gracefully continue AST construction after encountering the suppressible bad-procedural-force error, instead of erroring out the whole statement (thanks to @hankhsu1996)
* Fixed multiple driver detection for range selects of unpacked arrays, which were previously treated as driving only their first element (thanks to @spomata)
* Fixed `$inferred_clock` in non-procedural checker instances to resolve using the default clocking in effect where the checker is instantiated, rather than where it was declared
* Fixed sequence, property, and `let` instances passed as arguments to another instance of the same declaration (e.g. `s(a, s(b, c).triggered)`) being incorrectly reported as recursive
* Fixed a crash when selecting an inactive member of an unpacked union that declares an inline enum type
* Fixed `default_nettype` information being lost when transforming a syntax tree with a `SyntaxRewriter`, which caused implicit nets to be incorrectly reported as errors
* Fixed the check that type parameter overrides in `bind` directives resolve to the same types in both the target and directive scopes; it previously missed scoped names (e.g. `pkg::T`) and type names nested within more complex type expressions
* Fixed the wildcard equality operators (`==?` and `!=?`) returning `x` when the left operand has an unknown bit, even though a known bit in another non-wildcard position differs (thanks to @marcobrambilla99)
* Fixed packed arrays whose element type is a signed typedef, struct, or enum incorrectly being treated as signed; only packed arrays explicitly declared `signed` are signed (thanks to @sifferman)

### Tools & Bindings
#### pyslang
* Fixed incorrect binding of properties that return spans, which could lead to crashes
* Added implicit conversions to allow passing symbols to methods that expect Scopes (which was broken in the nanobind conversion)
* Fixed binding of flags enums to allow using expected operators on them (like `|`) (thanks to @XNinety9)
* Fixed `Driver.runAnalysis` binding, which previously failed to return the resulting `AnalysisManager`

#### slang-tidy
* Fixed the "UndrivenRange" check incorrectly reporting bits driven by range selects of unpacked arrays as undriven, and missing undriven elements past the last driver in unpacked and multidimensional arrays (thanks to @spomata)

#### slang-reflect
* Fields of generated structs, unions, and enums are now value-initialized, so default-constructed objects start out zeroed (thanks to @spomata)
* Fixed a crash when reflecting structs or unions that declare inline enum members
* Fixed incorrect namespace qualification of union member conversion operators for non-user-defined types


## [v12.0] - 2026-09-29
### Language Compatibility
* Added `--allow-cross-auto-bin-max` (included in 'vcs' compat mode) which enables the `cross_auto_bin_max` legacy coverage option, for compatibility with (pre-IEEE) SystemVerilog 3.1a (thanks to @hankhsu1996)
* ANSI input ports without an explicit port kind (net or var) are specified by the LRM to be nets. slang instead used to default them to variables, so that cases like `input int p` wouldn't error (since 2-state types are not valid for nets). Now they are defaulted to nets to match the LRM, with a carve out for the 2-state net type check to suppress the error for these implicit cases only. This behavior better matches the LRM and several commercial tools. `--infer-input-ports-as-vars` (included by default in 'vcs' compat mode) can be used to get the old behavior. (thanks to @likeamahoney)
* Embedded class covergroups are now allowed to reference class members declared later in textual order. The LRM is not clear about this but all commercial tools agree.
* All integral types (not just packed arrays) are now allowed to be sliced across instance array port connections. The LRM is not clear about this but all commercial tools agree.

### Notable Breaking Changes
* The minimum required CMake version to build slang is now 3.28
* fmtlib is now a fully private dependency of slang, to avoid introducing transitive dependencies to downstream users that otherwise have no need for it. In general it should be possible to build slang fully self-contained, so that relying on it does not balloon your dependency tree. See [the docs](https://sv-lang.com/building.html#dependencies) for more details.
* 3rd party dependencies now require an explicit CMake option to use a local system-installed version (e.g. SLANG_USE_SYSTEM_BOOST). Previously this tried to auto-detect system installations but it caused too many issues where there happened to be a local copy that was undesirable for whatever reason.
* The pyslang bindings have been ported to nanobind. For the most part downstream user scripts should continue to work the same, but there may be subtle edge cases (that are hard to enumerate or completely unknown to us).

### New Features
* Added support for external [diagnostic waivers](https://sv-lang.com/waivers.html) files for suppressing unwanted warnings (thanks to @sjalloq)
* Added [-Wmissing-else-clause](https://sv-lang.com/warning-ref.html#missing-else-clause) which warns about `if` statements that look like they were meant to be `else if` based on being on the same line as a previous `end` keyword
* Added [-Wimplicit-net](https://sv-lang.com/warning-ref.html#implicit-net) which warns for each implicit net that is created (thanks to @hankhsu1996)
* Added [-Wreal-case-eq](https://sv-lang.com/warning-ref.html#real-case-eq) which warns about using case equality operators ('===' and '!==') on `real` operands (thanks to @hankhsu1996)

### Improvements
* Depfiles created by `--Mall` and `--Minclude` now include system-style included files (via angle brackets) in addition to user-style (via double quotes) (thanks to @AndrewNolte)
* When using `--allow-toplevel-iface-ports`, `$static_assert` constraints in a top-level module body can now pin interface port parameters to specific values or types, which is applied to the synthesized default interface instances (thanks to @AndrewNolte)
* `$static_assert` with type reference comparisons now shows a detailed resolution chain for type aliases when the assert fails (thanks to @AndrewNolte)
* Library search (with `--libdir`) can now parse files in parallel when threading is enabled (thanks to @ebrevdo)
* Help text for the slang tool has been reformatted and improved in minor ways
* Improved diagnostics for missing assignment pattern elements (thanks to @AndrewNolte)

### Fixes
* Fixed a potential crash when a single symbol has many (greater than 16) attributes declared (thanks to @AndrewNolte)
* Fixed a bug where library search (with `--libdir`) could sometimes try to load and parse the same file more than once (thanks to @AndrewNolte)
* Fixed spurious "unused" warnings on symbols that already have a previous error with their type resolution (thanks to @AndrewNolte)
* Fixed `` `include `` files incorrectly being included in depfiles created by `--Mmodule` (thanks to @AndrewNolte)
* Fixed a crash when using `$static_assert` to compare type references (thanks to @AndrewNolte)
* Fixed false positives for `-Wunused-but-set-property` when accessing members via arrays of class handles
* Fixed a crash when using `super` inside `randomize` calls on arrays of class handles
* Fixed the ordering of element expressions in assignment patterns with explicit indices targeting arrays with descending indices
* Fixed a parsing error where a labeled `restrict property` concurrent assertion was rejected
* Fixed a bug that prevented `interconnect` nets from being used in alias directives
* Fixed loop unrolling in data flow analysis to more conservatively handle loops that modify the iteration variable within their body
* Fixed names explicitly imported into a package incorrectly being made visible to other units that import that package even when not re-exported
* Fixed several internal assertions that could occur when recovering from invalid syntax
* Fixed a malformed diagnostic for missing identifier tokens that go through the implicit net search logic
* Fixed a crash when trying to analyze checkers with invalid port connections
* Fixed ICE that could occur when a `randsequence` inside an unrolled `for` loop used a side-effecting index to drive an array element
* Fixed ICE that could occur when analyzing a case statement over an enum that has a value with an erroneous initializer
* Fixed output port initializers to count as drivers for multi-driver checking (thanks to @x-Aksara-x)
* Fixed a bug where package exports that go through multiple layers of re-export from other packages would not work correctly (thanks to @AndrewNolte)
* Fixed ICE during constant evaluation of tagged packed union member access with unknown tag (thanks to @EylonKrause)
* Fixed ICE during constant evaluation of a queue read at one past the end (thanks to @EylonKrause)
* Fixed ICE during constant evaluation of a streaming concat reorder on an irregular slice boundary (thanks to @EylonKrause)
* Fixed ICE during constant evaluation of a streaming 'with' range past the array extent (thanks to @EylonKrause)
* Fixed ICE during constant evaluation of string formatting using '%u/%z' with unpacked unions (thanks to @EylonKrause)
* Fixed ICE during constant evaluation of string formatting using integer/char specifiers with a null handle (thanks to @EylonKrause)
* Fixed ICE due to unbounded recursion of generic class specializations with changing param values (thanks to @EylonKrause)
* Fixed a bug where SVInt::set() would drop high words when promoting from 2-state to 4-state, corrupting the value (thanks to @EylonKrause)
* Fixed potentially incorrect instance caching when a module has an interface array port that is connected to different interface types (thanks to @hankhsu1996)
* Fixed constant evaluation of string ato* methods to work correctly for inputs larger than 2^31 (thanks to @hankhsu1996)
* Fixed a potential crash when using the `--libext` flag (thanks to @x-Aksara-x)
* Fixed JSON AST serialization of `randsequence` productions to include the statement bodies of code blocks
* Fixed `-Wunused-subroutine` firing on subroutines named in an `export "DPI-C"` directive, since the export makes them reachable from C

### Tools & Bindings
#### pyslang
* As mentioned above, the bindings have been ported to nanobind (previously using pybind11) (thanks to @jpienaar)
* Fixed binding of symbols that match Python keyword names (thanks to @slide and @allRisc)
* Improved performance of visiting nodes when using the `lookup_table` dict of callbacks (thanks to @hankhsu1996)

#### slang-tidy
* Added a "NoCaseX" rule that warns about uses of `casex` (thanks to @Ozzy1423)
* Added a "NoDefParam" rule that warns about uses of `defparam` (thanks to @Ozzy1423)
* Added a "TypedefEnums" rule that warns about enums not declared via a typedef (thanks to @Ozzy1423)
* Added a "TypedefStructUnion" rule that warns about structs and unions not declared via a typedef (thanks to @Ozzy1423)
* Added new checks for naming of various constructs, configured via regex: cover groups, crosses, cover points, enums, structs, unions, typedefs (thanks to @Ozzy1423)
* Added a "StructFieldsInSameProcess" rule that warns about struct fields being assigned from multiple processes (thanks to @spomata)
* Fixed the `resetIsActiveHigh` config having inverted polarity, and changed default to `false` so that it stays consistent with the default `resetName` of `rst_ni` (thanks to @spomata)
* Fixed the "OnlyAssignedOnReset" check to issue the right diagnostics (previously was erroneously using "RegisterNotAssignedOnReset") (thanks to @spomata)
* Fixed the "EnforceModuleInstantiationPrefix" check to actually apply to non-top level modules (thanks to @nwistoffTT)

#### slang-unifdef
* Added a new tool that can be used to rewrite code as if certain macros were either defined or not defined, while leaving other idefs alone (thanks to @AndrewNolte)


## [v11.0] - 2026-05-14
### Language Compatibility
* Added a `--allow-virtual-iface-with-override` flag to allow interface instances that are bind/defparam targets to be assigned to virtual interfaces (thanks to @thomasnormal)
* The error for invalid arguments to std::randomize has been made downgradeable via `-Wnonstandard-randomize` (thanks to @AndrewNolte)
* Added support for conatenating strings with operator '+' (which will now issue `-Wnonstandard-string-concat`) (thanks to @AndrewNolte)
* The error for nested block comments is now a warning by default (`-Wnested-comment`), and turned off by default in VCS compat mode
* `extern` and `pure` method prototypes are now allowed to have an implicit return type (thanks to @mampcs)
* The error for qualifiers on out-of-block method definitions is now downgradeable via `-Wqualifiers-on-out-of-block` (thanks to @mampcs)
* The error for missing implementations of `extern` methods is now downgradeable via `-Wmember-impl-not-found` (thanks to @mampcs)
* Unqualified task and function calls will now perform upward name resolution up the hierarchy if there is no declaration visible locally. The LRM is not entirely clear here but all major tools allow this and now slang does as well. (thanks to @mampcs)
* The error for missing `for` loop variable initializers is now downgradeable via `-Winitializer-required` (thanks to @mampcs)
* The error for use of package imports within class scopes is now downgradeable via `-Wpackage-import-in-class` (thanks to @mampcs)
* Made the diagnostics for multiple overlapping assignments downgradeable to warnings (via the new warnings [-Wmixed-var-assigns](https://sv-lang.com/warning-ref.html#mixed-var-assigns), [-Wmultiple-cont-assigns](https://sv-lang.com/warning-ref.html#multiple-cont-assigns), and [-Wmultiple-always-assigns](https://sv-lang.com/warning-ref.html#multiple-always-assigns))
* The string formatting functions now allow passing class handles, chandles, and null literals as arguments to integer format specifiers (thanks to @thomasnormal)
* Misplaced trailing separator errors are now downgradeable to a warning (via the new warning [-Wmisplaced-trailing-separator](https://sv-lang.com/warning-ref.html#misplaced-trailing-separator)) (thanks to @thomasnormal)
* Coverage cross items can now specify another cross as a target (thanks to @mampcs)
* Coverage cross items can now contain dotted / hierarchical names, flagged via `-Wnonstandard-hierarchical-cross` (thanks to @AndrewNolte)
* `inside` expressions can now specify a single element without the usually required braces, flagged via `-Wnonstandard-inside` (thanks to @AndrewNolte)
* `foreach` array references can now contain function call expressions, flagged via `-Wforeach-call-expr` (thanks to @mampcs)
* Added support for the `$deposit` system task, which is non-standard but very common in older codebases (thanks to @mampcs)
* `--relax-string-conversions` now also allows implicit conversions from integers to strings (thanks to @mampcs)
* Structured assignment patterns can now be written without the leading apostrophe, flagged by `-Wnonstandard-bare-assoc-pattern` (an error by default) (thanks to @mampcs)
* Added `--allow-array-concat-assign-pattern` which allows assignment patterns (which usually require an assignment-like context) to be used in an unpacked array concatenation (thanks to @mampcs)
* The error for leading underscores in vector literals is now downgradeable via `-Wliteral-leading-underscore`
* The error for use of ref args in static functions is now downgradeable via `-Wref-arg-automatic`
* The error for concats between strings and ints is now downgradeable via `-Wstring-int-concat`
* The error for reversed range select ordering is now downgradeable via `-Wrange-select-reversed`
* Default expressions in structured assignment patterns can now themselves be nested assignment patterns
* Dynamic array `new` expressions can now have a structured assignment pattern initializer expression
* Immediate assertions are now correctly disallowed in non-procedural contexts
* Streaming operators are now allowed as branches of conditional (ternary) expressions (thanks to @likeamahoney)
* In single-unit mode, named library files still result in their own compilation units (each one a single unit), to better match how other tools partition compilation units when libraries are involved
* Assertion local variables can now be declared with any bitstream type, not just the types allowed in sequences
* Invalid nested constraint blocks can now be allowed via `-Wnonstandard-constraint-block`
* String format functions can now allow empty arguments and unused trailing arguments via `-Wformat-empty-arg` and `-Wformat-too-many-args`
* The error for trying to override a parameter that doesn't exist is now downgradeable via `-Wundefined-param-override`
* The error for mismatching virtual method argument names is now downgradeable via `-Wvirtual-arg-name-mismatch`
* The error for indexing a single bit type is now downgradeable via `-Wcannot-index-scalar`
* The error for using a ref arg in a fork-join block is now downgradeable via `-Wref-arg-in-fork-join`
* The error for referencing a cover cross in a `binsof` expression is now downgradeable via `-Wcross-ident-in-binsof`
* The error for using a `string` type in constraint expressions is now downgradeable via `-Wstring-in-constraint`
* The error for redefining a symbol with the same name in the same scope is now downgradeable via `-Wredefinition` and `-Wredefinition-different-type`
* The error for assigning to the target of a clocking variable is now downgradeable via `-Wclockvar-target-assign`

### Notable Breaking Changes
* pyslang bindings are now separated into submodules matching the C++ API namespaces, which will require adding imports to your existing scripts to make them continue to run
* The ASTVisitor template now takes a [VisitFlags](https://sv-lang.com/namespaceslang_1_1ast.html#a05ed6af040f87ae0471344a55009ca99) enum instead of a bunch of bool parameters
* `-Wimplicit-conv` has been moved from the default warning set to the `-Wextra` group due to being a little too noisy for a default. If you want it on and aren't using -Wextra you'll need to readd it to your command line.
* The LSPUtilities class has been replaced by the more capable [ValuePath](https://sv-lang.com/classslang_1_1ast_1_1_value_path.html) class. Users of the old API will need to migrate to the new one.

### New Features
* Instantiations of unknown modules can now be ignored by putting a `(* maybe_unknown *)` attribute on the instantiation itself (thanks to @AndrewNolte)
* Added [-Wread-write](https://sv-lang.com/warning-ref.html#read-write) and [-Wmulti-write](https://sv-lang.com/warning-ref.html#multi-write) for detecting undefined sequencing of operations involving a single variable (both on by default)
* Added `-Wunused-subroutine`, `-Wunused-dpi-import`, `-Wunused-class-method`, `-Wunused-local-class-method`, and `-Wunused-constructor` for detecting various kinds of unused tasks and functions
* Added `-Wunused-class-property`, `-Wunused-but-set-property`, `-Wunassigned-property`, `-Wunused-local-class-property`, `-Wunused-but-set-local-property`, and `-Wunassigned-local-property` for detecting various forms of unused class properties
* Added `-Wunused-package-var`, `-Wunused-package-typedef`, `-Wunused-package-parameter`, `-Wunused-package-type-parameter`, `-Wunused-package-assertion-decl`, and `-Wunused-package-subroutine` for detecting unused items declared inside packages
* `-Wunconnected-port` has been split into three separate warnings: `-Wunconnected-input-port`, `-Wunconnected-output-port`, and `-Wunconnected-inout-port`, for more precise control over which warnings you want to see. The original `-Wunconnected-port` is now a group that controls all three at once, so existing command lines should continue to function the same way.
* Added `-Wempty-input-connection`, `-Wempty-output-connection`, and `-Wempty-inout-connection` (grouped under `-Wempty-connection`) which warn about port connections that are explicitly connected to nothing
* Added [-Wrandomize-var-shadow](https://sv-lang.com/warning-ref.html#randomize-var-shadow) which detects inline randomize constraint blocks that use class members which shadow local variable declarations
* Added [-Wshadow-value](https://sv-lang.com/warning-ref.html#shadow-value) and [-Wshadow-hierarchy](https://sv-lang.com/warning-ref.html#shadow-hierarchy) which detect declarations that shadow others with the same name from outer scopes
* Added [-Wshadow-property](https://sv-lang.com/warning-ref.html#shadow-property) which warns about class properties that shadow members of a base class
* Added [-Winc-dec-bit](https://sv-lang.com/warning-ref.html#inc-dec-bit) which detects increment and decrement of single-bit operands
* Added [-Wdangling-else](https://sv-lang.com/warning-ref.html#dangling-else) which detects confusingly nested if/else blocks that are missing begin/end delimiters
* Added [-Wshift-count-overflow](https://sv-lang.com/warning-ref.html#shift-count-overflow) and [-Wshift-count-negative](https://sv-lang.com/warning-ref.html#shift-count-negative) which warn about potentially invalid constant shift values
* Added [-Wconstraint-func-cycle](https://sv-lang.com/warning-ref.html#constraint-func-cycle) and [-Wonstraint-solve-cycle](https://sv-lang.com/warning-ref.html#constraint-solve-cycle) which warn about potential cycles in constraint function calls and solve-before directives
* Added [-misleading-indentation](https://sv-lang.com/warning-ref.html#misleading-indentation) which warns about statements that are indented in a way that makes them look like they belong to a preceding loop or condition when they actually don't
* Added [-Wnewline-eof](https://sv-lang.com/warning-ref.html#newline-eof) which warns for files that do not end in a newline character
* Added [-Wdynamic-cast-const](https://sv-lang.com/warning-ref.html#dynamic-cast-const) which warns for uses of `$cast` that are statically known to always succeed or always fail
* Added [-Wupward-name](https://sv-lang.com/warning-ref.html#upward-name) which warns for uses of upward hierarchical names
* Added [-Wfork-loop-var](https://sv-lang.com/warning-ref.html#fork-loop-var) which warns for suspicious uses of `for` or `foreach` loop variables inside nested fork-join blocks
* Added [-Wloop-var-modify](https://sv-lang.com/warning-ref.html#loop-var-modify) which warns for suspicious modifications of `for` loop variables inside the loop body
* Added [-Wloop-cond-not-modified](https://sv-lang.com/warning-ref.html#loop-cond-not-modified) which warns when none of the variables in a `for` loop condition are modified by the loop itself
* Added [-Wnull-port](https://sv-lang.com/warning-ref.html#null-port) which warns for declarations of non-ANSI "null" ports
* Added [-Wdivide-by-zero](https://sv-lang.com/warning-ref.html#divide-by-zero) which warns when the right hand side of a division or modulo operator is a constant zero
* Added [-Wcolon-plus](https://sv-lang.com/warning-ref.html#colon-plus) which warns about the sequence `:+` inside a range select expression, where probably the intent was to use `+:` for ascending selection
* Added [-Winit-self](https://sv-lang.com/warning-ref.html#init-self) when a variable's initializer refers to itself
* Added [-Wbits-of-integer-constant](https://sv-lang.com/warning-ref.html#bits-of-integer-constant) which warns about bugprone use of $bits on integer constants (thanks to @AndrewNolte)
* Added a `--dir-prefix` option to specify directory prefixes to try when resolving relative source file paths
* Added a `--max-enum-values` option that limits the maximum number of enum elements in a single declaration, to prevent typos in enum range members from causing the compiler to run out of memory
* Added `--max-constant-size` which allows controlling the maximum size of constant values allocated during elaboration, to avoid runaway compiler memory usage
* The `--cst-json-mode` flag takes a new option `no-whitespace` which includes trivia but filters out whitespace and newlines (thanks to @AndrewNolte)
* The preprocessor now detects the common `` `ifndef / `define `` header guard pattern and avoids opening the include file entirely if it sees an include directive for it again. Also added [-Wheader-guard](https://sv-lang.com/warning-ref.html#header-guard) which detects potential mistakes in the header guard names.
* Added a new flag `--allow-macro-trailing-space` which allows trailing whitespace after line continuations in macro definitions (thanks to @mampcs)
* [Compilation unit listings](https://sv-lang.com/user-manual.html#unit-listing) now accept local `-W` settings to control warnings issued for just that compilation unit
* Added `--preprocess-source` which includes source file and line info in the output when running the preprocessor standalone, with e.g. `--preprocess` (thanks to @mampcs)
* Added `--group-macros-by-file` which groups macros by file when outputting them via `--macros-only` (thanks to @mampcs)
* Added `--show-parsed-files` which prints debug information about which files are parsed and what kind of file they are (thanks to @mampcs)
* Added `--incdir-first` which reverses the include file search order so user-specified directories (+incdir/-I) are checked before the local directory of the including file (thanks to @mampcs)
* Added `--allow-missing-protected-scope-end` which allows slang to work around encrypted code blocks in third party headers that mistakenly hide the scope end keyword of their containing module/interface/program (thanks to @mampcs)
* Added `--allow-lib-module-redef` which allows redefining a module, interface, program, or primitive with the same name in the same library (thanks to @mampcs)
* Added `--time-stats` which prints high-level time profiling stats and peak memory usage when running the slang frontend
* Added `--memory-stats` which prints a detailed report of compiler memory usage
* Added `--define-system-task` which allows defining custom system tasks and functions via the command line

### Improvements
* Made several improvements to data flow modeling in the analysis pass to better represent SystemVerilog control flow
  * Loop unrolling works in more cases; `for` loops that did not declare their loop variable but refer to an automatic local variable now work as expected
  * Improved determination of whether a `for` loop is guaranteed to execute at least once, in cases where step or stop condition expressions are omitted
  * Conditional expressions that have a known ambiguous `x` condition are now modeled correctly
* Added AST serialization for default disable directives and default / global clocking block modifiers
* The error issued for incorrect range select ordering is now suppressed inside conditional blocks that are statically known to be untaken
* Tweaked the behavior of how `--allow-use-before-declare` works when there are matching declarations in outer scopes, to better match other tools (thanks to @mampcs)
* The parser will now perform typo correction when looking for a keyword and finding a closely named identifier instead
* Dotted lookups will now perform typo correction and provide a note when a closely named member is found
* The SyntaxRewriter API has gained support for rewriting individual tokens (thanks to @ilthraim)
* Source location and context are now included when reporting errors in command files and compilation unit listings
* Made many changes to optimize memory usage -- syntax trees are now significantly more compact, leading to a 20-30% decrease in memory usage for large designs
* Renamed ConstantRange::isLittleEndian -> isDescending, cleaned up a few other uses of the term 'endian' when refering to bit range ordering
* slang now properly reports an error if a source file maps to more than one source library with equal priority
* Made several improvements to how type names are rendered in diagnostic output
* Improved how large bit vectors that are all Xs or Zs are rendered in diagnostic output
* defparam and bind resolution now has a prepass that helps filter out irrelevant portions of the design, to optimize performance and memory usage
* Ports on interfaces that were only referenced by unused modports will now trigger `-Wunused-port` warnings (thanks to @hankhsu1996)

### Fixes
* Fixed an issue where comments immediately preceeding a disabled `` `endif `` directive could erroneously show up in preprocessed output
* Fixed a preprocessor crash with invalid macro usage syntax when the macro contains a stringify operator
* Fixed a preprocessor bug where nested macros containing ifdef directives could be expanded improperly
* Fixed a preprocessor bug during macro expansion when a macro argument immediately follows a line continuation character on a separate line
* Fixed a bug in macro token concatenation where the second token needs to be split and re-lexed to function properly
* Fixed a bug where multiple layers of include files originating from within a macro expansion would not expand in the correct order (thanks to @mampcs)
* Fixed parsing of 1800-2023 preprocessor conditional expressions; precedence and associativity of operators was not handled correctly
* Fixed macro argument expansion to apply macro ops (such as concatenation) before expanding nested macros
* Unary increment and decrement operators now properly count as a driver for their operand, for purposes of multi-driver checking
* Fixed miscompilation when a generic class with a virtual interface type parameter declared within a package triggers an import lookup within that package
* Fixed a crash when a class declares an `extern` pre/post_randomize method but doesn't provide a body
* Fixed a bug where instances of the same generic class were always considered matching even if they had different parameter values
* Fixed a bug where type parameters of generic base classes could fail to resolve in certain rare cases
* Fixed a bug where various operations on class types (such as computing their bitstream width) would not take into account base class properties
* Fixed a bug with looking up the return type of implicit function return value variables when `--allow-use-before-declare` is used
* Fixed `-Wcomparison-mismatch` to not warn when comparing unpacked array types with the same width but differing range indices
* Fixed data flow analysis to work correctly with locally declared static variables in procedural blocks
* Fixed string format diagnostic locations when the format string contains escape characters
* Fixed constant evaluated string formatting when the format string is triple quoted or contains escape characters
* Fixed the handling of command line provided parameter overrides involving assignment patterns and unpacked array concatenations
* Fixed constant evaluation of unpacked array parameters set via defparam
* Fixed a bug in how packed arrays are split across instance array port connections (thanks to @CheeksTheGeek)
* Fixed ICE from formal argument declarations that have a missing direction due to invalid syntax
* Fixed a malformed diagnostic when parsing duplicate empty function specifiers
* Fixed ASTVisitor to visit out-of-block method definitions
* Fixed a bug where HierarchicalValueExpressions representing virtual interface accesses did not have a valid source range (thanks to @Lauriethefish)
* Fixed a bug that disallowed non-blocking assignments to `ref static` variables (thanks to @x-Aksara-x)
* Fixed a spurious error issued when waiting on a clocking block event and using the `iff` operator
* Fixed a bug where calling void-returning system functions during constant evaluation would skip further constant evaluation in that function
* Fixed a spurious error when ignoring duplicate definitions (with -Wno-duplicate-definition) that are detected and instantiated as valid top modules
* Fixed a bug where `super.new()` calls were not allowed as the first item in a sequential block within a class constructor (thanks to @mampcs)
* Fixed a bug where lvalue concatenation assignments would lose their signedness flag in constant evaluation
* Correctly disallow the `integer` and `time` types as DPI return types
* Function AST nodes no longer create a return value variable when the function returns void
* Fixed a bug that disallowed use of the class `this` handle in extern method default value expressions
* Fixed a spurious error with assignment pattern port connections in uninstantiated contexts
* Fixed a spurious error when assigning interface instances to virtual interface variables in uninstantiated contexts
* The AST representation of virtual interface accesses has been reworked to correctly indicate their runtime semantics
* Fixed `/*` in libmap file paths being treated as block comments (thanks to @mampcs)
* Fixed a crash when ClassType::getBaseConstructorCall was called on a built-in std class type
* Fixed a spurious error issued for range selects of single-bit packed arrays
* Fixed AST JSON serialization with `--ast-json-detailed-types` to not recursively serialize the same class definition (thanks to @usfkotb)
* Fixed a bug in type compatibility checking for classes that implement interfaces indirectly via a base class
* Fixed a bug in type compatibility checking for unbound / uninstantiated instances of generic classes
* Fixed a bug in enum member overflow checking when the enum base type is signed

### Tools & Bindings
#### pyslang
* Added FlowAnalysis and LSPUtilities bindings (thanks to @CheeksTheGeek)
* Added SyntaxFactory bindings (thanks to @CheeksTheGeek)
* Organized pyslang bindings into submodules (thanks to @CheeksTheGeek)
* Fixed stub generation for the pyslang bindings (thanks to @ilthraim)
* Added a new `lookup_table` parameter to AST and syntax node visitors that allow providing a dict of handlers for much faster visitation callbacks (thanks to @jacbro2021)
* Fixed a lifetime annotation issue with Driver::createCompilation (thanks to @hankhsu1996)
* Added bindings for DriverSource and DriverFlags (thanks to @sai-cogni)
* Exposed the `thisVar` property in SubroutineSymbol and ClassType bindings (thanks to @CheeksTheGeek)

#### slang-tidy
* Added a new LoopBeforeReset check (thanks to @spomata)
* Fixed the diagnostic issued for the AlwaysFFAssignmentOutsideConditional check (thanks to @spomata)


## [v10.0] - 2026-01-15
### Language Support
* Implemented all of the rules related to assertion local variable definite assignment flow. slang will now diagnose use of assertion locals before they have been assigned, according to the rules in the LRM.
* Explicit package export directives now correctly require a corresponding import (wildcard or explicit)
* Non-variable and non-output ANSI port declarations are now correctly prevented from specifying an initializer expression
* Parameter port declarations now correctly require an explicit keyword when an implicit type syntax with dimensions or signing keyword is used
* Covergroup formal arguments are now correctly always considered `const`
* Checker arguments that reference automatic variables or have const casts are now correctly disallowed from being used in procedural code
* Checker procedures are now correctly disallowed from referencing covergroup types
* Removed the restriction that covergroup expressions must be constant expressions -- the implementation was buggy, other tools don't implement it, and the details in the LRM are not well defined
* Modport ports now correctly require that their target references are members of their parent interface
* Explicit port expressions now correctly require that their target references are members of their parent module
* Tasks that contain blocking timing controls are now correctly disallowed from being called from always_comb/latch/ff blocks

### Notable Breaking Changes
* AST serialization: typedefs and enum type references are now printed as links to the original definition instead of repeating the type for each usage

### New Features
* Added [-Wcase-none](https://sv-lang.com/warning-ref.html#case-none) which warns about constant case statements that don't match on any items
* Added [-Wunnamed-generate](https://sv-lang.com/warning-ref.html#unnamed-generate) which warns for generate blocks that don't have a user-provided name
* Added [-Wvacuous-cover](https://sv-lang.com/warning-ref.html#vacuous-cover) which warns about cover statements for properties that allow vacuous success (which can result in misleading cover results)
* Added [-Wnested-solve-before](https://sv-lang.com/warning-ref.html#nested-solve-before) which allows downgrading the error issued for nested `solve before` constraints, for compatibility with other tools (on by default for 'vcs' compat mode)
* Added a `--cst-json` option to serialize the concrete syntax tree to JSON (thanks to @AndrewNolte)
* Added `--allow-genblk-reference` as a compatibility option to allow referencing unnamed generate blocks via their external names (thanks to @toddstrader)
* Added a `--diag-column-unit` option to control whether column numbers in diagnostics respect UTF-8 encoding and tab stop widths, which is now the new default. The old behavior can be selected with `--diag-column-unit=byte`.
* Added a `--depfile-sort` option to sort dependencies written to depfiles in topological order according to their use in the design (thanks to @AndrewNolte)
* Added a `--depfile-trim` option to remove dependencies from the written depfile that aren't actually used in the design (thanks to @AndrewNolte)
* The `--compat` flag now accepts `all` to enable all compatibility flags at once, to maximize the chances that slang will accept your code that works with other tools but may not comply with the LRM
* Added a `--disable-local-includes` flag to mimic the behavior of VCS where `` `include `` directives don't search relative to the including file
* The `--std` argument now accepts `1364-2005` as a value, which disables all SystemVerilog keywords during parsing for Verilog compatibility (thanks to @povik)
* Added a `--map-keyword-version` option to allow overriding language keyword versions for specified groups of files (thanks to @likeamahoney)

### Improvements
* -Wcase-dup no longer warns if the duplicate items are all constant case items that don't match a known constant case expression
* Performing concatenation of two slashes in a macro expansion now expands to a line comment, matching the behavior of other tools
* The preprocessor will now implicitly concatenate tokens that result from back-to-back macro expansions even if there is no explicit macro concatenation operator used, to increase compatibility with other tools
* Instances that have type parameters set to identical but not technically "matching" struct types are now eligible for instance caching, which can speed up elaboration of certain designs
* -Wpacked-array-conv now also applies to cases where one side of the assignment has a multi-dimensional array type and the other does not (previously both sides had to be multi-dimensional arrays)
* The AnalysisManager API has been reworked to allow providing listener callbacks for various analysis events, to retrieve the results of assertion analysis, and to allow substituting custom data flow analysis passes in place of the default
* Duplicate packages are now diagnosed with -Wduplicate-definition, allowing them to be downgraded to a warning just like duplicate modules (thanks to @sjalloq)
* Improved the diagnostic message and source ranges reported for duplicate drivers involving modport ports to be more clear about where the connections are going
* The preprocessor now supports processing `` `include `` directives inside of macro expansions
* Drivers through ref ports are now correctly applied to their connections hierarchically
* Warnings related to wildcard port connections now contain additional context showing which port triggered the warning
* Made several tweaks to slightly improve defparam and bind evaluation performance
* The AST for multi-ports has been reworked to represent each sub port connection expression separately
* Selection of elements of dynamic types is now a downgradeable warning (`-Wdynamic-non-procedural`) for compatibility with other tools
* AST JSON serialization for scalar types now contains an isSigned field (thanks to @dinoruic)

### Fixes
* Unnamed covergroup types now print with a placeholder name in diagnostics and AST dumping instead of just an empty string
* Fixed a bug where sequences and properties with local variable formal arguments would rewrite their formal args when expanding, potentially resulting in spurious errors
* Fixed source ranges written by AST serialization for AST nodes that don't have syntax pointers
* Fixed lint-only mode to not run the analysis pass
* Fixed a crash in analysis that could occur after exiting elaboration early due to hitting the configured error limit
* Fixed the source ranges of chained select expression AST nodes
* Fixed a preprocessor crash when encountering certain specially crafted malformed pragma directives
* Fixed expansion of `__FILE__` and `__LINE__` macros to use proper source locations (thanks to @g4rry1)
* Fixed a spurious error when referring to a generic class declared within a package using an explicit package scope qualifier
* Fixed a spurious error when an uninstantiated module's parameter values are set using an assignment pattern expression
* Fixed a spurious error when an uninstantiated module references an unknown instance hierarchically and `--disallow-refs-to-unknown-instances` is in use
* Fixed several issues where driver analysis did not correctly apply through non-trivial modport port expressions
* Fixed a parser bug that misparsed delay controls followed by an assignment pattern expression (thanks to @sjalloq)
* Fixed the AST representation of implicit named port connections for output (and inout) ports to always use an AssignmentExpression
* Fixed several bugs with direction checking of explicit ANSI port connections
* Fixed a bug where multi-driven diagnostics could print an expression path with "<unset>" as index values instead of the correct constant value
* Fixed ICE when sequence and property arguments refer to themselves in their default expressions
* Fixed ICE when pattern case items have a statement label
* Fixed ICE when recursive module instances contain certain kinds of variable name conflicts
* Fixed ICE involving unnamed recursive module instances
* Fixed a case where the max instance hierarchy depth wasn't being enforced, leading to infinite recursion
* Fixed ICE when a modport export's method name is empty
* Fixed ICE involving virtual interface types where the interface instance contains a self-referential virtual interface member
* Fixed ICE involving analysis of hierarchical calls to subroutines inside cached instance symbols
* Fixed handling of file patterns starting with recursive wildcards -- they were canonicalized incorrectly on some platforms
* Fixed infinite loop caused by recursive typedef references across packages
* Fixed --allow-use-before-declare to also apply for references to parameters
* Fixed a crash when querying bitstream width of classes containing properties with unpacked arrays of their containing class type

### Tools & Bindings
#### pyslang
* Upgraded to pybind11 3.0, which brings improved performance, smart_holder and native_enum features
* The `Lexer` class is now exposed to the Python bindings (thanks to @paulgrahek)
* Fixed binding of Diagnostic arguments, exposed DiagnosticEngine::formatArg

#### slang-tidy
* The `--skip-file` and `--skip-path` slang-tidy options now also imply `--suppress-warnings` for those same paths
* Fixed the undriven range checker to handle variables with non-zero lower bounds in their range (thanks to @jameshanlon)

#### rewriter
* Added a `--squash-blanklines` option to remove extra blank lines in the rewritten output (thanks to @AndrewNolte)


## [v9.1] - 2025-09-21
### Fixes
* Non-blocking assignments with intra-assignment delays are now correctly allowed in `always_comb` blocks
* Fixed enum base type check to properly error for multidimensional vector types
* An appropriate error is now issued for enums that specify themselves as their own base type
* Fixed a bug when parsing multiple comma separated type parameter declarations in a module port list
* Fixed a bug in the accounting of how many nested `for` loop steps have been taken during dataflow analysis
* Fixed AST serialization to respect the `--disable-instance-caching` flag
* Fixed the check for infinite recursion in hierarchy instantiations to actually work
* Fixed potentially infinite recursion when evaluating variable initializers in a recursive function
* Fixed potentially infinite recursion with bad `for` loops with a preceeding statement label
* Fixed various issues related to handling invalid patterns in conditional statements
* Fixed a crash when evaluating top-level constant expression with pattern variables
* We now properly report an error instead of crashing for subroutine formal arguments that call their parent function recursively from their default value expression
* Fixed a crash in the preprocessor when there are ignored back-to-back macro concatenation tokens inside a macro expansion
* Fixed check for use of `rand` variables in dist constraints to work with struct member access
* Fixed spurious error when using `$` in dist constraints
* Fixed a bug that could cause diagnostics to be issued for assertions used within uninstantiated generate blocks
* Fixed a bug that could cause "used before declared" errors to be issued for use of super class members in derived classes
* Fixed a crash that could occur when the lexer gives up due to too many errors while parsing a pragma preprocessor directive

### Tools & Bindings
#### slang-tidy
* Fixed a crash in OnlyANSIPortDecls checker when ports don't connect to an internal symbol (thanks to @likeamahoney)
* Fixed assertion in EnforcePortSuffix checker with ports that don't have a name (thanks to @likeamahoney)
* Fixed a crash when an invalid value is provided for the `--code` flag (thanks to @likeamahoney)
* Made the `--dump-config` option actually work correctly (thanks to @likeamahoney)


## [v9.0] - 2025-07-30
### Language Support
* Added support for clock flow, clock resolution, and clock inference rules in checkers and assertions
  * Various cases of invalid clock usage will now issue appropriate errors
  * Clock resolution is also performed for the sampled value system functions
* Implemented rules for which kinds of sequences and properties can be declared in clocking blocks
* Implemented rules for dynamic variable access from within checker procedures

### Notable Breaking Changes
* AST serialization no longer includes uninstantiated scopes in the output
* `Driver::reportCompilation` method had part of its functionality split out into `Driver::reportDiagnostics` to allow for calling the new `Driver::runAnalysis` method in between. There is a new `Driver::runFullCompilation` method that wraps all of this for convenience if you don't care about controlling when each pass is done.
* The `DEBUG` macro set for debug builds has been renamed to `SLANG_DEBUG`. `NDEBUG` is no longer used to conditionally control compilation, which should make it much less likely that using slang as a library will result in conflicting `NDEBUG` settings and causing ODR violations.
* Warning control command line options have been reworked to make them less confusing. Settings for warning groups no longer override more explicit settings for a specific warning, and a bunch of confusing ordering dependence between `-Werror` and the other settings have been removed. This may cause changes to which warnings are enabled if your command line has a particularly constructed set of options. See the [documentation](https://sv-lang.com/command-line-ref.html#clr-warnings) for more information.
* Tracking of net and variable drivers has moved to the new analysis layer. If you were using that portion of the AST API you'll need to change to get that information post-analysis.
* The `--strict-driver-checking` flag has been removed. Its behavior can be regained by setting the new `--max-loop-analysis-steps` to 0.

### New Features
* slang can now optionally use [cpptrace](https://github.com/jeremy-rifkin/cpptrace) (using the `SLANG_USE_CPPTRACE` CMake option) for better backtraces in the event of internal assertions or exceptions thrown
* There is a new post-elaboration analysis pass in slang that does additional checking for enforcing specific language rules and reporting extra warnings. This can be disabled with the `--disable-analysis` flag, though it should not be needed unless there is a bug in slang.
* Added a new option `--diag-abs-paths` to report diagnostics with absolute instead of relative file paths
* Added [-Wmissing-return](https://sv-lang.com/warning-ref.html#missing-return) and [-Wincomplete-return](https://sv-lang.com/warning-ref.html#incomplete-return) which warn about non-void functions that do not return a value on all control paths
* Added [-Wcase-unreachable](https://sv-lang.com/warning-ref.html#case-unreachable) for wildcard case items that are unreachable because they are completely subsumed by earlier items
* Added [-Wcase-too-complex](https://sv-lang.com/warning-ref.html#case-too-complex) for case statements that are too complex to analyze, and `--max-case-analysis-steps` to control that limit
* Added [-Wcase-incomplete](https://sv-lang.com/warning-ref.html#case-incomplete) for wildcard case statements that don't completely cover the input space and have no default case
* Added [-Wcase-redundant-default](https://sv-lang.com/warning-ref.html#case-redundant-default) for case statements marked `unique` or `priority` that provide a default case
* Added [-Wcase-wildcard-2state](https://sv-lang.com/warning-ref.html#case-wildcard-2state) for wildcard case statements that have 2-state conditions and items
* The `` `celldefine `` directive is now exposed in the API and in AST serialization (thanks to @whitequark)
* Added new flags `--all-deps`, `--include-deps`, `--module-deps`, and `--depfile-target` to allow outputting various dependency file lists from slang (thanks to @AndrewNolte)
* Added [-Winferred-latch](https://sv-lang.com/warning-ref.html#inferred-latch) which detects signals that are not assigned on all control paths through `always_comb` blocks
* Added [-Winferred-comb](https://sv-lang.com/warning-ref.html#inferred-comb) which detects combinational logic in `always_latch` blocks
* Added new flag `--disallow-refs-to-unknown-instances` which causes errors to be issued when there are hierarchical references to ignored unknown module instances that were allowed via the existing `--ignore-unknown-modules` flag

### Improvements
* slang now performs instance caching by default, which means duplicate instance bodies will not be visited during elaboration, which can greatly speed up elaboration times for large projects. This behavior can be disabled with the `--disable-instance-caching` flag, though it should not be needed unless there's a bug in slang -- please open an issue if you find that you need the flag.
* -Wint-bool-conv now applies to expressions used in assertions, properties, and sequences
* The -G option can now set parameter values hierarchically, and the value can be an expression that uses package members such as enum values
* Hierarchical path strings for members of generic class types now include the specialization parameter values
* Instance array port slicing of packed types has been reworked. Each instance's port connection now has an expression tree selecting the appropriate bits of the potentially multi-dimensional packed type.
* `+libext` has been added as an alias for `--libext`
* slang can now build for WASI targets (thanks to @whitequark)

### Fixes
* Fixed argument binding for sequence and property instances when using named arguments
* Concurrent assertion and procedural checker statements are now correctly disallowed from appearing in subroutines and final blocks
* Fixed a place where empty argument names were not correctly allowed in function prototype declarations
* Fixed serialized AST locations that come from macro expansions (thanks to @micron-ian)
* Fixed various issues with how instance array indices are mapped to underlying elements
* Assignments are now correctly disallowed in timing controls
* Cycle delays are now correctly disallowed in event trigger statements
* The global future sampled value system functions are now correctly disallowed in assertions with sequence match items
* Fixed some confusing behavior with glob file patterns involving '.../'
* Fixed a bug that could cause the ordering of packages provided to the compilation to affect whether names can be looked up correctly
* Fixed an erroneous assert / error involving order of elaboration issues with virtual interface types
* Fixed `--cmd-rename` when used with plus args

### Tools & Bindings
#### pyslang
* Added some initial documentation and an API reference for the Python bindings (thanks to @parker-research)
* Added a bunch more tests for the Python bindings (thanks to @parker-research)
* Added Python bindings for the SyntaxRewriter class (thanks to @parker-research)
* Fixed several keep-alive lifetime issues with the Python bindings

#### slang-tidy
* Added new flag `--dump-config` to dump possible configuration options to stdout and exit (thanks to @jameshanlon)
* Printing check descriptions now includes the config key name (thanks to @jameshanlon)
* Added a new port prefix rule, similar to the existing port suffix rule (thanks to @corco)
* Added a new undriven range rule (thanks to @jameshanlon)
* Fixed OnlyAssignedOnReset false positive with struct arrays and for loops
* Fixed RegisterHasNoReset false positive for loop iterator variables
* Added support for user specified severities on individual checks (thanks to @jameshanlon)

#### slang-netlist
* The netlist tool has been removed from the repo -- it will be moved to its own standalone repo for further development

#### rewriter
* The rewriter tool has gained a number of options that control how the file is rewritten, including whether macros and includes should be expanded or not (thanks to @AndrewNolte)


## [v8.1] - 2025-05-23
### Fixes
* The restriction on interface instances targeted by defparams not being allowed with virtual interfaces was also erroneously applied to interface port connections
* Fixed a null pointer crash in slang-tidy (thanks to @rhanqtl)
* Fixed a bug that could cause infinite recursion when instantiating bind targets that force elaboration due to wildcard package imports
* Fixed the handling of disable region directives declared in block comments (as opposed to single line comments which were working fine)
* Fixed a spurious error when cycle delays are used in an uninstantiated context that does not have default clocking specified
* Fixed an issue with how checker formal ports are looked up from within checker instances
* Fixed ICE with conditional statements that have pattern matching along with a named statement block
* Recursive typedef declarations now properly report an error instead of crashing
* Fixed several issues that led to invalid builds on Linux with LTO enabled
* Fixed a case where no diagnostic would be issued when incorrectly referring to an instance array element from within an expression
* Fixed SyntaxPrinter printing of directives that have skipped leading trivia
* Fixed rewiring of interface array port connections with opposite declared range directions
* Fixed a bug in the constant evaluation of division between two positive signed integers; the sign flag was lost and the result was always treated as unsigned
* Fixed JSON serialization of definition symbol attributes
* The `--obfuscate-ids` option has been fixed to not generate invalid SystemVerilog names that start with a digit (thanks to @Sustrak)
* Fixed slang-tidy's module instantiation prefix check to use the correct diagnostic (thanks to @corco)
* Fixed `$static_assert` triggering in uninstantiated contexts (thanks to @AndrewNolte)
* Fixed `--allow-use-before-declare` to apply to wildcard port connection expressions


## [v8.0] - 2025-02-05
### Language Support
* Disallow access to protected members from class scoped randomize constraint blocks -- the LRM is unclear about this but other tools seem to have decided this way made the most sense
* Added a check that net aliases aren't duplicated, and that nets don't alias to themselves, as mandated by the LRM (thanks to @likeamahoney)
* Implemented remaining rules for virtual interfaces:
  * Virtual interfaces can't have hierarchical references to objects outside the interface
  * Virtual interfaces can't have interface ports
  * Instances assigned to a virtual interface can't have an instance configuration rule applied to them

### Potentially Breaking Changes
* The minimum supported Xcode version is now 16 and the minimum supported Clang version is now 17 (to allow cleaning up workarounds for various bugs)

### New Features
* Added [-Wudp-coverage](https://sv-lang.com/warning-ref.html#udp-coverage) which warns about edge-sensitive user-defined primitives that don't specify an output state for all edges of all inputs (thanks to @likeamahoney)
* Added [-Wpacked-array-conv](https://sv-lang.com/warning-ref.html#packed-array-conv) which warns for conversions between different multidimensional packed array types even if their overall bit width is the same
* Added the [-Wparentheses](https://sv-lang.com/warning-ref.html#parentheses) warning group for diagnosing common precedence-related syntactical errors, which includes the following new warnings: [-Wbitwise-rel-precedence](https://sv-lang.com/warning-ref.html#bitwise-rel-precedence), [-Warith-in-shift](https://sv-lang.com/warning-ref.html#arith-in-shift), [-Wlogical-not-parentheses](https://sv-lang.com/warning-ref.html#logical-not-parentheses), [-Wbitwise-op-parentheses](https://sv-lang.com/warning-ref.html#bitwise-op-parentheses), [-Wlogical-op-parentheses](https://sv-lang.com/warning-ref.html#logical-op-parentheses), [-Wconditional-precedence](https://sv-lang.com/warning-ref.html#conditional-precedence), [-Wconsecutive-comparison](https://sv-lang.com/warning-ref.html#consecutive-comparison)
* Added [-Wcase-type](https://sv-lang.com/warning-ref.html#case-type) to warn about case statements with mismatching types in their item expressions
* Added [-Wcase-default](https://sv-lang.com/warning-ref.html#case-default) which warns about case statements that don't include a `default` label
* Added [-Wcase-outside-range](https://sv-lang.com/warning-ref.html#case-outside-range) which warns for case items that can never be matched because they are outside the range of the case condition expression
* Added [-Wcase-enum](https://sv-lang.com/warning-ref.html#case-enum) and [-Wcase-enum-explicit](https://sv-lang.com/warning-ref.html#case-enum-explicit) which warns about enum values that are missing from a case statement (with and without the presence of a `default` label, respectively)
* Added [-Wcase-dup](https://sv-lang.com/warning-ref.html#case-dup) which warns about duplicate item expressions in a case statement
* Added [-Wcase-overlap](https://sv-lang.com/warning-ref.html#case-overlap) which warns about overlapping case items (due to wildcard bits)
* Added [-Wcase-not-wildcard](https://sv-lang.com/warning-ref.html#case-not-wildcard) and [-Wcasez-with-x](https://sv-lang.com/warning-ref.html#casez-with-x) which warn about potentially misleading wildcard bits in non-wildcard case statements
* Added initial support for instance caching, which skips elaborating identical module instances to speed up elaboration. This is currently hidden behind the `--disable-instance-caching` command line flag because when turned on not all multi-driven errors are properly issued. Once all issues have been worked out the feature will be turned on by default.
* Added the ability to output diagnostics to JSON instead of (or in addition to) plain text
* Added `--translate-off-format` which allows specifying comment directives that should act as skipped regions (for example, `// pragma translate_off` and `// pragma translate_on`)
* slang warnings can now be turned on and off within source code using `// slang lint_off` style comment directives
* Added `--ast-json-detailed-types` to include detailed type information in AST JSON output
* slang-tidy gained a `clkNameRegexString` option to control how clocks are named (thanks to @spomatasmd)

### Improvements
* Made -Wuseless-cast a bit less noisy -- it now does not warn about expressions involving genvars or cases where types are matching but one or the other has a different typedef alias name
* -Wsign-compare no longer warns about expressions involving genvars
* -Wvector-overflow no longer warns about signed literals with binary, octal, or hex bases that place a bit in the MSB
* Made some build tweaks to support hermetic builds (thanks to @cc10512)
* Added support for unions to slang-reflect (thanks to @Sustrak)
* Changed the error issued for sequences that can never be matched to be a warning instead (-Wseq-no-match) and added additional context to the diagnostic message
* Made minor tweaks to improve defparam and bind resolution performance
* -Wsign-conversion will no longer warn for certain system functions that have a return type of `int` but in practice only return a single bit result
* Made some minor improvements to parser error recovery when struct definitions are missing a closing brace
* Inline genvars declared in generate loops are now included in the generate loop's members list when serializing the AST
* The pyslang packaging build is now done in this repo instead of a separate downstream repo (thanks to @parker-research)
* pyslang wheels now include support for arm64 (thanks to @gadfort)
* Documentation now includes the READMEs for the various ancillary slang tools
* Added stub generation to the Python distribution (thanks to @parker-research)

### Fixes
* Fixed a bug with constant evaluation of left-hand side assignment patterns that require implicit conversions to be applied
* Fixed the locations returned by Trivia::getExplicitLocation for nested trivia involving directives (thanks to @povik)
* Fixed checking of illegal property negation operator when used within recursive property instantiations (thanks to @likeamahoney)
* Fixed a bug with serializing UninstantiatedDef AST nodes that use implicit named port connections
* Fixed a crash when checking duplicate drivers in assignments to invalid ranges of a vector
* Correctly allow unpacked unions to be used in equality and conditional expressions
* Fixed spurious warnings inside an unused generic class that instantiates the default specialization of itself
* Fixed Python bindings build to work with Python 3.13 (thanks to @vowstar)
* Fixed a spurious error when assigning the empty queue to an unresolved / unknown typed variable
* Correctly disallow override specifiers on class constructor declarations
* Correctly report an error for unbased unsized literals that use a `?` instead of a `z` character for high impedance
* Fixed handling of connections of interface arrays to ports with different declared dimensions
* Fixed a bug in constant evaluation of packed struct member access
* Correctly disallow select expressions of a parenthesized subexpression
* Fixed a bug where some type declarations in two modules with different parameter values could be erroneously considered equivalent to each other (thanks to @povik)
* Correctly disallow derived class virtual methods from declaring a different visibility level from their base class method
* Reworked how enum types are implemented to fix various issues related to enum values declared inside subexpressions from being visible to their surrounding scopes
* Fixed several issues related to enum value initializers that try to refer to themselves or other enum values
* Fixed a parser crash when an invalid class override specifier is at the very end of a file
* Fixed a potentially unbounded loop when resolving a specific case of invalid bind directives
* Fixed bad diagnostic output related to instantiating properties with missing formal argument names
* Fixed several minor issues with the Python bindings (thanks to @parker-research)
* Fixed bugs with pattern variables not being visible in certain scopes where they otherwise should have been
* Pattern variables are now properly usable from static variable initializer expressions
* $sformat in constant expressions now works properly with %p specifiers
* Fixed -Wwidth-expand to apply to conditional expressions
* Fixed \[\*\] and ##\[\*\] sequence repetitions to start from 0 instead of 1 (thanks to @georgerennie)
* Fixed a case where nested attributes were not properly diagnosed (thanks to @likeamahoney)
* Fixed type resolution for expressions involving static casts; previously the operand of the cast was considered self determined, but now the type of the cast is correctly propagated to the operand
* Fixed a bug in SyntaxNode::isEquivalentTo which would cause it to sometimes return the wrong result
* Fixed the direction of argument binding for n-output gate terminals


## [v7.0] - 2024-09-26
### Language Support
* Select expressions of packed arrays now always return an unsigned type, as mandated by the LRM
* Clocking skew delays now properly require a constant value
* Enforce that static methods can't have override specifiers
* The error for invalid state-dependent path conditions in specify blocks can now be downgraded with -Wspecify-condition-expr for compatibility with other tools
* Added support for the optional system tasks and functions from Annex D in the LRM: `$countdrivers`, `$list`, `$input`, `$key`, `$nokey`, `$reset`, `$reset_count`, `$reset_value`, `$save`, `$incsave`, `$restart`, `$scope`, `$scale`, `$showscopes`, `$showvars`, `$sreadmemb`, `$sreadmemh`, `$getpattern`
* Added support for the optional compiler directives from Annex E in the LRM: `` `default_decay_time ``, `` `default_trireg_strength ``, `` `delay_mode_distributed ``, `` `delay_mode_path ``, `` `delay_mode_unit ``, `` `delay_mode_zero ``
* Rules about nondegeneracy of sequences and properties are now enforced (thanks to @likeamahoney)
* Special case rules about how name resolution works in bind directives are now enforced
* Changed the definition of "simple types" to include `string` to allow using it as a target for assignment pattern fields (thanks to @likeamahoney)
* Rules for inconsistent net types connected via an implicit named port connection are now enforced (thanks to @likeamahoney)
#### Clarifications in IEEE 1800-2023
* Assertion clocking events can't reference automatic variables
* The `.*` token sequence is actually two separate tokens that can be separated by whitespace
* Functions in constraints cannot have `inout` arguments
* Constraint subexpression can be of any type as long as their final expression type is numeric and they don't reference random variables
* The argument to `$isunbounded` must be a parameter name (only enforced as a pedantic warning in slang)
* Edge-sensitive paths in specify blocks can specify an edge keyword without also including a data source expression
* Only bidirectional switches allow connections to nets with user-defined net types (other primitives do not)
#### New Features in IEEE 1800-2023
* Constraint expressions and random variables can have `real` types
* `dist` expressions can have a `default` specifier
* `dist` expressions can have `real` types
* solve-before constraints can specify array.size() as well as regular random variables
* disable soft constraints can target array.size()
* Constraint blocks can have override specifiers (initial / extends / final)
* Covergroups can inherit from covergroups in parent classes
* Coverpoints can have `real` types
* Covergroups have new options: `cross_retain_auto_bins` and `real_interval`
* New system functions `$timeunit`, `$timeprecision`, and `$stacktrace`

### General Features
* Added [-Wunsigned-arith-shift](https://sv-lang.com/warning-ref.html#unsigned-arith-shift) which warns about suspicious arithmetic right shifts of unsigned types
* Added [-Wstatic-init-order](https://sv-lang.com/warning-ref.html#static-init-order) and [-Wstatic-init-value](https://sv-lang.com/warning-ref.html#static-init-value) which warn about static initializers that depend on uninitialized values or an undefined order of other static initializers
* Added [-Wfloat-int-conv](https://sv-lang.com/warning-ref.html#float-int-conv) and [-Wint-float-conv](https://sv-lang.com/warning-ref.html#int-float-conv) which warn about implicit conversions between floating point and integer types
* Added [-Wfloat-narrow](https://sv-lang.com/warning-ref.html#float-narrow) and [-Wfloat-widen](https://sv-lang.com/warning-ref.html#float-widen) which warn about implicit conversions between floating point types of differing widths
* Added [-Wunused-import](https://sv-lang.com/warning-ref.html#unused-import) and [-Wunused-wildcard-import](https://sv-lang.com/warning-ref.html#unused-wildcard-import) which warn about unused import directives
* Added [-Warith-op-mismatch](https://sv-lang.com/warning-ref.html#arith-op-mismatch), [-Wbitwise-op-mismatch](https://sv-lang.com/warning-ref.html#bitwise-op-mismatch), [-Wcomparison-mismatch](https://sv-lang.com/warning-ref.html#comparison-mismatch), and [-Wsign-compare](https://sv-lang.com/warning-ref.html#sign-compare) which all warn about different cases of mismatched types in binary expressions
* slang-netlist has experimental support for detecting combinatorial loops (thanks to @udif)
* Added `--allow-merging-ansi-ports` (included in "vcs" compat mode) which allows non-standard behavior in which ANSI module ports can duplicate net and variables declared within the module
* Added `--ast-json-source-info` which includes source line information when dumping an AST to JSON (thanks to @KennethDRoe)
* Added `--enable-legacy-protect` which enables support for nonstandard / legacy protected envelopes: Verilog-XL style `` `protect `` directives and Verilog-A style `// pragma protect` comments

### Improvements
* Default value expressions for parameters that are overridden are now checked for basic correctness and other parameters they reference will not warn for being "unused"
* Made several minor improvements to the locations reported for propagated type conversion warnings
* Sped up `Compilation` object construction by reorganizing how system subroutines are created and registered
* Improved the parser error reported when encountering an extraneous end delimiter in a member list
* Various fixes and improvements were made to slang-netlist (thanks to @jameshanlon, @udif)
* Added options to slang-tidy to better control what gets output (thanks to @Sustrak)
* Added a bunch of new checks to slang-tidy (thanks to @JoelSole-Semidyn)
* Improved handling of source files that contain non-UTF8 comments (thanks to @udif)
* Fixed and improved various parts of the SyntaxRewriter API (thanks to @sgizler)

### Fixes
* Fixed several AST serialization methods (thanks to @tdp2110, @likeamahoney, @Kitaev2003, @cyuzuzo-j)
* Fixed the return type of DPI import tasks
* Fixed a bug that caused some `inout` ports to warn as "unused"
* Fixed the checking of the `extends` override specifier when the containing class has no base class
* Fixed a case where bracketed delay expressions in sequence concatenations were not checked for correctness
* Fixed the type of the iterators used in with-expressions for covergroup bins
* Fixed a bug that sometimes prevented printing the correct scope for type alias names in diagnostic messages
* Fixed the hierarchical path string created for symbols inside of unnamed generate blocks (thanks to @povik)
* Fixed spurious errors that could occur when using generic class instantiations inside uninstantiated generate blocks
* Correctly disallow passing expressions of `void` type to format style system functions (thanks to @tdp2110)
* Fixed a bug where parameters that referred to themselves via hierarchical reference would cause a crash instead of reporting a diagnostic
* Fixed `PATHPULSE$` specparam initializers to allow providing only one value instead of requiring two (thanks to @likeamahoney)
* Fixed PLA tasks to accept concatenation expressions as arguments without reporting an error about the direction of the argument bounds (thanks to @likeamahoney)
* Fixed a bug that could cause spurious errors in uninstantiated generic class definitions
* Fixed the Symbol::getHierarchicalPath API to round-trip correctly
* Fixed JSON serialization of integers to round-trip correctly
* Fixed a bug in resolving defparam values inside of generate loops
* Fixed checking of event arguments in system timing check functions
* Fixed checking of deferred assertion function calls (thanks to @likeamahoney)
* Correctly issue an error if a sequence or property has a formal argument with the same name as a local variable declaration (thanks to @likeamahoney)
* Fixed a case of recursive property instantiation that was incorrectly disallowed (thanks to @likeamahoney)
* Fixed bugs in checking for overlapping user-defined primitive table rows (thanks to @likeamahoney)
* Fixed infinite loops in the parser when encountering constraint blocks with certain kinds of invalid tokens in them (thanks to @likeamahoney)
* Fixed errors in assigning to select expressions involving members of virtual interfaces (thanks to @micron-ian)


## [v6.0] - 2024-04-21
### Language Support
* Added `--allow-bare-value-param-assigment` (included in 'vcs' compat mode) to allow a non-standard module instantiation syntax where a single parameter value can be supplied without including parentheses
* Added `--allow-self-determined-stream-concat` (included in 'vcs' compat mode) to allow the use of streaming concatenation expressions in self-determined contexts (instead of just in assignments)
* Added `--allow-multi-driven-locals` (included in 'vcs' compat mode) to allow subroutine local variables to be driven by multiple always_ff / always_comb blocks
* Added full support for SystemVerilog libraries and configurations
* Added support for equality comparisons between virtual interfaces and actual interface instances (thanks to @likeamahoney)
* Ref args are now correctly disallowed in fork-join_any and join_none blocks
* Wildcard port connections now correctly avoid importing new symbols into a scope via wildcard imports
* Added support for referencing interface instances in unpacked array concatenations involving virtual interface arrays
#### Clarifications in IEEE 1800-2023
* Unsized integer literals can be any bit width, not just capped at 32 bits.
* Unpacked unions are allowed as net types
* Time literals should be scaled but *not* rounded to the current time precision
* Multiline block comments are allowed in macro definitions
* Set membership operations (case statements, inside operator) always allow unbounded literals
* Unbounded literals can only be assigned to parameters with simple bit vector types
* $cast arguments don't need to be singular at compile time
* Checking for multi-driven variables in subroutines invoked from always_comb/_latch/_ff doesn't apply to tasks, only functions
* Non-blocking assignments to elements of dynamic arrays are not allowed
* Static casts are assignment-like contexts
* Tagged union expressions must be primaries only (binary expressions are not allowed)
* Severity system tasks should work in constant functions (and behave as elaboration-time tasks)
#### New Features in IEEE 1800-2023
* Triple quoted (multiline) string literals
* Macro stringification with triple quoted strings
* Type parameters and the type() operator can now refer to incomplete forward typedefs
* Type parameters can now specify a type restriction just like forward typedefs
* The `timescale directive is disallowed inside design elements
* Boolean expressions in conditional directives (ifdef, ifndef)
* Function call expressions can be chained (slang already supported this but several issues related to it were fixed)
* `type(this)` is now allowed in static contexts within class declarations
* Soft packed unions
* The `index` method of array iterators can be renamed via an argument to the method call
* Unpacked arrays have a built-in `map` method
* Classes can be declared `final`
* Class constructor argument lists and `extends` argument lists can be declared `default`
* Class methods can be declared `initial`, `extends`, and `final`
* Added the `weak_reference` built-in class
* Interface classes can be declared within other classes
* The built-in `process` class is declared `final`
* Value ranges gain new absolute / relative tolerance operators
* `ref static` subroutine arguments

### General Features
* Added [-Wmultibit-edge](https://sv-lang.com/warning-ref.html#multibit-edge) (on by default) to warn about clock edge triggers on multibit expressions
* Added [-Wint-bool-conv](https://sv-lang.com/warning-ref.html#int-bool-conv) and [-Wfloat-bool-conv](https://sv-lang.com/warning-ref.html#float-bool-conv) to warn about multibit integer and floating point expressions used in a boolean context
* Added [-Wuseless-cast](https://sv-lang.com/warning-ref.html#useless-cast) to warn about explicit casts to the same type as the underlying expression
* Added [-Wunknown-sys-name](https://sv-lang.com/warning-ref.html#unknown-sys-name) to allow downgrading the error that occurs when referencing an unknown system task or function
* Added [compilation unit listings](https://sv-lang.com/user-manual.html#unit-listing) to allow fine grained control over how sources are parsed into separate compilation units (including separating macro defines and include directories on a per-unit basis)
* Added `--defaultLibName` to control the name of the default source library
* Added `--std` to choose which version of the LRM slang should conform to. By default this is "1800-2017" but can be set to "1800-2023" to enable new features added in the recently published update to the SystemVerilog LRM.
* Added a new experimental tool, slang-hier, that prints elaborated instances in a design (thanks to @udif)

### Improvements
* `--cmd-ignore` and `--cmd-rename` now also work with options that include a value via an equals expression
* Information about module/interface/program definitions are now included in AST JSON output
* slang-reflect has been improved to support reflecting more complex types for local parameters (thanks to @Sustrak)
* Rewrote analysis of user-defined primitive tables to be much more efficient; previously primitives with large numbers of inputs could take a very long time to analyze
* Command line defines now take precedence over defines in Verilog source files, which matches the behavior of other tools (thanks to @udif)
* -Wvector-overflow has been improved to not warn when forming minimum negative integer literals
* Backslashes at the end of lines in command files are now ignored instead of causing errors (thanks to @udif)

### Fixes
* Fixed several crashes in slang-tidy (thanks to @likeamahoney)
* Fixed a bug where a missing `endif directive didn't always cause an error to be issued
* Fixed the use of the `this` handle in non-static class property initializer expressions
* Fixed a bug where use of the unqualified `randomize` would sometimes find std::randomize when it should have found a class-local randomize method
* Fixed several spurious lexer errors when otherwise invalid tokens are used inside stringified macro expansion
* Fixed a crash in the Python SyntaxVisitor bindings
* Correctly allow instance paths to be used in assert control system function arguments
* Fixed a bug where multi-driver checks for called subroutines didn't apply when one of the source procedures was a plain `always` block
* Fixed bug in parsing empty action blocks for sequences and properties
* Fixed the Python bindings for `Type::isBitstreamType`
* Fixed a crash when calling `getResolutionFunction` on built-in net types
* Fixed a bug in the checking of forward typedef type restrictions
* Fixed the end spacing of stringified macro expansions
* Fixed a macro expansion corner case where an escaped identifier that ends in a backslash was not considered as a line continuation for the macro body
* Fixed several cases where invalid syntax could lead to follow on errors with malformed messages
* Fixed several crashes related to corrupted source files containing embedded null characters or invalid UTF8 sequences
* Fixed a crash that could occur when a source file ended in an invalid hex escape inside an unterminated string literal
* Fixed an infinite loop when parsing a malformed list of terminals in a primitive declaration
* Fixed an infinite loop caused by malformed recursive checker instantiations
* Fixed an infinite loop when parsing case statements with malformed pattern items
* Added checking for several missing invalid corner cases in user-defined primitive declarations
* Fixed the propagation of unbounded literals through parameters used in expressions
* Fixed handling of nested modules to be properly independent of each other when there are multiple instances of their parent module
* Fixed handling of bind directives that target nested modules
* Fixed handling of bind directives that appear in uninstantiated generate blocks
* Fixed handling of include files that don't contain a newline character (thanks to @ihathbeer)
* Fixed handling of classes that declare a member named "\new" with an escaped identifier
* chandles are properly allowed in non-edge event expressions
* Correctly disallow `wait fork` and `expect` in functions and final blocks
* Fixed bug in computing bounds for assignments to slices of unpacked arrays
* Fixed macro argument parsing when there are `(*` and `*)` tokens in them
* Fixed a bug in `SVInt::operator<` when comparing the smallest possible negative integer (thanks to @Krym4s)
* Correctly allow non-blocking assignments with a timing delay to be used in `always_ff` blocks (thanks to @udif)
* Fixed checking of overlapping primitive table rows when the '-' output character is used (thanks to @udif)
* Fixed checking for which kinds of functions are allowed in deferred assertion actions and sequence match items
* Fixed a couple of places where range selects were not properly checked for overflow
* Fixed sorting of diagnostics when buffers are loaded in non-deterministic order
* Added error handling for packages that try to import themselves
* Type references and assignments of type `void` are now correctly disallowed
* Fixed several bugs in slang-netlist (thanks to @jameshanlon)
* Fixed `--allow-toplevel-iface-ports` when used with interface arrays


## [v5.0] - 2023-12-26
### Language Support
* Added support for specifying a modport when connecting an interface array port
* Implicitly typed parameters that have range specifications are now considered assignment-like contexts (this behavior is not specified in the LRM but more intuitively matches user expectations)
* Added support for using assignment patterns as lvalues (which finally finishes full support for assignment patterns)
* Added partial support for SystemVerilog configurations. Support is incomplete and may be buggy.
* Index selects after range/part selects are now disallowed, to conform to the LRM as well as match the behavior of other tools
* An error is now issued for interface ports that connect hierarchically through a generate or instance array, as mandated by the LRM
* An error is now issued for generic interface ports that are connected via a wildcard connection, as mandated by the LRM
* Rules about where classes with private members are allowed to be used in bitstream casts are now enforced
* Relaxed requirement that DPI import declarations have an explicit return type to match behavior of other tools
* Added `-Wdpi-pure-task` to allow downgrading the error that DPI import tasks cannot be marked `pure`
* Added `--relax-string-conversions` (included in "vcs" compat mode) to allow strings to implicitly convert to integers
* Added `--allow-recursive-implicit-call` to allow implicit call expressions to be recursive function calls for compatibility with other tools

### General Features
* Minimum required compiler versions have been bumped to GCC 11, clang 16, and Xcode 15 (should be the last bump for a while)
* Minimum required cmake version has been bumped to 3.20
* Added `--allow-toplevel-iface-ports` to allow top level modules that have interface ports
* Added [-Wconstant-conversion](https://sv-lang.com/warning-ref.html#constant-conversion) which warns about conversions inside constant expressions that lose information
* Added [-Wsign-conversion](https://sv-lang.com/warning-ref.html#sign-conversion) which warns about implicit integral conversions that change sign
* Added a `-L` option to control the default [source library](https://sv-lang.com/user-manual.html#source-libraries) search order
* The `--diag-hierarchy` option now takes a parameter of "always", "never", or "auto" to allow forcing or hiding instance paths in diagnostics

### Improvements
* Made several improvements to -Wimplicit-conv to make it less noisy
* Cleaned up internal code related to wide character support for Windows. slang now relies on the relatively new utf-8 code page support in Windows; this does mean that Unicode paths will now only be handled correctly on or after Windows Version 1903 (May 2019 Update).
* The maximum size of a type has been increased to 2^31 bytes (which matches VCS)
* The `--suppress-warnings` feature has been optimized to not perform unnecessary filesystem operations

### Fixes
* Fixed a case where -Wimplicit-conv would not be issued for mismatching struct types
* Fixed a crash when $static_assert condition is parenthesized
* Fixed the count of compilation errors reported when using -Werror along with `--suppress-warnings`
* Fixed -Wvector-overflow to work correctly with signed literals
* Fixed the type infered for parameters that are assigned vector literals larger than 32-bits wide
* SystemVerilog class types (and other types that contain them) are now limited to the max object size supported by slang (the same limit for structs and arrays that was already present)
* Fixed a few places where large types or expressions could result in internal overflow of variables tracking their sizes, which could cause crashes or other strange behavior. Now a proper error is issued.
* A proper error is now issued for duplicate local variables inside of properties and sequences
* Fixed a crash when trying to connect an extern subroutine implementation to an interface array port
* Fixed a spurious error about signals being multi-driven from uninstantiated generate blocks
* Fixed a spurious error when streaming concatenations are used in port connections of uninstantiated modules
* An appropriate parse error is now issued for generate blocks that are missing a body
* Fixed a crash when classes with cycles in their members are used in a cast expression
* Fixed a bug in parsing parameter ports when their type was explicitly package scoped and the parameter keyword was elided
* Fixed a bug in the slang driver that prevented showing instance paths in diagnostics
* An error is now issued for invalid use of the unique and priority keywords in `else` blocks


## [v4.0] - 2023-08-10
### Language Support
* Finished full support for user-defined primitives by adding error checking for table entries
* Support for whitespace between the two characters of the dist weight operators has been added for compatibility with other tools -- this is an error by default but can be downgraded as needed. See [-Wsplit-distweight-op](https://sv-lang.com/warning-ref.html#split-distweight-op).
* Added support for net aliases
* Added support for checkers
* Added support for extern modules/interfaces/programs/primitives, along with wildcard port lists in declaration headers

### General Features
* slang now requires a C++20 compatible compiler to build (e.g. minimum GCC 10)
* New warnings [-Wport-width-expand](https://sv-lang.com/warning-ref.html#port-width-expand) and [-Wport-width-trunc](https://sv-lang.com/warning-ref.html#port-width-trunc) separate out width warnings that occur in port connections from general expressions elsewhere. This makes it easier to find and target these specific cases of width mismatches.
* New option `--suppress-macro-warnings` that functions similarly to `--suppress-warnings` except that it applies to the original definition location of macros instead of their expansion location. This is useful if, for example, you want to hide warnings from 3rd party macros (like from UVM) that you use in your own code.
* A new experimental tool called `slang-netlist` has been added (thanks to @jameshanlon) -- see the [readme](https://github.com/MikePopoloski/slang/blob/master/tools/netlist/README.md) for more details
* A new experimental tool called `slang-reflect` has been added (thanks to @Sustrak) -- see the [readme](https://github.com/MikePopoloski/slang/tree/master/tools/reflect/README.md) for more details
* The slang build optionally supports obtaining dependencies via [conan.io](https://conan.io/) -- see [the docs](https://sv-lang.com/building.html#dependencies) for details.
* The slang driver now accepts [file patterns](https://sv-lang.com/user-manual.html#file-patterns) to make it easier to select groups of files
* Initial support for [source libraries](https://sv-lang.com/user-manual.html#source-libraries) and library map files has been added. This is only for specifying input files right now but in future releases will be expanded to work with SystemVerilog config declarations.

### Improvements
* When dealing with duplicate module/interface/program definitions (where the error has been downgraded to a warning) slang will now make use of the first definition seen instead of any later ones, to better match the behavior of other tools
* Improved the warnings issued for unused 'inout' ports
* Macros declared in slang headers have been namespaced to avoid polluting user code
* Several hash table implementations used by slang (ska::flat_hash_map, unordered_dense, StringTable) have been removed and consolidated into using boost::unordered. The library includes a minimal boost_unordered.hpp header to avoid needing to depend on all of boost.
* Added a dependency on the mimalloc custom allocator (can be disabled if desired)
* A number of small optimizations (including the switch to boost::unordered and use of mimalloc) combine to improve general slang compilation performance by about 10%
* slang can now build correctly with exceptions and RTTI disabled, to allow integration with other codebases that disable use of these features
* The slang driver will now parse input files in multiple threads by default. This can be disabled with `--threads=1`. This feature is not supported when using `--single-unit`.
* The `--libdir` feature will now search for files based on interface port declarations in addition to module instantiations (thanks to @AndrewNolte)
* Support for visitors has been added to the Python bindings (thanks to @tdp2110)
* Low-level file loading routines in slang have been rewritten to use platform-level APIs. This should slightly improve performance, but more importantly it allows slang to report system-specific error messages when file loading fails.
* Failed file loads invoked via the Python bindings now raise an appropriate Python exception
* The `--suppress-warnings` option has been changed to take a file pattern instead of a directory path prefix. Existing uses of this flag will need to be updated to the new behavior.
* Most command line arguments that accept multiple values now accept those values as a comma-separated list in addition to repeating the argument multiple times
* slang can now read input from stdin by specifying a file named '-'

### Fixes
* Fixed a bug that prevented indexing into an interface array when accessing that array hierarchically
* break and continue statements are now correctly disallowed from controlling a loop outside of a fork-join block
* Duplicate driver checking now applies to signals accessed via modports
* Subroutine ports with initializers will now issue an appropriate error
* Subroutine argument default values are now checked for the correct direction and count as drivers for target symbols
* Fixed messaging generated by elaboration system tasks when arguments are invalid
* Fixed an off-by-one error in symbol lookup location for detecting whether parameters are used before they are declared
* Fixed a few return value policies in the Python bindings that were incorrect
* Fixed a bug where a continuous assign statement that referenced an implicit net more than once would cause an error about duplicate net declarations
* Fixed the use of the $global_clocking system functions in direct event controls
* Fixed an erroneous diagnostic when checking which kinds of expressions are allowed in a binary `and` or `or` property expression
* Fixed parsing of tagged patterns when followed immediately by a `&&&` predicate
* Added tests and fixed resulting issues found in AST serialization and visitation methods
* The Compilation constructor now ensures it safely only adds type diagnostic printing callbacks once, to allow multithreaded use of separate Compilation objects
* Fixed the error message reported for -Wimplicit-port-type-mismatch -- it was reporting the wrong types involved
* Fixed parsing of parameter ports that have multiple declarators -- previously later parameters in the list were not being associated with the prior type declaration


## [v3.0] - 2023-03-18
### Highlights
As of this release slang passes 100% of the tests at https://github.com/chipsalliance/sv-tests (the only tool able to do so).

### Language Support
* Added support for specify module timing paths
* Added support for specify pulsestyle and showcancelled directives
* Added support for `PATHPULSE$` specparams
* Added support for system timing checks
* Added support for program namespacing rules
* Added support for anonymous programs
* Added support for DPI open array typed arguments
* Added support for `$inferred_clock` and `$inferred_disable`
* Finished full support for bind directives
* Finished full support for defparams

### General Features
* New option `--obfuscate-ids` when used with `--preprocess` will replace all identifiers in the output with obfuscated alphanumeric strings (thanks to @Sustrak)
* Added a group of new warnings to report on unused code elements; see [-Wunused](https://sv-lang.com/warning-ref.html#unused)
* A new (currently experimental) tool, `slang-tidy`, has been added as a place to collect more in-depth or project-specific static analysis rules (thanks to @Sustrak).
* New option `--suppress-warnings` allows suppressing warnings from one or more file paths, intended to allow easily hiding warnings from 3rd party code

### Improvements
* The default library name for slang has been changed to "libsvlang" to avoid clashing with an existing "S-lang" package on most Linux systems. The library name is now configureable via CMake.
* Errors about unknown package names are now ignored in lint-only mode
* Drastically improved the performance of overlapping driver checking and driver loop unrolling. For large projects this may reduce compile times by as much as 80-90%.
* Net charge strength and drive strength have been added to the AST
* Added human-friendly names for function arguments in Python bindings (thanks to @Kuree)
* Conditional statements in constant functions now implement unique/priority semantics (thanks to @HungMingWu)
* Procedural force/release of bit selects or part selects is an error according to the LRM; this error can now be downgraded to a warning for compatibility with other tools (thanks to @udif)
* Implicit named port connections with inequivalent types are disallowed by the LRM; this error can now be downgraded to a warning for compatibility with other tools
* When printing type names in diagnostics, if more than one type shares the same simple name, they will now be disambiguated with their full path
* A new `--timescale` option allows setting a default time scale for design elements. If this option is not set, there is no default and an error will be
issued if not all elements have a time scale specified (as required by the LRM).

### Fixes
* Parameters used inside specify blocks will now issue an appropriate warning
* Fixed an issue where the parser erroneously allowed selects of integer literal expressions
* Top-level programs are now automatically instantiated, just like top-level modules
* Implicit covergroups declared inside classes were previously not being checked for correctness
* Fixed parser handling of spacing within `always@( *)` statements being misinterpreted as a closing attribute token (thanks to @godblesszhouzhou)
* Fixed a bug in the lookup location used for non-ansi port symbol attribute expressions
* Fixed `-Werror` to actually work
* Tweaked handling of unbased unsized literals to reduce false-positive width warnings
* Changed scoped access to incomplete forward typedefs to be allowed as long as the final name in the chain is not a type (matches behavior of other tools)
* The parser now correctly disallows attributes on assignment operators
* References to compilation unit items from within packages is now correctly disallowed
* Hierarchical references from packages to items outside that package are now correctly disallowed
* Bit-vector system functions (such as `$countbits`) can now be used with bitstream types (as opposed to just integral types)
* Max size limits for packed and unpacked arrays and structs are now strictly enforced
* Invalid inferred time scales will now issue an appropriate error
* Fixed a bug in arithmetic of large constants at compile time (thanks to @adream307)


## [v2.0] - 2022-10-29
### Highlights
This release focuses on making slang much more usable as a library. There's been a large amount of refactoring
and reorganizing to make usage more straightforward. The CMake build was rewritten, and documentation showing how to
integrate the library has been improved. Python bindings have been added to make it easy to use slang in scripts and tools.

### Language Support
* Added support for modport port expressions
* Added support for modport exports and `extern` interface methods (including the rules for `extern forkjoin` methods)
* Directionality of modport ports is now enforced (e.g. assigning to an input modport port is now an error)
* Added full support for SystemVerilog's pattern matching feature, including usage in constant expressions
* Added parsing support for config declarations
* The parser now enforces syntax rules around specify block edge descriptors
* Port connection slicing across arrays of instances is now also allowed with implicit port connections
* Access to static class data members via an incomplete forward typedef is now allowed
* Compile-time constant out-of-bounds element and range selects have always been an error in slang. The LRM allows for them to either be an error or optionally to result in `'x` and compilation to continue -- to support this option the resulting errors have been changed to suppressible warnings (though still set to errors by default).
* `` `pragma protect`` directives are now validated for correctness and encoded text is now decoded by slang (in all four decoding formats mentioned by the LRM). Actual encrypted text is not decrypted but just skipped instead -- it's very unlikely any IP vendor will ever provide slang with a decryption key so there's little point in implementing it.
* Duplicate module / interface / program / primitive definitions have been made a suppressible error to support legacy workflows (thanks to @udif)

### General Features
* New warning: [-Wempty-body](https://sv-lang.com/warning-ref.html#empty-body) (on by default) warns about likely accidental usage of semicolons after a loop or if condition that causes the body to be empty
* New warning: [-Wreversed-range](https://sv-lang.com/warning-ref.html#reversed-range) (on by default) warns about a reversed open range that will behave as if it's an empty set instead
* Added [Python bindings](https://github.com/MikePopoloski/pyslang) for the library
* Driver code has been factored out of the slang-driver tool into a [Driver class](https://sv-lang.com/classslang_1_1driver_1_1_driver.html) that can be consumed by users of the library that are creating their own frontend tools
* slang now treats all input source files as being UTF-8 encoded. Previously slang required all sources to be ASCII encoded but did not strictly enforce that, and could behave incorrectly when encountering non-ASCII characters. Now all characters are validated and UTF-8 sequences are handled correctly (and are allowed without issue inside string literals and code comments). Invalid UTF-8 sequences are diagnosed and a warning will be issued.
* The default set of warnings was tweaked - some were added and some removed. See the [Warning Reference](https://sv-lang.com/warning-ref.html) for more information about which are on by default.
* The `--libraries-inherit-macros` flag was added to allow macros defined in primary source files to bleed over into automatically loaded library files. The `--single-unit` option must also be used when providing this option.
* New options `--cmd-ignore` and `--cmd-rename` can be used when you have existing command files with option flags designed for another tool to process (thanks to @udif)
* New option `--ignore-directive` can be used to ignore vendor-specific preprocessor directives that would otherwise cause slang to flag an error (thanks to @udif)
* Added `--time-trace` to profile where slang is spending its compilation time

### Improvements
* slang now reports a better error when you forget to put parenthesis after a module or interface instantiation
* Lots of internal code cleanup, static analysis and lint fixes, and cleanup of TODOs in this release
* Large integers printed in diagnostics will now be abbreviated to avoid filling the console with tons of digits
* Added a limit to the size of instance arrays, to avoid hangs and running out of memory when typos produce huge array sizes. Use `--max-instance-array` if you run into the limit in a real design.
* Made several improvements to parser error recovery to cover common coding errors
* Several improvements were made to the SyntaxVisitor and SyntaxRewriter helper classes (thanks to @HungMingWu)
* Many improvements were made to the cmake build and installation flow. slang should be much more easily consumed as a library in downstream projects.
* Wrote more documentation and improved the doc build and its presentation
* A lot of code was reorganized internally into more easily discovered locations. Library code is now organized into namespaces.
* slang should now build correctly as a shared library out of the box
* Made several minor optimizations across the library that should add up to about 10-15% compilation speed improvement for typical workflows
* The minimum compiler version for slang was bumped to GCC 9. This will move to GCC 10 (and allow use of C++20 features) after the next release.

### Fixes
* Fixed ICE when a subroutine declaration refers to itself in its own return type declaration
* Fixed several issues with Unicode path handling on Windows
* Fixed a parser bug where a colon followed immediately by a line comment would be parsed incorrectly (thanks to @HungMingWu)
* Fixed a parsing bug with `restrict property` statements
* Fixed several crashes and internal assertions in corner cases discovered by fuzz testing
* Fixed a number of cases where a proper diagnostic in an error scenario would be followed by one or more spurious diagnostics -- now only the one proper diagnostic is issued
* Fixed a number of cases where a diagnostic with a formatted message might put an empty string into that message, which was confusing and not helpful
* Constraint blocks are now correctly disallowed outside of class declarations
* The `$bits` system function can now correctly reference automatic variables from static initializers
* Fixed struct member declarations that referred to other members in the same struct type as part of their type declaration
* Fixed handling of defparams when there are infinitely recursive modules in the design
* The macro list printed by `--macros-only` is now sorted for consistent ordering between runs
* Fixed a bug where diagnostic pragmas were not correctly handled when found in automatically loaded library source files
* Source files listed in command files are now processed strictly in order relative to files listed in other command files, which gives predictable behavior when treating them as a single unit
* The check for maximum include stack depth was erroneously including all files in its count when using single-unit builds
* Fixed a bug that could cause case statements in constant expression to be misevaluated under certain conditions
* Fixed the inferred type of untyped parameters when initialized from an equivalent but not matching type expression
* Fixed a bug in the parser that could misparse delayed statements after an event control expression


## [v1.0] - 2022-06-25
### Highlights
slang can now detect and enforce all of the various rules surrounding multiple drivers on nets, variables, and ports. This release also comes with support for functional coverage constructs, opt-in support for hierarchical names used within constant expressions, and some additional compatibility functionality to make it easier to use with codebases that primarily build with other, less-conformant tools.

As of this release, no pre-built binaries will be included. They were of limited usefulness and difficult to maintain and so it's not worth providing them -- build from the source release instead.

### Language Support
* Added full support for covergroups, cover points, cover crosses, coverage bins and options.
* Added support for untyped mailboxes.
* Hierarchical references can now be used in constant expressions by passing the `--allow-hierarchical-const` flag. This is not strictly legal in SystemVerilog but other tools allow it and so slang supports it for compatibility.
* Added support for non-ansi interface ports.
* Added support for user-defined nettypes in module and interface port lists.
* Added support for non-ansi "multiports" and sliced ports.
* Added support for explicit ansi and non-ansi ports.
* Added support for generic interface ports.
* Added support for nested module and interface declarations.
* Added the LRM rules for port collapsing of dissimilar net types.
* Added rules around multiple drivers or mixed continuous and procedural drivers for variables and uwires.
* Added rules for port connection directions (input vs output).
* Added rules to disallow reading output clock variables or continuous assignments to the target of a clock variable.
* Added rules to disallow assertion local variables from being driven by more than one output local variable formal argument.
* Added rules about what timing controls are allowed in always_comb / always_latch / always_ff.
* Added rules for user-defined nettype resolution functions.
* Added LRM-specified warnings when net port coercion occurs.
* Added full support for interconnect nets.
* Added support for let declarations and nettypes inside of statement blocks.

### General Features
* A missing include directory passed to the driver tool is now a warning instead of an error.
* A `--compat` flag was added to allow specifying general compatibility requirements with other tools. Currently only `vcs` is supported as a value. This enables a bunch of other flags to try to be compatible with VCS as much as possible.
* `+incdir` and `+define` flags were added to increase compatibility with other tools.
* Support for "command files" was added -- use the `-F` and `-f` flags to specify the path to a command file. Command files allow more conveniently specifying large lists of files and command line options to an invocation of the tool. See [Command Files](https://sv-lang.com/user-manual.html#command-files) for more detail.
* Added a $static_assert elaboration task that takes a condition and fails compilation if that condition is false. See [Nonstandard Built-In Functions](https://sv-lang.com/user-manual.html#system-funcs) for an example.
* Added a `--relax-enum-conversions` flag to do less strict type checking of enum conversions, for compatibility with other tools.
* Integer literal overflow is now a warning instead of an error.
* All warning flags are now documented with examples here: [Warning Reference](https://sv-lang.com/warning-ref.html)
* The `-Wno-top` warning flag was renamed to `-Wmissing-top` to avoid confusion with the -no prefix.
* Added a `--allow-dup-initial-drivers` flag which allows duplicate drivers from initial blocks instead of causing an error, for compatibility with other tools.
* By default, procedural `for` loops will be unrolled if possible before checking for duplicate driver errors. The LRM is actually more strict and does not allow this looser form of driver checking, so a `--strict-driver-checking` flag has been added to disable it. More details at [Driver Loop Unrolling](https://sv-lang.com/user-manual.html#loop-unroll).

### Fixes
* A better error is reported when trying to hierarchically refer to a type name.
* `$unit` based names are no longer erroneously considered hierarchical.
* The coverage system functions now allow a standalone `$root` as an argument.
* Finished a bunch of TODOs and corner case handling in port declarations.
* Made several tweaks to the parser's error recovery to get better diagnostics for commonly made mistakes.
* Fixed issues with non-ansi port declarations that used named types.
* Port initializers are now correctly required to be constants.
* The $dumpvars function is now allowed to dump nets as well.
* Fixed ICE when exporting an imported enum member from a package.
* Fixed the printing of hierarchical path names in diagnostics.
* Fixed macro stringification of substituted string literals.
* Parameters with unpacked dimensions are now allowed to have a partially inferred type (with a `logic` base element type).
* Report an error for variables connected to `inout` ports.
* Report an error for unconnected `ref` ports.
* Top-level modules cannot have `ref` ports.
* Fixed JSON serialization of method prototype arguments.
* A better error is reported when trying to assign to a constant.
* Correctly disallow `inout` uwire ports.
* Fixed how subroutine argument types are inferred if not explicitly provided.
* Fixed a bug that allowed some errors in class randomize lookups to go unreported.
* Fixed a double reporting of errors when enums have an invalid base type.
* Fixed selection of enum values that are members of a struct declaration.
* Fixed type compatibility checking for types that share the same source syntax but live in different logical places in the hierarchy.
* Report an error if there are cycles in a class inheritance chain.
* Fixed the threshold for unrecoverable lexer errors to not include warnings in the count.
* Fixed some corner cases where lvalues of system methods were not properly validated.
* Correctly error if there are duplicate out-of-block class method definitions.
* Correctly require for loop variable declarations to have initializers.
* Fixed a few parsing corner cases for user-defined primitives.
* Correctly disallow assertion local variables from being referenced in event expressions.
* Fixed an incorrect implicit conversion of string literals inside of concatenation expressions.


## [v0.9] - 2022-01-06
### Highlights
This release focused on fixing bugs, improving compatibility with other tools, and internal code cleanup. There were still some good language additions though, such as let expressions and randsequence statements.

### Language Support
* Added the built-in coverage control methods and predefined macros (thanks @jrudess)
* Added the PLA system tasks (thanks @jrudess)
* Added support for let declarations and let expressions
* Added support for package export directives
* Added full support for union data types, including packed / unpacked / packed tagged / unpacked tagged variants
* Added support for randcase statements
* Added support for randsequence statements
* Added more support for assignment patterns and cleaned up various corner cases and error handling issues. The only thing still not supported for assignment patterns is when they are used as an lvalue.
* Added support for $psprintf as a non-standard alias for $sformatf for compatibility with other tools
* Allow macros to be named after keywords for compatibility with other tools
* Added support for extended foreach array name syntax for compatibility with other tools. For example:
```
int array[2][2];
foreach (array[i]) begin
    foreach (array[i][j]) begin
        array[i][j] = (i + 1) * (j + 1);
    end
end
```
* Allow macro argument substitution inside of escaped identifiers for compatibility with other tools
* Allow macro expanded arguments to insert line continuations when used inside another define directive for compatibility with other tools
* Added support for clocking blocks in modports
* Added support for accessing clocking blocks through virtual interfaces
* Changed rand_mode and constraint_mode to always be considered functions for compatibility with other tools
* Specifying a lifetime on a method prototype has been changed from an error to a warning, to make life easier for legacy codebases

### General Features
* The minimum required cmake version has been bumped to 3.15
* Added a warning for non-blocking assignments used in final blocks (thanks @jrudess)
* Made some general improvements to the SyntaxRewriter APIs
* Instance caching was removed and parameter evaluation was reworked to better support hierarchical names in parameter values in the future. This is not allowed in SystemVerilog but some tools allow it anyway, so this sets the groundwork for eventually supporting it in slang as well.

### Fixes
* Fixed some spurious errors inside of foreach loops within uninstantiated modules
* Fixed error reporting when an invalid base type is used for an enum
* Fixed error reporting when an invalid net initializer is used in a package
* Fixed the check for tasks being called from a constant expression
* Fixed a crash when specparams are given an invalid data type
* Fixed the error message issued when dynamic array range selection bounds are reversed
* Fixed a crash within the handling of unbounded literals being assigned to parameters
* Correctly prevent self-referential parameter initializers
* Correctly allow property and sequence expressions in instance port connections
* Fixed various bugs in parsing covergroups
* Fixed an issue that could cause array iterator methods to evaluate to the wrong value in constant expressions
* Correctly allow event trigger and wait_order statements to target an element of an array of events
* Fixed class member accessibility checking from within randomize inline constraint blocks
* Fixed type checking for unpacked arrays of strings in set membership expressions
* Fixed overriding of inherited enumerands in extended classes
* Fixed class member accessibility checking from out-of-block method default argument expressions
* Fixed parsing of virtual interface properties with class qualifiers
* Added class definitions to JSON AST output
* Fixed a parsing ambiguity in parenthesized event expressions
* Fixed an assertion when macro stringifying an escaped identifier
* Fixed dist constraint type checking
* Fixed implicit macro concatenation with adjacent tokens
* Correctly allow scope randomize arguments to be considered rand variables
* Fixed a bug in SVInt::operator< where both sides are 0 with large bit widths
* Fixed an assertion when data type expressions have erroneous invocation syntax
* Fixed a sequence repetition parsing bug
* Fixed lookup resolving through typedefs that point to an error type
* Fixed binding of special methods on dynamic array (and other) types
* Fixed crash on default value checking for empty assignment patterns
* Fixed checking of allowed types in constraint expressions
* Fixed spurious errors in virtual interface assignment checking
* Correctly disallow out-of-block class methods from having static variable lifetime
* Fixed $sformat argument checking
* Fixed class inheritance issues caused by circular references in base class constructor calls
* Fixed spurious errors in uninstantiated generic classes with unknown base classes
* Improved error reporting for invalid uses of dist expressions
* Correctly handle nested chains of invocable symbols after lookup
* Fixed an off-by-one error in lexer's splitTokens method that led to misparsing some literals
* Fixed a crash when speculatively evaluating an assignment to an expression type that doesn't implement evalLValue
* Fixed various places that could silently fail during constant evaluation
* Fixed an issue where upward names could fail to properly issue all related diagnostics
* Fixed evaluation of body parameters with defaults that depend on local functions

### Extra Thanks
* @Kuree for some build fixes and adding macos to the CI build
* @jesec for some patches to fix the build on non-x86_64 platforms
* @eggman79 for reporting and providing a patch for a memory leak
* @jrudess for reporting many issues and providing helpful test cases
* @chengniansun for running fuzz testing and reporting a bunch of discovered crashes


## [v0.8] - 2021-08-14
### Highlights
Support was added for concurrent assertions, including sequences, properties, and clocking blocks.

### Language Support
* Support for declaring sequences, including all sequence expressions
* Support for declaring properties, including all property expressions
* Support for all concurrent assertion statements
* Initial support for parsing checker declarations
* Support for `#1step` delay values
* Support for clocking blocks and clocking variables
* Support for default and global clocking blocks
* Support for cycle delays
* Support for synchronous drives
* Added the $global_clock system function
* Added the global clocking sampled value system functions
* Support for default disable declarations
* Support for slicing arrays of instances in hierarchical selections
* Initial parsing support for net aliases
* Initial parsing support for package exports
* Initial parsing support for randsequence statements
* Support for assigning unbounded literals to parameters
* Added the $isunbounded system function

### General Features
* Added a specialized diagnostic for when `wire` is misused as a data type
* Added a set of CLI options to control the format of printed diagnostics, such as whether they include line numbers, column numbers, source snippets, etc.
* Added a `--allow-use-before-declare` flag which suppresses errors about names being referenced before their declarations, to ease compatibility with less compliant tools
* `--libdir` will now search for missing packages in addition to missing modules

### Fixes
* Fixed many parsing issues related to assertion expressions
* Fixed the printing of type aliases in diagnostics when they point to virtual interfaces
* Fixed type compatibility checking for virtual interfaces
* Fixed issues with parsing let declarations
* Fixed a bug where predefined integer types that had a signed qualifier added would no longer be treated as a predefined type
* Fixed interconnect net parsing
* Fixes for covergroup parsing
* Fixed a bug related to assigning lookup indices to generate blocks
* Correctly enforce rules about the contents of deferred assertion action blocks
* Correctly disallow system functions with output arguments from being used in invalid contexts
* Fixed the elaboration system tasks to correctly check for constant evaluation errors


## [v0.7] - 2021-04-02
### Highlights
slang now supports enough features to elaborate UVM tests.

### Language Support
* Finished support for upward name lookup
* Support for `$` in queue expressions
* Max bound constraints for queues are now enforced at compile time in constant expressions
* Support for the %l and %v format specifiers
* Support for the parameterized `std::mailbox` class (the dynamic unparameterized form is not yet supported)
* Partial support for virtual interface variables and expressions
* Finished implementing rules for procedural continuous assignments
* The preprocessor now supports concatenating together block comments at macro expansion time, which allows code like this to work:
```SystemVerilog
`define FFSR(__q, __d, __reset_value, __clk, __reset_clk) \
  `ifndef FOOBAR                                          \
  /``* synopsys sync_set_reset `"__reset_clk`" *``/       \
    `endif                                                \
  always_ff @(posedge (__clk)) begin                      \
    __q <= (__reset_clk) ? (__reset_value) : (__d);       \
  end
module m;
  logic q, d, clk, rst;
  `FFSR(q, d, 0, clk, rst)
endmodule
```
* Support for the stochastic analysis system tasks and functions
* Support for the probabilistic distribution system functions
* Support for the $sdf_annotate system task
* Partial support for defparams (does not yet support instance arrays or specific rules about interfaces)
* Support for specparams
* Support for user-defined primitives and instances
* Added parsing support for specify blocks, path declarations, and system timing checks
* Finished support for built-in gate primitives, including type checking of ports and delay expressions
* Finished implementing rules about which kinds of statements and expressions are allowed in function bodies
* Finished implementing rules about which kinds of expressions can reference automatic variables
* Support for null non-ansi module ports
* Finished support for type reference expressions

### General Features
* Added a `--lint-only` flag that does not try to find top-level modules and skips errors related to unknown module instantiations
* Added -Wformat-multibit-strength as a pedantic warning when using %v with multibit nets
* Added -Wenum-range when enum element ranges are not integer literals (as opposed to some constant expression instead)

### Fixes
* `randc` variables are now correctly disallowed in soft constraints
* static constraint blocks are allowed to access instance members
* Fixed detection of whether colors are supported in the calling terminal from the driver
* Reals and strings are now correctly converted to integers when passed as integer display format arguments
* Various rules for continuous assignment lvalues are now correctly enforced
* Delay values specified in continuous assignments are now checked for correctness
* Fixed parsing of function-like macros that have escaped names
* Fixed a bug that allowed multiple unary prefix operators to be placed next to each other in an expression
* Fixed an overly restrictive check on literals that are allowed in enum initializers
* Correctly disallow return statements in fork-join blocks
* Fixed a bug that incorrectly propagated signedness to the rhs of assignment operators
* Fixed a bug that failed to slice connections to output ports across instance arrays
* `ref` arguments are now correctly disallowed in static subroutines
* Fixed expression lookup locations for non-ansi ports that have split I/O declarations and initializer expressions
* Allow real-to-integer conversions by default in repeat statements, $readmem and $writemem tasks
* Fixed a bug that normalized away negative packed array bounds
* Correctly disallow items in generate blocks based on the parent definition kind
* Correctly disallow instances of modules, interfaces, and programs based on the context in which they are instantiated
* Fixed overly permissive parsing rules for package headers
* Correctly allow non-blocking assignments to class properties
* Correctly disallow net initializers in packages
* Fixed default lifetime determination for packages and procedural blocks


## [v0.6] - 2021-01-10
### Highlights
Many large open source SystemVerilog codebases can now be fully elaborated by slang, such as the [black-parrot](https://github.com/black-parrot/black-parrot) project.

### Language Support
* Partial support for `bind` directives
* Support for modports, including enforcing all connection and port access rules
* Full support for DPI import and export directives (except for open array arguments)
* Support for the $assertcontrol family of system tasks
* Support for `iff` conditional event controls
* Support for `wait` statements
* Support for procedural assign / deassign / force / release statements
* Support for intra-assignment repeat event controls
* Implemented remaining support and rules for nets, net types, net delays, and user-defined net types
* Support for `ref` arguments
* Support for all built-in methods on associative arrays
* Support for the built-in `std` package
* Support for the std::process class
* Support for the std::semaphore class
* Enforce all rules around optional parenthesis when invoking subroutines
* Support for `with` array iterator expressions, including in constant expressions
* Added the sum, product, sort, rsort, reverse, shuffle, min, max, unique, unique_index built-in array methods
* Added the find, find_index, find_first, find_first_index, find_last, find_last_index built-in array methods
* Support for `rand` and `randc` class properties
* Added the randomize, pre_randomize, post_randomize, srandom, get_randstate, set_randstate built-in class methods
* Added the $urandom_range system function
* Added the rand_mode and constraint_mode built-in methods on classes and properties
* Full support for class constraint declarations and constraint blocks, including all class qualifiers and name lookup rules
* Full support for inline constraint blocks via `with` expressions on `randomize` calls, including `local::` name lookup
* Support for left justifying integers when formatting with $sformatf

### General Features
* Added a -G command line option which can override top-level module parameter values
* Added a --ast-json-scope option which controls which scopes are dumped to JSON
* Added -Wwidth-expand and -Wwidth-trunc (both off by default) which warn about implicit integral conversions that change size
* Added -Wimplicit-conv (on by default) which warns about implicit conversions between different structs / unions / enums
* Did a cleanup pass on warning text and grouping into categories. The default set of warnings should now consist only of warnings that have a very high likelihood of being a real problem. The -Wextra group is recommended but not enabled by default. -Wconversion is a new group that includes all implicit conversion-related warnings.
* Added a --ignore-unknown-modules flag which suppresses errors for instantiations of unknown modules
* The driver tool now prints errors to stderr instead of stdout
* Added --libdir and --libext flags to allow automatically searching for files to include in the build when encountering unknown modules
* Added a -v flag to include source files that are treated as "libraries", meaning modules in them are not automatically instantiated

### Fixes
* Fixed many issues related to spurious semantic errors reported inside uninstantiated modules
* Fixed traversal of statement bodies via the ASTVisitor helper class
* Fixed incorrect errors reported for non-ANSI ports with separate I/O and type declarations
* Fixed many issues related to method prototype declarations
* Unpacked arrays now correctly support up to 2^31 elements
* Implicitly typed parameters that are assigned string literals are themselves treated as string literals in other expressions
* Fixed accidental truncation of bits that was occurring when connecting array ports across interface instance array instantiations
* Fixed type checking for compound assignment operators
* Fixed lookup of class names in packages
* Fixed many issues with class inheritance
* Fixed crash when visiting generic class specializations leads to more specializations being created
* Fixed merging of port types across separate I/O and type declarations, including in subroutine bodies
* Fixed `foreach` loops to work with strings and predefined integer types
* Fixed `foreach` loops over class properties
* Don't report an error when `void` casting a system subroutine that can be both a task and a function
* Fixed a check for variable initializers that reference themselves in their own declaration
* Fixed lookup of subroutines when invoking them without parenthesis
* Port connections were missing in AST JSON output
* Fixed lookup of event objects in various statements
* Fixed visibility checks for members of generic classes
* Trailing '%' symbols in format strings are now a warning instead of an error


## [v0.5] - 2020-10-26
### Highlights
This release contains full elaboration support for classes, including generic classes, virtual classes, and interface classes.

### Language Support
* Added full support for classes and all related features
* Added support for bitstream casting (thanks to @thingkingland )
* Added support for streaming operator expressions (thanks to @thingkingland )
* The parser now enforces language rules about which kinds of members are allowed in certain scopes
* Added support for elaboration system tasks ($warning, $error, etc)
* Added support for the $cast system task
* Added support for chandles
* Added support for events and event trigger statements
* Added support for the wait_order statement
* Finished remaining string and string-literal expressions and conversions

### General Features
* Added -Wunused-def (off by default) which warns about unused module/interface/program definitions
* Added -Wno-top which warns if no top-level modules are found in a design
* Added -Wtask-ignored for system tasks that get skipped during constant evaluation
* Added -Wunsized-concat which warns for unsized integers used in concatenations
* Added a --top option which can be used to manually specify the top-level modules in a design
* The slang driver now reports the discovered top-level modules when elaborating unless --quiet is passed

### Fixes
* slang will no longer try to automatically instantiate unused modules that have interface ports
* Cleaned up type checking that is performed in uninstantiated modules
* Fixed the build to work for macOS (thanks to @thingkingland )
* Fixed corner cases for assignment of unpacked arrays (thanks to @thingkingland )
* Fixed a bug that prevented empty port connections from working correctly
* Fixed a bug that prevented empty parameter assignments from working correctly
* Fixed bugs related to constant evaluation involving mixed signedness of expressions (thanks to @thingkingland )
* Fixed constant evaluation of shift operators with negative or unknown amounts (thanks to @thingkingland )
* Fixed detection of whether statements are in a loop when those statements are in a nested level of block hierarchy
* Fixed a preprocessor bug related to macro concatenation


## [v0.4] - 2020-08-16
### Highlights
This release contains a lot of internal refactoring and cleanup, with the goals of correctly handling all corner cases as well as dramatically speeding up compilation time -- some projects and workloads may see up to a 10x speedup.

### Language Support
* Support for intra-assignment timing controls
* Full support for dynamic arrays in type checking and constant expressions
* Full support for associative arrays in type checking and constant expressions
* Partial support for queues in type checking and constant expressions (still missing expressions involving the '$' magic value)
* Added $dimensions and $unpacked_dimensions system functions
* Added $printtimescale, $timeformat, and $system functions
* Added $ferror, $fgets, $fscanf, $sscanf, and $fread system functions
* Support for disable statements
* Support for unpacked array concatenations
* Support for min:typ:max expressions
* Support for disable-fork and wait-fork statements
* String literals can now correctly be implicitly assigned to unpacked arrays of bytes (thanks to @thingkingland )

### General Features
* Reworked how definitions and instances are represented, both to make the code clearer as well as to allow caching of identical instances.
* Timing controls are now included in AST->JSON serialization (thanks to @Kuree ).
* Added initial support for generating simulation code for designs using LLVM. There's enough support here to simulate a basic "Hello World" example but not much else.
* To facilitate code generation, a mid-level IR representation was added to sit between the AST and LLVM. In the future this could grow to be useful to other consumers as well.
* Went through and removed experimental code analysis services from the repository and ported the CI build to GitHub actions, fixing the automated release and deployment pipeline in the process.
* Split slang into several component libraries to make it easier to link in only subsets of functionality.
* Added a bunch more API reference documentation.
* The remaining 3rd party dependencies have been vendored into the repo under the external/ folder. The conan package manager has been removed from the build process.

### Fixes
* Fixed a bug where stringifying certain integer literals could produce garbage results.
* Improved parser error recovery in more scenarios.
* Fixed several crashes found by fuzz testing.
* Empty concatenations now correctly report an error.
* Fixed a faulty error reported when range-selecting a single bit from a big-endian vector.
* Fixed the type that is inferred for implicitly typed parameters.
* Rewrote lvalue handling in constant expressions to fix several corner cases.
* Fixed a crash in the preprocessor involving a rare case of macro replacing a token that then becomes another macro.
* Fixed parsing of cycle delays.
* Fixed ANSI color output on Windows terminals.
* Fixed variable lifetimes of task arguments.
* Packed dimensions on enum declarations were previously being ignored.
* Added additional error checking for various array creation rules.
* Fixed an infinite loop in the parser caused by unsupported statements (thanks to @thingkingland ).
* Fixed a bunch of issues with parsing new expressions.
* Fixed a bunch of issues with parsing clocking blocks.
* The error reported for non-standard character escape codes has been downgraded to a warning.


## [v0.3] - 2020-03-24
### Highlights
As of this release the preprocessor is 100% complete. This does not mean bug free (though I hope so!) but rather that all known features are finished, all known bugs are fixed, and there is 100% coverage in unit tests.

### Language Support
* Initial support for gate instantiations in the parser and AST
* Tightened a bunch of parser rules for things like variable modifiers
* Support parsing strength and delay modifiers in continuous assignments
* Support creating implicit nets in all places allowed by the LRM
* Full support for pragma directives in the preprocessor
* $typename should now return the correct result for all types, as mandated by the LRM
* Support for the type() operator in all places type references are allowed
* Support for slicing packed and unpacked arrays across module array instantiations
* Implement all rules related to variable lifetimes (static vs automatic)
* Correctly prevent assignments to constants, nonblocking assignments to automatic variables
* Support const'() casts
* Support time literals, including all of the scaling and rounding rules

### General Features
* Lots of work was done on the documentation, CI builds, and the website. Check it out!
* I removed most dependencies on 3rd party libraries that didn't do exactly what I wanted. This slims down the dependency tree and improved performance.
* A bunch of improvements were made to the AST->JSON serialization (thanks @Kuree )
* Printing of types in diagnostics was improved
* Added a general system for correcting typos. For example:
```SystemVerilog
module m;
    int someInt;
    int foo = someIn;
endmodule
```
```
source:3:15: error: use of undeclared identifier 'someIn'; did you mean 'someInt'?
    int foo = someIn;
              ^~~~~~
source:2:9: note: declared here
    int someInt;
        ^
```

### Fixes
* Lots of fixes to error recovery and error reporting in various cases
* Struct members that required looking up type names was previously broken and has now been fixed
* Fixed the check applied to enum initializers with unknown bits for 2-state base types
* Port connections were previously not being type checked; that has been fixed
* Fixed the result type of unary bitwise-not expressions


## [v0.2] - 2020-01-20
This release fills in a bunch of missing holes and corner cases and cleans up a bunch of bugs. The first beginnings of a more structured release process and documentation system are in place.

This is the first release as of which feature support is tracked in the documentation.


## [v0.1] - 2019-12-02
This is the first release of slang that is somewhat useful. The library supports lexing, preprocessing, parsing, type checking, and elaboration for a good portion of the language. The slang tool can be run on medium to large codebases and print out useful diagnostics.

There's still plenty of work to do but it seemed like a good idea to take a checkpoint.
