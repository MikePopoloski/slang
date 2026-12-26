# ~~~
# SPDX-FileCopyrightText: Michael Popoloski
# SPDX-License-Identifier: MIT
# ~~~

add_executable(
  tidy_unittests
  ../../../tests/unittests/main.cpp
  ../../../tests/unittests/Test.cpp
  TidyConfigParserTest.cpp
  LegacyTidyConfigParserTest.cpp
  OnlyAssignedOnResetTest.cpp
  RegisterHasNoResetTest.cpp
  NoLatchesOnDesignTest.cpp
  EnforcePortPrefixTest.cpp
  EnforcePortSuffixTest.cpp
  NoOldAlwaysSyntaxTest.cpp
  AlwaysCombNonBlockingTest.cpp
  AlwaysFFBlockingTest.cpp
  EnforceModuleInstantiationTest.cpp
  OnlyANSIPortDecl.cpp
  XilinxDoNotCareValuesTest.cpp
  CastSignedIndexTest.cpp
  NoDotStarInPortConnectionTest.cpp
  NoImplicitPortNameInPortConnectionTest.cpp
  AlwaysCombNamedTest.cpp
  GenerateNamedTest.cpp
  NoDotVarInPortConnectionTest.cpp
  NoLegacyGenerateTest.cpp
  AlwaysFFAssignmentOutsideConditionalTest.cpp
  UnusedSensitiveSignalTest.cpp
  PrintConfigTest.cpp
  UndrivenRangeTest.cpp
  LoopBeforeResetCheckTest.cpp
  NoCaseXTest.cpp
  NoDefParamTest.cpp
  TypedefEnumsTest.cpp
  TypedefStructUnionTest.cpp
  CoverageNameTest.cpp
  EnumNameTest.cpp
  StructNameTest.cpp
  UnionNameTest.cpp
  TypedefNameTest.cpp
  StructFieldsInSameProcessTest.cpp
  ConcurrentAssertHasFailActionTest.cpp
  RoseFellOnMultiBitExpressionTest.cpp
  UnboundedDelayInConsequentTest.cpp
  ConditionalOperatorPrecedenceTest.cpp
  UserClassDerivesFromUVMBaseTest.cpp
  ArraySumOverflowTest.cpp
  RandDynamicArrayHasSizeConstraintTest.cpp
  NoRandomSystemFunctionInConstraintTest.cpp
  DistItemsOverlapTest.cpp
  NoVoidCastOfRandomizeTest.cpp
  DpiCallInClockedBlockTest.cpp
  CovergroupNotConstructedTest.cpp
  DpiFourStateToTwoStateArgTest.cpp
  NoFourStateDpiArgsTest.cpp
  NoFourStateDpiReturnTest.cpp
  NoRandomizeInConstructorTest.cpp
  CovergroupNeverSampledTest.cpp)

target_link_libraries(tidy_unittests PRIVATE Catch2::Catch2 slang_tidy_obj_lib)
target_compile_definitions(tidy_unittests PRIVATE UNITTESTS)
target_include_directories(tidy_unittests PRIVATE ../../../tests/unittests)

target_compile_definitions(tidy_unittests
                           PRIVATE "TEST_DATA_DIR=\"${TEST_DATA_DEST}/\"")

add_test(NAME tidy_unittests COMMAND tidy_unittests)

if(CMAKE_SYSTEM_NAME MATCHES "Windows")
  target_sources(tidy_unittests
                 PRIVATE ${PROJECT_SOURCE_DIR}/scripts/win32.manifest)
endif()
