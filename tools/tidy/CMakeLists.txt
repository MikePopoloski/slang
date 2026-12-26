# ~~~
# SPDX-FileCopyrightText: Michael Popoloski
# SPDX-License-Identifier: MIT
# ~~~

add_library(
  slang_tidy_obj_lib OBJECT
  src/TidyConfig.cpp
  src/TidyConfigParser.cpp
  src/LegacyTidyConfigParser.cpp
  src/ASTHelperVisitors.cpp
  src/synthesis/OnlyAssignedOnReset.cpp
  src/synthesis/RegisterHasNoReset.cpp
  src/style/EnforcePortPrefix.cpp
  src/style/EnforcePortSuffix.cpp
  src/synthesis/NoLatchesOnDesign.cpp
  src/style/NoOldAlwaysSyntax.cpp
  src/style/AlwaysCombNonBlocking.cpp
  src/style/AlwaysFFBlocking.cpp
  src/style/EnforceModuleInstantiationPrefix.cpp
  src/style/OnlyANSIPortDecl.cpp
  src/synthesis/XilinxDoNotCareValues.cpp
  src/synthesis/CastSignedIndex.cpp
  src/style/NoDotStarInPortConnection.cpp
  src/style/NoImplicitPortNameInPortConnection.cpp
  src/style/AlwaysCombNamed.cpp
  src/style/GenerateNamed.cpp
  src/style/NoDotVarInPortConnection.cpp
  src/style/NoLegacyGenerate.cpp
  src/synthesis/AlwaysFFAssignmentOutsideConditional.cpp
  src/synthesis/UnusedSensitiveSignal.cpp
  src/synthesis/UndrivenRange.cpp
  src/synthesis/LoopBeforeResetCheck.cpp
  src/style/NoCaseX.cpp
  src/style/NoDefParam.cpp
  src/style/TypedefEnums.cpp
  src/style/TypedefStructUnion.cpp
  src/style/CovergroupName.cpp
  src/style/CoverpointName.cpp
  src/style/CrossName.cpp
  src/style/EnumName.cpp
  src/style/StructName.cpp
  src/style/UnionName.cpp
  src/style/TypedefName.cpp
  src/synthesis/StructFieldsInSameProcess.cpp
  src/assertion/ConcurrentAssertHasFailAction.cpp
  src/assertion/RoseFellOnMultiBitExpression.cpp
  src/assertion/UnboundedDelayInConsequent.cpp
  src/constraint/ConditionalOperatorPrecedence.cpp
  src/uvm/UserClassDerivesFromUVMBase.cpp
  src/constraint/ArraySumOverflow.cpp
  src/constraint/RandDynamicArrayHasSizeConstraint.cpp
  src/constraint/NoRandomSystemFunctionInConstraint.cpp
  src/constraint/DistItemsOverlap.cpp
  src/constraint/NoVoidCastOfRandomize.cpp
  src/dpi/DpiCallInClockedBlock.cpp
  src/coverage/CovergroupNotConstructed.cpp
  src/dpi/DpiFourStateToTwoStateArg.cpp
  src/dpi/NoFourStateDpiArgs.cpp
  src/dpi/NoFourStateDpiReturn.cpp
  src/constraint/NoRandomizeInConstructor.cpp
  src/coverage/CovergroupNeverSampled.cpp)

target_include_directories(slang_tidy_obj_lib PUBLIC include)
target_link_libraries(slang_tidy_obj_lib PUBLIC slang::slang fmt::fmt)
target_link_libraries(slang_tidy_obj_lib PRIVATE ${tomlplusplus_target})

add_executable(slang_tidy src/tidy.cpp)
add_executable(slang::tidy ALIAS slang_tidy)

target_link_libraries(slang_tidy PRIVATE slang_tidy_obj_lib)
set_target_properties(slang_tidy PROPERTIES OUTPUT_NAME "slang-tidy")

if(CMAKE_SYSTEM_NAME MATCHES "Windows")
  target_sources(slang_tidy
                 PRIVATE ${PROJECT_SOURCE_DIR}/scripts/win32.manifest)
endif()

if(SLANG_INCLUDE_INSTALL)
  install(TARGETS slang_tidy RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
endif()

if(SLANG_INCLUDE_TESTS)
  add_subdirectory(tests)
endif()
