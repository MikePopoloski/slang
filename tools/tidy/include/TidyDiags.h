//------------------------------------------------------------------------------
//! @file TidyDiags.h
//! @brief Generated diagnostic enums for the Tidy subsystem
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "slang/diagnostics/Diagnostics.h"

namespace slang::diag {

inline constexpr DiagCode OnlyAssignedOnReset(DiagSubsystem::Tidy, 0);
inline constexpr DiagCode RegisterNotAssignedOnReset(DiagSubsystem::Tidy, 1);
inline constexpr DiagCode EnforcePortSuffix(DiagSubsystem::Tidy, 2);
inline constexpr DiagCode NoLatchesOnDesign(DiagSubsystem::Tidy, 3);
inline constexpr DiagCode NoOldAlwaysSyntax(DiagSubsystem::Tidy, 4);
inline constexpr DiagCode AlwaysCombNonBlocking(DiagSubsystem::Tidy, 5);
inline constexpr DiagCode AlwaysFFBlocking(DiagSubsystem::Tidy, 6);
inline constexpr DiagCode EnforceModuleInstantiationPrefix(DiagSubsystem::Tidy, 7);
inline constexpr DiagCode OnlyANSIPortDecl(DiagSubsystem::Tidy, 8);
inline constexpr DiagCode XilinxDoNotCareValues(DiagSubsystem::Tidy, 9);
inline constexpr DiagCode CastSignedIndex(DiagSubsystem::Tidy, 10);
inline constexpr DiagCode NoDotStarInPortConnection(DiagSubsystem::Tidy, 11);
inline constexpr DiagCode NoImplicitPortNameInPortConnection(DiagSubsystem::Tidy, 12);
inline constexpr DiagCode AlwaysCombBlockNamed(DiagSubsystem::Tidy, 13);
inline constexpr DiagCode GenerateNamed(DiagSubsystem::Tidy, 14);
inline constexpr DiagCode NoDotVarInPortConnection(DiagSubsystem::Tidy, 15);
inline constexpr DiagCode NoLegacyGenerate(DiagSubsystem::Tidy, 16);
inline constexpr DiagCode AlwaysFFAssignmentOutsideConditional(DiagSubsystem::Tidy, 17);
inline constexpr DiagCode UnusedSensitiveSignal(DiagSubsystem::Tidy, 18);
inline constexpr DiagCode EnforcePortPrefix(DiagSubsystem::Tidy, 19);
inline constexpr DiagCode UndrivenRange(DiagSubsystem::Tidy, 20);
inline constexpr DiagCode LoopBeforeResetCheck(DiagSubsystem::Tidy, 21);
inline constexpr DiagCode NoCaseX(DiagSubsystem::Tidy, 22);
inline constexpr DiagCode NoDefParam(DiagSubsystem::Tidy, 23);
inline constexpr DiagCode TypedefEnums(DiagSubsystem::Tidy, 24);
inline constexpr DiagCode TypedefStructUnion(DiagSubsystem::Tidy, 25);
inline constexpr DiagCode CovergroupName(DiagSubsystem::Tidy, 26);
inline constexpr DiagCode CoverpointName(DiagSubsystem::Tidy, 27);
inline constexpr DiagCode CrossName(DiagSubsystem::Tidy, 28);
inline constexpr DiagCode EnumName(DiagSubsystem::Tidy, 29);
inline constexpr DiagCode StructName(DiagSubsystem::Tidy, 30);
inline constexpr DiagCode UnionName(DiagSubsystem::Tidy, 31);
inline constexpr DiagCode TypedefName(DiagSubsystem::Tidy, 32);
inline constexpr DiagCode StructFieldsInSameProcess(DiagSubsystem::Tidy, 33);
inline constexpr DiagCode ConcurrentAssertHasFailAction(DiagSubsystem::Tidy, 34);
inline constexpr DiagCode ConditionalOperatorPrecedence(DiagSubsystem::Tidy, 35);
inline constexpr DiagCode UserClassDerivesFromUVMBase(DiagSubsystem::Tidy, 36);
inline constexpr DiagCode ArraySumOverflow(DiagSubsystem::Tidy, 37);
inline constexpr DiagCode RandDynamicArrayHasSizeConstraint(DiagSubsystem::Tidy, 38);
inline constexpr DiagCode NoRandomSystemFunctionInConstraint(DiagSubsystem::Tidy, 39);
inline constexpr DiagCode DistItemsOverlap(DiagSubsystem::Tidy, 40);
inline constexpr DiagCode NoVoidCastOfRandomize(DiagSubsystem::Tidy, 41);
inline constexpr DiagCode NoFourStateDpiArgs(DiagSubsystem::Tidy, 42);
inline constexpr DiagCode NoFourStateDpiReturn(DiagSubsystem::Tidy, 43);
inline constexpr DiagCode RoseFellOnMultiBitExpression(DiagSubsystem::Tidy, 44);
inline constexpr DiagCode UnboundedDelayInConsequent(DiagSubsystem::Tidy, 49);
inline constexpr DiagCode DpiCallInClockedBlock(DiagSubsystem::Tidy, 45);
inline constexpr DiagCode CovergroupNotConstructed(DiagSubsystem::Tidy, 46);
inline constexpr DiagCode DpiFourStateToTwoStateArg(DiagSubsystem::Tidy, 47);
inline constexpr DiagCode NoRandomizeInConstructor(DiagSubsystem::Tidy, 48);
inline constexpr DiagCode CovergroupNeverSampled(DiagSubsystem::Tidy, 50);

} // namespace slang::diag
