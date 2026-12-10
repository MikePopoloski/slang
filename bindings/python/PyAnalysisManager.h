//------------------------------------------------------------------------------
//! @file PyAnalysisManager.h
//! @brief Python representation of an analysis manager
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <memory>
#include <nanobind/nanobind.h>
#include <vector>

#include "slang/analysis/AnalysisManager.h"
#include "slang/analysis/AnalysisOptions.h"

/// The Python wrapper for an AnalysisManager, which also holds any registered
/// listeners so that the garbage collector can see them. This is declared in a
/// header so that other extension modules can accept one as an argument.
struct PyAnalysisManager {
    std::unique_ptr<slang::analysis::AnalysisManager> manager;
    std::vector<nanobind::object> listeners;

    explicit PyAnalysisManager(slang::analysis::AnalysisOptions options) :
        manager(std::make_unique<slang::analysis::AnalysisManager>(std::move(options))) {}

    explicit PyAnalysisManager(std::unique_ptr<slang::analysis::AnalysisManager> manager) :
        manager(std::move(manager)) {}
};
