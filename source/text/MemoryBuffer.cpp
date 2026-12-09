//------------------------------------------------------------------------------
//! @file MemoryBuffer.cpp
//! @brief Memory-mapped and in-memory buffer representation for FileManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/text/MemoryBuffer.h"

#include <cstring>
#include <expected.hpp>
#include <filesystem>
#include <memory>
#include <string_view>
#include <system_error>

#include "slang/util/OS.h"
#include "slang/util/SmallVector.h"
#include "slang/util/Util.h"

namespace slang {

MemoryBuffer::~MemoryBuffer() {
    if (data) {
        if (isVirtual) {
            // In-memory virtual buffers were allocated via `new char[]`.
            delete[] data;
        }
        else {
            // Physical file buffers were allocated via OS::mapFile; release via
            // OS::freeMappedBuffer.
            OS::freeMappedBuffer(data, allocSize, isFileMapped);
        }
    }
}

MemoryBuffer::MemoryBuffer(MemoryBuffer&& other) noexcept :
    data(other.data), size(other.size), allocSize(other.allocSize), isVirtual(other.isVirtual),
    isFileMapped(other.isFileMapped) {
    other.data = nullptr;
    other.size = 0;
    other.allocSize = 0;
    other.isFileMapped = false;
}

MemoryBuffer& MemoryBuffer::operator=(MemoryBuffer&& other) noexcept {
    if (this != &other) {
        if (data) {
            if (isVirtual) {
                delete[] data;
            }
            else {
                OS::freeMappedBuffer(data, allocSize, isFileMapped);
            }
        }
        data = other.data;
        size = other.size;
        allocSize = other.allocSize;
        isVirtual = other.isVirtual;
        isFileMapped = other.isFileMapped;

        other.data = nullptr;
        other.size = 0;
        other.allocSize = 0;
        other.isFileMapped = false;
    }
    return *this;
}

void MemoryBuffer::evictPhysicalPages() const {
    // Reclaims physical RAM pages backing file-mapped POSIX buffers via
    // OS::reclaimPhysicalPages (madvise MADV_DONTNEED), preserving virtual
    // addresses so live string_view slices re-fault transparently from disk.
    if (data && allocSize > 0 && !isVirtual) {
        OS::reclaimPhysicalPages(data, allocSize, isFileMapped);
    }
}

nonstd::expected<std::unique_ptr<MemoryBuffer>, std::error_code> MemoryBuffer::mapFile(
    const std::filesystem::path& path, bool isVolatile) {
    const char* address = nullptr;
    size_t size = 0;
    size_t allocSize = 0;
    bool isFileMapped = false;

    // Single OS-level file opening / mapping or fallback read invocation.
    auto ec = OS::mapFile(path, address, size, allocSize, isFileMapped, isVolatile);
    if (ec)
        return nonstd::make_unexpected(ec);

    return std::unique_ptr<MemoryBuffer>(
        new MemoryBuffer(address, size, allocSize, /* isVirtual */ false, isFileMapped));
}

std::unique_ptr<MemoryBuffer> MemoryBuffer::createVirtual(SmallVector<char>&& text) {
    // Normalize an optional caller-supplied trailing null byte so `size` counts
    // only content bytes and `data[size]` is the single mandatory `'\0'`.
    size_t sz = (!text.empty() && text.back() == '\0') ? text.size() - 1 : text.size();
    size_t allocSz = sz + 1;

    // Allocate heap buffer with an extra byte for mandatory null-termination
    // required by the lexer.
    char* buf = new char[allocSz];
    if (sz > 0) {
        std::memcpy(buf, text.data(), sz);
    }
    buf[sz] = '\0';
    return std::unique_ptr<MemoryBuffer>(new MemoryBuffer(buf, sz, allocSz, /* isVirtual */ true));
}

std::unique_ptr<MemoryBuffer> MemoryBuffer::createVirtual(std::string_view text) {
    size_t sz = text.size();
    size_t allocSz = sz + 1;

    // Allocate heap buffer with an extra byte for mandatory null-termination
    // required by the lexer.
    char* buf = new char[allocSz];
    if (sz > 0) {
        std::memcpy(buf, text.data(), sz);
    }
    buf[sz] = '\0';
    return std::unique_ptr<MemoryBuffer>(new MemoryBuffer(buf, sz, allocSz, /* isVirtual */ true));
}

} // namespace slang
