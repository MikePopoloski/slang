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
#include "slang/util/ScopeGuard.h"
#include "slang/util/Util.h"

namespace slang {

MemoryBuffer::~MemoryBuffer() {
    // MemoryBuffer is neither default-constructible nor movable, and `data` is
    // non-null for the object's entire lifetime.
    if (isVirtual) {
        // In-memory virtual buffers were allocated via `new char[]`.
        delete[] data.get();
    }
    else {
        // Physical file buffers were allocated via OS::mapFile; release via
        // OS::freeMappedBuffer.
        OS::freeMappedBuffer(data.get(), allocSize, isFileMapped);
    }
}

void MemoryBuffer::evictPhysicalPages() const {
    // Reclaims physical RAM pages backing file-mapped POSIX buffers via
    // OS::reclaimPhysicalPages (madvise MADV_DONTNEED), preserving virtual
    // addresses so live string_view slices re-fault transparently from disk.
    if (isFileMapped) {
        // File-mapped buffers are always non-virtual and backed by a non-empty OS mapping.
        SLANG_ASSERT(allocSize > 0 && !isVirtual);
        OS::reclaimPhysicalPages(data.get(), allocSize, true);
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

    // Release the OS mapping or heap buffer if allocating the MemoryBuffer wrapper throws.
    ScopeGuard guard([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });
    auto mb = std::unique_ptr<MemoryBuffer>(
        new MemoryBuffer(address, size, allocSize, /* isVirtual */ false, isFileMapped));
    guard.release();
    return mb;
}

std::unique_ptr<MemoryBuffer> MemoryBuffer::createVirtual(std::string_view text) {
    // Strip a single trailing null byte if present so callers passing null-terminated
    // views (e.g. SourceManager::assignBuffer) never receive a double '\0'
    // (which would alter getBufferSize() and Lexer EOF/newline diagnostics).
    size_t sz = (!text.empty() && text.back() == '\0') ? text.size() - 1 : text.size();
    size_t allocSz = sz + 1;

    // Hold the backing buffer in unique_ptr until MemoryBuffer takes ownership so
    // allocation failure in `new MemoryBuffer(...)` cannot leak the buffer.
    // Direct `new char[]` avoids redundant zero-initialization before memcpy and
    // matches `delete[] data` in ~MemoryBuffer().
    std::unique_ptr<char[]> buf(new char[allocSz]);
    if (sz > 0) {
        std::memcpy(buf.get(), text.data(), sz);
    }
    buf[sz] = '\0';

    auto mb = std::unique_ptr<MemoryBuffer>(
        new MemoryBuffer(buf.get(), sz, allocSz, /* isVirtual */ true));
    buf.release();
    return mb;
}

} // namespace slang
