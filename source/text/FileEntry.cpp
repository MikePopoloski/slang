//------------------------------------------------------------------------------
//! @file FileEntry.cpp
//! @brief File entry representations for FileManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/text/FileEntry.h"

#include <atomic>

namespace slang {

FileEntry::FileEntry(UniqueID uniqueId, std::filesystem::file_time_type modTime, size_t fileSize,
                     const DirectoryEntry* dir) :
    uniqueId(uniqueId), modTime(modTime), fileSize(fileSize), dir(dir) {
}

std::string_view FileEntry::getRealPath() const {
    const char* ptr = realPath.load(std::memory_order_acquire);
    return ptr ? std::string_view(ptr) : std::string_view();
}

const char* FileEntry::getBuffer() const {
    ContentCache* cache = getContentCache();
    return (cache && cache->buffer) ? cache->buffer->getBufferStart() : nullptr;
}

size_t FileEntry::getSize() const {
    ContentCache* cache = getContentCache();
    return (cache && cache->buffer) ? cache->buffer->getBufferSize() : fileSize;
}

std::string_view FileEntry::getBufferView() const {
    ContentCache* cache = getContentCache();
    return cache ? cache->getBufferView() : std::string_view();
}

std::string_view FileEntry::getBufferViewWithNull() const {
    ContentCache* cache = getContentCache();
    return cache ? cache->getBufferViewWithNull() : std::string_view();
}

bool FileEntry::isOpen() const {
    ContentCache* cache = getContentCache();
    return cache != nullptr && cache->buffer != nullptr;
}

std::string_view FileEntryRef::getRealPath() const {
    return entry ? entry->getRealPath() : std::string_view();
}

const char* FileEntryRef::getBuffer() const {
    return entry ? entry->getBuffer() : nullptr;
}

size_t FileEntryRef::getSize() const {
    return entry ? entry->getSize() : 0;
}

std::string_view FileEntryRef::getBufferView() const {
    return entry ? entry->getBufferView() : std::string_view();
}

std::string_view FileEntryRef::getBufferViewWithNull() const {
    return entry ? entry->getBufferViewWithNull() : std::string_view();
}

bool FileEntryRef::isVirtualFile() const {
    return entry ? entry->isVirtualFile() : false;
}

bool FileEntryRef::isOpen() const {
    return entry ? entry->isOpen() : false;
}

} // namespace slang
