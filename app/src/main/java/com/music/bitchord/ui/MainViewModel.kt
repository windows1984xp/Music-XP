package com.music.bitchord.ui

import android.app.Application
import androidx.lifecycle.AndroidViewModel
import androidx.lifecycle.viewModelScope
import com.music.bitchord.R
import com.music.bitchord.data.LocalMediaRepository
import com.music.bitchord.data.lyrics.EmbeddedLyrics
import com.music.bitchord.data.lyrics.LyricLine
import com.music.bitchord.data.lyrics.toLrc
import com.music.bitchord.feature.lyricseditor.data.LocalLyricsManager
import kotlinx.coroutines.Dispatchers
import com.music.bitchord.data.settings.AppSettings
import com.music.bitchord.data.model.Account
import com.music.bitchord.data.model.AccountChannel
import com.music.bitchord.data.model.BrowseType
import com.music.bitchord.data.model.DetailPage
import com.music.bitchord.data.model.HomeShelf
import com.music.bitchord.data.model.LibraryPage
import com.music.bitchord.data.model.LibraryState
import com.music.bitchord.data.model.LikeStatus
import com.music.bitchord.data.model.MoodGenre
import com.music.bitchord.data.model.MoodGenreSection
import com.music.bitchord.data.model.PlaylistPrivacy
import com.music.bitchord.data.model.SearchFilter
import com.music.bitchord.data.model.SearchResult
import com.music.bitchord.data.model.ShelfItem
import com.music.bitchord.data.model.Song
import com.music.bitchord.data.model.SongMenu
import com.music.bitchord.data.model.SubscriptionState
import com.music.bitchord.data.model.UiState
import com.music.bitchord.data.model.UserPlaylist
import com.music.bitchord.data.settings.SearchHistory
import android.util.LruCache
import kotlinx.coroutines.FlowPreview
import kotlinx.coroutines.Job
import kotlinx.coroutines.async
import kotlinx.coroutines.coroutineScope
import kotlinx.coroutines.withTimeout
import kotlinx.coroutines.channels.BufferOverflow
import kotlinx.coroutines.flow.MutableSharedFlow
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.SharingStarted
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.collectLatest
import kotlinx.coroutines.flow.combine
import kotlinx.coroutines.flow.debounce
import kotlinx.coroutines.flow.drop
import kotlinx.coroutines.flow.stateIn
import kotlinx.coroutines.launch
import kotlinx.coroutines.sync.Semaphore
import kotlinx.coroutines.sync.withPermit
import java.util.concurrent.atomic.AtomicLong
import java.util.Locale

class MainViewModel(app: Application) : AndroidViewModel(app) {

    private val _query = MutableStateFlow("")
    val query: StateFlow<String> = _query.asStateFlow()

    private val _localSongs = MutableStateFlow<UiState<List<Song>>>(UiState.Loading)
    val localSongs: StateFlow<UiState<List<Song>>> = _localSongs.asStateFlow()

    private val _isRefreshingLocalMusic = MutableStateFlow(false)
    val isRefreshingLocalMusic: StateFlow<Boolean> = _isRefreshingLocalMusic.asStateFlow()

    /** Synced lyrics for whatever is playing; null while unknown or absent. */
    private val _lyrics = MutableStateFlow<List<LyricLine>?>(null)
    val lyrics: StateFlow<List<LyricLine>?> = _lyrics.asStateFlow()

    /** Which of the four databases [lyrics] came from, for the panel's credit. */
    private val _lyricsSource = MutableStateFlow<String?>(null)
    val lyricsSource: StateFlow<String?> = _lyricsSource.asStateFlow()

    /**
     * Whether the lookup for the current track has finished. [lyrics] alone
     * can't tell "still looking" apart from "looked, found nothing" — both
     * are null — and the player needs that distinction to show "Lyrics not
     * available" only once it actually means that.
     */
    private val _lyricsChecked = MutableStateFlow(false)
    val lyricsChecked: StateFlow<Boolean> = _lyricsChecked.asStateFlow()

    private var lyricsJob: Job? = null

    /**
     * What the loaded lyrics are for. Both the track *and* the settings that
     * chose them, so switching a source on or off re-runs the lookup rather
     * than leaving the last answer sitting on a player that would now find a
     * different one.
     */
    private var lyricsFor: Pair<String, Boolean>? = null
    private var lastSong: Song? = null

    /**
     * Called as the playing track changes; cheap no-op when already loaded.
     *
     * [localUri] is the file this track plays from when it is on the device,
     * and it is tried before the network: a downloaded track had its lyrics
     * fetched once already and written into its own file (see `LyricsTag`), so
     * asking the same servers again is a round trip to arrive at a string that
     * is on disk — and one that fails outright with the connection off, which
     * is what made a downloaded song show nothing offline.
     */
    fun loadLyrics(
        videoId: String,
        title: String,
        artist: String,
        durationMs: Long,
        album: String? = null,
        localUri: String? = null,
        song: Song? = null,
        force: Boolean = false,
    ) {
        lastSong = song ?: Song(
            videoId = videoId,
            title = title,
            artist = artist,
            thumbnailUrl = null,
            albumName = album,
            localUri = localUri,
        )
        val key = videoId to AppSettings.syncedLyrics.value
        if (!force && lyricsFor == key) return
        lyricsFor = key
        _lyrics.value = null
        _lyricsSource.value = null
        lyricsJob?.cancel()
        _lyricsChecked.value = false

        lyricsJob = viewModelScope.launch {
            // The file first, and without the duration gate below: a length is
            // only needed to *match* a track against a stranger's database, and
            // nothing is being matched here — these lyrics were written into
            // this exact file, for this exact recording.
            val targetUri = localUri ?: song?.localUri ?: song?.localPath ?: videoId.takeIf {
                it.startsWith("content://") || it.startsWith("file://") || it.startsWith("/")
            }
            if (targetUri != null) {
                EmbeddedLyrics.forUri(getApplication(), targetUri)?.let { embedded ->
                    _lyrics.value = embedded
                    // No source to name: what the file records is the lyrics,
                    // not which of the eight services they came from months ago.
                    _lyricsSource.value = null
                    _lyricsChecked.value = true
                    return@launch
                }
            }

            // No online lookup: only lyrics stored with the file or beside it.
            _lyricsChecked.value = true
        }
    }

    /**
     * Forces an immediate reload of lyrics for [song] (or the current playing track),
     * clearing the cache so newly embedded or edited lyrics appear immediately.
     */
    fun reloadLyrics(song: Song? = null) {
        val target = song ?: lastSong ?: return
        lyricsFor = null
        loadLyrics(
            videoId = target.videoId,
            title = target.title,
            artist = target.artist,
            durationMs = 0L,
            album = target.albumName,
            localUri = target.localUri,
            song = target,
            force = true,
        )
    }

    /**
     * Album / artist / playlist pages, as a stack — opening an artist from an
     * album page and pressing back returns to the album, not to search.
     */
    private val _detailStack = MutableStateFlow<List<DetailPage>>(emptyList())
    val detailStack: StateFlow<List<DetailPage>> = _detailStack.asStateFlow()


    init {
        loadLocalMusic()
        viewModelScope.launch {
            AppSettings.blacklistedFolders.drop(1).collect {
                loadLocalMusic()
            }
        }
        viewModelScope.launch {
            AppSettings.filterNonMusicAudio.drop(1).collect {
                loadLocalMusic()
                if (_detailStack.value.any { page -> page.browseId == "local:all" }) {
                    reloadLocalDetail("local:all")
                }
            }
        }
    }

    /** Tapping a tab should leave any pushed page behind. */
    fun clearDetail() {
        if (_detailStack.value.isNotEmpty()) _detailStack.value = emptyList()
    }

    /** Recent searches, kept on device. */
    val searchHistory: StateFlow<List<String>> = SearchHistory.recent

    /**
     * Commits the current query to the history. Called when the user acts on
     * what they found — submitting from the keyboard, or opening a result —
     * rather than on every keystroke, which would fill the list with the
     * prefixes typed on the way to the real query.
     */
    fun recordSearch() = SearchHistory.record(_query.value)

    fun removeSearch(term: String) = SearchHistory.remove(term)

    fun clearSearchHistory() = SearchHistory.clear()

    fun openLocalDetail(
        browseId: String,
        title: String,
        subtitle: String = "",
        thumbnailUrl: String? = null,
        type: BrowseType = BrowseType.OTHER,
        songs: List<Song>,
    ) {
        _detailStack.value += DetailPage(
            browseId = browseId,
            title = title,
            subtitle = subtitle,
            thumbnailUrl = thumbnailUrl,
            songs = UiState.Success(songs),
            type = type,
        )
    }

    fun openLocalAlbum(
        albumName: String,
        artist: String = "",
        thumbnailUrl: String? = null,
        songs: List<Song> = emptyList(),
    ) {
        val albumSongs = if (songs.isNotEmpty()) {
            songs
        } else {
            val allSongs = (_localSongs.value as? UiState.Success)?.data.orEmpty()
            allSongs.filter { it.albumName.equals(albumName, ignoreCase = true) }
        }
        _detailStack.value += DetailPage(
            browseId = "local:album:$albumName",
            title = albumName,
            subtitle = artist,
            thumbnailUrl = thumbnailUrl,
            songs = UiState.Success(albumSongs),
            type = BrowseType.ALBUM,
        )
    }

    fun openLocalArtist(
        artistName: String,
        thumbnailUrl: String? = null,
        songs: List<Song> = emptyList(),
    ) {
        val artistSongs = if (songs.isNotEmpty()) {
            songs
        } else {
            val allSongs = (_localSongs.value as? UiState.Success)?.data.orEmpty()
            allSongs.filter {
                com.music.bitchord.feature.artistimage.util.ArtistSplitter.matchesArtist(it.artist, artistName)
            }
        }
        _detailStack.value += DetailPage(
            browseId = "local:artist:$artistName",
            title = artistName,
            subtitle = "Artist",
            thumbnailUrl = thumbnailUrl,
            songs = UiState.Success(artistSongs),
            type = BrowseType.ARTIST,
        )
    }

    /** Opens a page for a folder, album or artist on this device. */
    fun openDetail(
        browseId: String,
        title: String,
        subtitle: String = "",
        thumbnailUrl: String? = null,
        type: BrowseType = BrowseType.OTHER,
    ) {
        val resolved = browseTypeOf(browseId, type)
        _detailStack.value += DetailPage(
            browseId = browseId,
            title = title,
            subtitle = subtitle,
            thumbnailUrl = thumbnailUrl,
            songs = UiState.Loading,
            type = resolved,
        )
        viewModelScope.launch {
            val context = getApplication<Application>()
            val all = (_localSongs.value as? UiState.Success)?.data
                ?: LocalMediaRepository.getLocalMusic(context)
            val state: UiState<List<Song>> = when {
                browseId == "local:all" -> {
                    if (!LocalMediaRepository.hasStoragePermission(context)) {
                        UiState.Error(text(R.string.storage_required_read))
                    } else if (all.isEmpty()) {
                        UiState.Error(text(R.string.no_local_audio_found))
                    } else {
                        UiState.Success(all)
                    }
                }
                resolved == BrowseType.ARTIST -> {
                    val artistName = title.ifBlank { browseId.removePrefix("local:artist:") }
                    val found = all.filter {
                        com.music.bitchord.feature.artistimage.util.ArtistSplitter.matchesArtist(it.artist, artistName)
                    }
                    if (found.isEmpty()) UiState.Error("No tracks found for this artist") else UiState.Success(found)
                }
                resolved == BrowseType.ALBUM -> {
                    val albumName = title.ifBlank { browseId.removePrefix("local:album:") }
                    val found = all.filter { it.albumName.equals(albumName, ignoreCase = true) }
                    if (found.isEmpty()) UiState.Error("No tracks found for this album") else UiState.Success(found)
                }
                else -> UiState.Error("Nothing to show here")
            }
            _detailStack.value = _detailStack.value.map {
                if (it.browseId == browseId && it.songs is UiState.Loading) it.copy(songs = state) else it
            }
        }
    }

    fun loadLocalMusic(isPullToRefresh: Boolean = false) {
        viewModelScope.launch {
            if (isPullToRefresh) {
                _isRefreshingLocalMusic.value = true
            } else if (_localSongs.value !is UiState.Success) {
                _localSongs.value = UiState.Loading
            }
            try {
                val context = getApplication<Application>()
                if (!LocalMediaRepository.hasStoragePermission(context)) {
                    _localSongs.value = UiState.Error(text(R.string.storage_required_read))
                } else {
                    val songs = LocalMediaRepository.getLocalMusic(context)
                    if (songs.isEmpty()) {
                        _localSongs.value = UiState.Error(text(R.string.no_local_audio_found))
                    } else {
                        _localSongs.value = UiState.Success(songs)
                    }
                }
            } finally {
                _isRefreshingLocalMusic.value = false
            }
        }
    }

    fun reloadLocalDetail(browseId: String, isPullToRefresh: Boolean = false) {
        if (browseId != "local:all") return
        viewModelScope.launch {
            if (isPullToRefresh) _isRefreshingLocalMusic.value = true
            try {
                val context = getApplication<Application>()
                val state: UiState<List<Song>> = if (!LocalMediaRepository.hasStoragePermission(context)) {
                    UiState.Error(text(R.string.storage_required_read))
                } else {
                    val songs = LocalMediaRepository.getLocalMusic(context)
                    if (songs.isEmpty()) UiState.Error(text(R.string.no_local_audio_found)) else UiState.Success(songs)
                }
                _detailStack.value = _detailStack.value.map {
                    if (it.browseId == browseId) it.copy(songs = state) else it
                }
            } finally {
                if (isPullToRefresh) _isRefreshingLocalMusic.value = false
            }
        }
    }

    fun browseTypeOf(browseId: String, fallback: BrowseType = BrowseType.OTHER): BrowseType = when {
        browseId.startsWith("local:album:") -> BrowseType.ALBUM
        browseId.startsWith("local:artist:") -> BrowseType.ARTIST
        else -> fallback
    }

    /** Pops one page; returns false when there was nothing to pop. */
    fun closeDetail(): Boolean {
        val stack = _detailStack.value
        if (stack.isEmpty()) return false
        _detailStack.value = stack.dropLast(1)
        return true
    }

    private fun text(id: Int): String = getApplication<Application>().getString(id)
}
