# BeverlyHub — ChessBlox (ChessBox [UPD 3])

Hybrid **Stockfish 19 VPS + Cloud + Independent Offline Luau Engine (`PureChess`)** adapted natively for **ChessBox [UPD 3]** (place `80635699394381`), built on the same engine core as `rochess`.

## Highlights

- **Native ChessBox Adapter**: connects to `PlayerGui.Board2DApi` and extracts the live table dictionary dynamically from `OnInvoke` upvalues (no hardcoded indices).
- **Exact SAN → FEN Reconstruction**: replays `data.san` through `PureChess` (exact castling, en passant, halfmove, fullmove, repetition history) and cross-checks all 64 squares against `data.board`; seamlessly falls back to `data.board` + inferred castling for variants like Chess960.
- **Dual Board Overlays**:
  - **3D Table `SurfaceGui`** aligned to the exact `(8 * sq) / board.Size` playing area on `NormalId.Top` (matching `BoardCoords_1` UV orientation).
  - **2D `Board2D.Board.Squares` Overlay** automatically enabled when 2D board mode is active (flipped for Black).
- **Hybrid Engine Router**: Stockfish 19 VPS (`MultiPV 1/3`) → `stockfish.online` Cloud fallback → Independent Offline `PureChess` Luau engine (plus optional `LocalWS`).
- **Auto Play Timer Modes**: `Humanizer`, `Randomizer` (+ `Randomizer (s)` spread slider `0.1–5.0`), `Fast`, `Blitz` (mutually exclusive presets), and **`Premove (Aggro)`** (adaptive premove using `Board2DApi` native premove/cancel + alternate-board hanging check) inside the single `ChessBlox` tab.
- **FairPlay-Aware Options**: `PlayStyle` supports `Full` (default, strongest), `SuperGM`, `GM`, and `Master`, plus optional `Pause On Blur` (`WindowFocusReleased`), and `FPStrikes` badge display.
- **Safe Native Auto Play**: moves execute through `Board2DApi:Invoke("move", fromSq, toSq, promo)` using the game's own `MoveCheck.of(MoveKey, ...)` proof, animation, and sound.
- **Controls**: `RightShift` toggles the BeverlyLIB menu (when reachable). Draggable HUD + Eval Bar remain active even if the UI library cannot be downloaded.

## Console API

```lua
ChessBlox.Status()         -- { alive, connected, tablesCount, engineMode, playStyle, autoPlay, searching, best, san, source, fen, exactFen }
ChessBlox.SetAutoPlay(true)
ChessBlox.Recalc()
ChessBlox.Cleanup()
```
