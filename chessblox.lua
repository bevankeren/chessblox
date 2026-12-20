--!nocheck
--[[
	BeverlyHub v1.0.0 — ChessBox [UPD 3] (chessblox)
	Hybrid Chess Engine (Stockfish 19 VPS + Cloud + Independent Offline Luau Engine)
	Dual 3D SurfaceGui + 2D Board2D Overlay, Tactical Coach HUD, Eval Bar & Safe Auto Play
	Built on the same engine core as BeverlyHub RoChess!
]]

if not game:IsLoaded() then
	pcall(function()
		game.Loaded:Wait()
	end)
end

local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local UserInputService = game:GetService("UserInputService")
local GuiService = game:GetService("GuiService")
local HttpService = game:GetService("HttpService")
local CoreGui = game:GetService("CoreGui")

local LocalPlayer = Players.LocalPlayer or Players.PlayerAdded:Wait()

-- Clean up previous instance on re-execution
local globalEnv = (type(getgenv) == "function" and getgenv()) or _G
if type(globalEnv.__ChessBloxHubCleanup) == "function" then
	pcall(globalEnv.__ChessBloxHubCleanup)
end

local LIB_BASE = "https://raw.githubusercontent.com/bevankeren/BeverlyLIB/main/"
local HUB_VERSION = "1.0.0"

-- ============================================================================
-- 1. CONFIGURATION & RUNTIME STATE
-- ============================================================================
local CONFIG = {
	Enabled = true,
	EngineMode = "Hybrid", -- "Hybrid" | "Stockfish" | "Luau" | "LocalWS"
	PlayStyle = "GM", -- "Full" | "SuperGM" | "GM" | "Master" (default matches RoChess)
	StockfishDepth = 15, -- 8..18 (VPS SF19 max depth; RoChess default 15)
	LuauMaxDepth = 7, -- 3..8
	LuauTimeBudget = 0.75, -- seconds
	VpsApiUrl = "https://recipes-est-bowl-ones.trycloudflare.com",
	VpsApiKey = "bh_sf19_rochess_7c9a4e2f",
	LocalWsUrl = "ws://127.0.0.1:8765",
	ShowArrows = true,
	Show3DOverlay = true,
	Show2DOverlay = true,
	ShowPonder = true,
	ShowHighlights = true,
	ShowEvalBar = true,
	ShowEngineBadge = true,
	DynamicModeColors = true,
	ArrowColor = Color3.fromRGB(56, 217, 169),
	OnlyMyTurn = true,
	AutoPlay = false,
	AutoDelayMin = 1.0,
	AutoDelayMax = 5.0,
	TimerHumanizer = true,
	TimerRandomizer = true,
	TimerRandomRange = 0.8, -- seconds total spread (±0.5 * range)
	TimerFast = false,
	TimerBlitz = false,
	AggressivePremove = false, -- Smart adaptive premove during opponent's turn
	SmartDelay = true,
	FastOpeningMoves = 5,
	EndgamePieces = 10,
	MaxClockLead = 30,
	PauseOnBlur = false,
}

local STATE = {
	Alive = true,
	Connections = {},
	Api = nil, -- PlayerGui.Board2DApi (BindableFunction)
	Tables = nil, -- Live table dictionary from Board2DApi.OnInvoke upvalues
	LastTableId = nil,
	LastKey = "",
	SearchGen = 0,
	Searching = false,
	SearchStartedAt = 0,
	ActiveEngine = "Ready",
	ActiveEngineKind = "idle",
	CurrentResult = nil,
	LastMyTurnResult = nil,
	PremoveKey = "",
	PremoveGen = 0,
	PremoveQueued = nil, -- { fromSq, toSq, promo, uci, san, ply, reason }
	PremoveQueuedAt = 0,
	EvalWhiteCp = 0,
	EvalMate = nil,
	LastEvalCp = nil,
	LastOppUci = nil,
	AutoPhaseTag = "",
	LastAutoKey = "",
	AutoGen = 0,
	AutoPending = false,
	AutoPendingAt = 0,
	AutoExpectedWait = 0,
	AutoRetryAfter = 0,
	LastDelaySec = -1,
	WindowFocused = true,
	VpsFailStreak = 0,
	VpsCooldownUntil = 0,
	SfFailStreak = 0,
	SfCooldownUntil = 0,
	Cache = {},
	CacheOrder = {},
	CacheMax = 384,
	WsConn = nil,
}

local function trackConn(conn)
	table.insert(STATE.Connections, conn)
	return conn
end

local httpRequest = request or http_request or (syn and syn.request) or (http and http.request)
local wsLibrary = WebSocket or (syn and syn.websocket)

-- ============================================================================
-- 2. INDEPENDENT PURE LUAU CHESS ENGINE (ZERO DEPENDENCY ON GAME'S Chess.Bot)
-- ============================================================================
local PureChess = {}
do
	local band = bit32.band
	local bxor = bit32.bxor
	local extract = bit32.extract
	local abs = math.abs
	local floor = math.floor

	local EMPTY, PAWN, KNIGHT, BISHOP, ROOK, QUEEN, KING, OFF = 0, 1, 2, 3, 4, 5, 6, 7
	local F_NONE, F_DOUBLE, F_EP, F_OO, F_OOO = 0, 1, 2, 3, 4
	local MATE = 30000
	local INF = 32000

	local KNIGHT_DIRS = { -21, -19, -12, -8, 8, 12, 19, 21 }
	local BISHOP_DIRS = { -11, -9, 9, 11 }
	local ROOK_DIRS = { -10, -1, 1, 10 }
	local KING_DIRS = { -11, -10, -9, -1, 1, 9, 10, 11 }
	local FILES = { "a", "b", "c", "d", "e", "f", "g", "h" }
	local PIECE_LOWER = { "p", "n", "b", "r", "q", "k" }
	local SAN_LETTER = { "", "N", "B", "R", "Q", "K" }
	local CHAR_TO_PIECE = { p = 1, n = 2, b = 3, r = 4, q = 5, k = 6 }

	local SQUARES = table.create(64, 0)
	local SQ64 = table.create(120, 0)
	local PST_IDX_W = table.create(120, 1)
	local PST_IDX_B = table.create(120, 1)
	local CENTER_DIST = table.create(120, 0)
	for rank = 0, 7 do
		for file = 0, 7 do
			local idx64 = rank * 8 + file + 1
			local sq = 22 + file + rank * 10
			SQUARES[idx64] = sq
			SQ64[sq] = idx64
			PST_IDX_W[sq] = (7 - rank) * 8 + file + 1
			PST_IDX_B[sq] = rank * 8 + file + 1
			local df = math.max(3 - file, file - 4)
			local dr = math.max(3 - rank, rank - 4)
			CENTER_DIST[sq] = df + dr
		end
	end
	local PASSED_MG = { 5, 10, 20, 35, 60, 100 }
	local PASSED_EG = { 10, 20, 40, 75, 130, 210 }
	local evalWMinR = table.create(8, 8)
	local evalBMaxR = table.create(8, -1)
	local evalWPawns = table.create(8, 0)
	local evalBPawns = table.create(8, 0)

	local CASTLE_MASK = table.create(120, 15)
	CASTLE_MASK[22] = 13 -- a1
	CASTLE_MASK[26] = 12 -- e1
	CASTLE_MASK[29] = 14 -- h1
	CASTLE_MASK[92] = 7 -- a8
	CASTLE_MASK[96] = 3 -- e8
	CASTLE_MASK[99] = 11 -- h8

	-- Zobrist Keys (deterministic)
	local zRng = Random.new(20261125)
	local Z_PC1 = table.create(13 * 120, 0)
	local Z_PC2 = table.create(13 * 120, 0)
	for p = -6, 6 do
		for sq = 1, 120 do
			local k = (p + 6) * 120 + sq
			Z_PC1[k] = zRng:NextInteger(0, 2147483647)
			Z_PC2[k] = zRng:NextInteger(0, 2147483647)
		end
	end
	local Z_SIDE1 = zRng:NextInteger(0, 2147483647)
	local Z_SIDE2 = zRng:NextInteger(0, 2147483647)
	local Z_CASTLE1, Z_CASTLE2 = {}, {}
	for c = 0, 15 do
		Z_CASTLE1[c] = zRng:NextInteger(0, 2147483647)
		Z_CASTLE2[c] = zRng:NextInteger(0, 2147483647)
	end
	local Z_EP1, Z_EP2 = {}, {}
	for f = 0, 7 do
		Z_EP1[f] = zRng:NextInteger(0, 2147483647)
		Z_EP2[f] = zRng:NextInteger(0, 2147483647)
	end

	-- PeSTO Tapered Evaluation Tables (MG & EG, a8=1 .. h1=64)
	local MG_VAL = { 82, 337, 365, 477, 1025, 0 }
	local EG_VAL = { 94, 281, 297, 512, 936, 0 }
	local PHASE_W = { 0, 1, 1, 2, 4, 0 }
	local MVV_VAL = { 100, 320, 330, 500, 900, 20000 }

	local MG_PST = {
		{ -- Pawn
			0,0,0,0,0,0,0,0, 98,134,61,95,68,126,34,-11, -6,7,26,31,65,56,25,-20, -14,13,6,21,23,12,17,-23,
			-27,-2,-5,12,17,6,10,-25, -26,-4,-4,-10,3,3,33,-12, -35,-1,-20,-23,-15,24,38,-22, 0,0,0,0,0,0,0,0,
		},
		{ -- Knight
			-167,-89,-34,-49,61,-97,-15,-107, -73,-41,72,36,23,62,7,-17, -47,60,37,65,84,129,73,44, -9,17,19,53,37,69,18,22,
			-13,4,16,13,28,19,21,-8, -23,-9,12,10,19,17,25,-16, -29,-53,-12,-3,-1,18,-14,-19, -105,-21,-58,-33,-17,-28,-19,-23,
		},
		{ -- Bishop
			-29,4,-82,-37,-25,-42,7,-8, -26,16,-18,-13,30,59,18,-47, -16,37,43,40,35,50,37,-2, -4,5,19,50,37,37,7,-2,
			-6,13,13,26,34,12,10,4, 0,15,15,15,14,27,18,10, 4,15,16,0,7,21,33,1, -33,-3,-14,-21,-13,-12,-39,-21,
		},
		{ -- Rook
			32,42,32,51,63,9,31,43, 27,32,58,62,80,67,26,44, -5,19,26,36,17,45,61,16, -24,-11,7,26,24,35,-8,-20,
			-36,-26,-12,-1,9,-7,6,-23, -45,-25,-16,-17,3,0,-5,-33, -44,-16,-20,-9,-1,11,-6,-71, -19,-13,1,17,16,7,-37,-26,
		},
		{ -- Queen
			-28,0,29,12,59,44,43,45, -24,-39,-5,1,-16,57,28,54, -13,-17,7,8,29,56,47,57, -27,-27,-16,-16,-1,17,-2,1,
			-9,-26,-9,-10,-2,-4,3,-3, -14,2,-11,-2,-5,2,14,5, -35,-8,11,2,8,15,-3,1, -1,-18,-9,10,-15,-25,-31,-50,
		},
		{ -- King
			-65,23,16,-15,-56,-34,2,13, 29,-1,-20,-7,-8,-4,-38,-29, -9,24,2,-16,-20,6,22,-22, -17,-20,-12,-27,-30,-25,-14,-36,
			-49,-1,-27,-39,-46,-44,-33,-51, -14,-14,-22,-46,-44,-30,-15,-27, 1,7,-8,-64,-43,-16,9,8, -15,36,12,-54,8,-28,24,14,
		},
	}

	local EG_PST = {
		{ -- Pawn
			0,0,0,0,0,0,0,0, 178,173,158,134,147,132,165,187, 94,100,85,67,56,53,82,84, 32,24,13,5,-2,4,17,17,
			13,9,-3,-7,-7,-8,3,-1, 4,7,-6,1,0,-5,-1,-8, 13,8,8,10,13,0,2,-7, 0,0,0,0,0,0,0,0,
		},
		{ -- Knight
			-58,-38,-13,-28,-31,-27,-63,-99, -25,-8,-25,-2,-9,-25,-24,-52, -24,-20,10,9,-1,-9,-19,-41, -17,3,22,22,22,11,8,-18,
			-18,-6,16,25,16,17,4,-18, -23,-3,-1,15,10,-3,-20,-22, -42,-20,-10,-5,-2,-20,-23,-44, -29,-51,-23,-15,-22,-18,-50,-64,
		},
		{ -- Bishop
			-14,-21,-11,-8,-7,-9,-17,-24, -8,-4,7,-12,-3,-13,-4,-14, 2,-8,0,-1,-2,6,0,4, -3,9,12,9,14,10,3,2,
			-6,3,13,19,7,10,-3,-9, -12,-3,8,10,13,3,-7,-15, -14,-18,-7,-1,4,-9,-15,-27, -23,-9,-23,-5,-9,-16,-5,-17,
		},
		{ -- Rook
			13,10,18,15,12,12,8,5, 11,13,13,11,-3,3,8,3, 7,7,7,5,4,-3,-5,-3, 4,3,13,1,2,1,-1,2,
			3,5,8,4,-5,-6,-8,-11, -4,0,-5,-1,-7,-12,-8,-16, -6,-6,0,2,-9,-9,-11,-3, -9,2,3,-1,-5,-13,4,-20,
		},
		{ -- Queen
			-9,22,22,27,27,19,10,20, -17,20,32,41,58,25,30,0, -20,6,9,49,47,35,19,9, 3,22,24,45,57,40,57,36,
			-18,28,19,47,31,34,39,23, -16,-27,15,6,9,17,10,5, -22,-23,-30,-16,-16,-23,-36,-32, -33,-28,-22,-43,-5,-32,-20,-41,
		},
		{ -- King
			-74,-35,-18,-18,-11,15,4,-17, -12,17,14,17,17,38,23,11, 10,17,23,15,20,45,44,13, -8,22,24,27,26,33,26,3,
			-18,-4,21,24,27,23,9,-11, -19,-3,11,21,23,16,7,-9, -27,-11,4,13,14,4,-5,-17, -53,-34,-21,-11,-28,-14,-24,-43,
		},
	}

	-- Compact Opening Book (4-field FEN -> { uci, ... })
	local BOOK = {
		["rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq -"] = { "e2e4", "d2d4", "g1f3", "c2c4" },
		["rnbqkbnr/pppppppp/8/8/4P3/8/PPPP1PPP/RNBQKBNR b KQkq -"] = { "e7e5", "c7c5", "e7e6", "c7c6" },
		["rnbqkbnr/pppppppp/8/8/3P4/8/PPP1PPPP/RNBQKBNR b KQkq -"] = { "d7d5", "g8f6", "e7e6" },
		["rnbqkbnr/pppp1ppp/8/4p3/4P3/8/PPPP1PPP/RNBQKBNR w KQkq -"] = { "g1f3" },
		["rnbqkbnr/pppp1ppp/8/4p3/4P3/5N2/PPPP1PPP/RNBQKB1R b KQkq -"] = { "b8c6", "g8f6" },
		["r1bqkbnr/pppp1ppp/2n5/4p3/4P3/5N2/PPPP1PPP/RNBQKB1R w KQkq -"] = { "f1b5", "f1c4", "d2d4" },
		["r1bqkbnr/pppp1ppp/2n5/1B2p3/4P3/5N2/PPPP1PPP/RNBQK2R b KQkq -"] = { "a7a6", "g8f6" },
		["r1bqkbnr/pppp1ppp/2n5/4p3/2B1P3/5N2/PPPP1PPP/RNBQK2R b KQkq -"] = { "f8c5", "g8f6" },
		["rnbqkbnr/pp1ppppp/8/2p5/4P3/8/PPPP1PPP/RNBQKBNR w KQkq -"] = { "g1f3", "b1c3" },
		["rnbqkbnr/pp1ppppp/8/2p5/4P3/5N2/PPPP1PPP/RNBQKB1R b KQkq -"] = { "d7d6", "b8c6", "e7e6" },
		["rnbqkbnr/ppp1pppp/8/3p4/3P4/8/PPP1PPPP/RNBQKBNR w KQkq -"] = { "c2c4", "g1f3", "c1f4" },
		["rnbqkbnr/ppp1pppp/8/3p4/2PP4/8/PP2PPPP/RNBQKBNR b KQkq -"] = { "e7e6", "c7c6" },
		["rnbqkb1r/pppppppp/5n2/8/3P4/8/PPP1PPPP/RNBQKBNR w KQkq -"] = { "c2c4", "g1f3", "c1f4" },
		["rnbqkbnr/pppp1ppp/4p3/8/4P3/8/PPPP1PPP/RNBQKBNR w KQkq -"] = { "d2d4" },
		["rnbqkbnr/pp1ppppp/2p5/8/4P3/8/PPPP1PPP/RNBQKBNR w KQkq -"] = { "d2d4" },
	}

	local function encodeMove(fromSq, toSq, promo, flag)
		return fromSq + toSq * 128 + promo * 16384 + flag * 131072
	end

	function PureChess.sqToAlg(sq)
		return FILES[(sq - 2) % 10 + 1] .. tostring((sq - 22) // 10 + 1)
	end

	function PureChess.algToSq(alg)
		if type(alg) ~= "string" or #alg ~= 2 then
			return nil
		end
		local f = string.byte(alg, 1) - 97
		local r = string.byte(alg, 2) - 49
		if f < 0 or f > 7 or r < 0 or r > 7 then
			return nil
		end
		return 22 + f + r * 10
	end

	function PureChess.algToIndex64(alg)
		local sq = PureChess.algToSq(alg)
		return sq and SQ64[sq] or nil
	end

	function PureChess.index64ToAlg(idx64)
		local sq = SQUARES[idx64]
		return sq and PureChess.sqToAlg(sq) or nil
	end

	function PureChess.moveToUci(m)
		local fromSq = band(m, 127)
		local toSq = extract(m, 7, 7)
		local promo = extract(m, 14, 3)
		local s = PureChess.sqToAlg(fromSq) .. PureChess.sqToAlg(toSq)
		if promo ~= 0 then
			s = s .. PIECE_LOWER[promo]
		end
		return s
	end

	local Board = {}
	Board.__index = Board

	function PureChess.new(fen)
		local self = setmetatable({
			board = table.create(120, OFF),
			kingSq = { [1] = 26, [-1] = 96 },
			side = 1,
			castling = 0,
			ep = 0,
			halfmove = 0,
			fullmove = 1,
			ply = 0,
			h1 = 0,
			h2 = 0,
			uMove = {},
			uCap = {},
			uCastle = {},
			uEp = {},
			uHalf = {},
			uH1 = {},
			uH2 = {},
			posH1 = {},
			posH2 = {},
		}, Board)
		self:loadFen(fen or "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1")
		return self
	end

	function Board:computeHash()
		local h1, h2 = 0, 0
		local b = self.board
		for i = 1, 64 do
			local sq = SQUARES[i]
			local pc = b[sq]
			if pc ~= 0 then
				local k = (pc + 6) * 120 + sq
				h1 = bxor(h1, Z_PC1[k])
				h2 = bxor(h2, Z_PC2[k])
			end
		end
		if self.side == -1 then
			h1 = bxor(h1, Z_SIDE1)
			h2 = bxor(h2, Z_SIDE2)
		end
		h1 = bxor(h1, Z_CASTLE1[self.castling])
		h2 = bxor(h2, Z_CASTLE2[self.castling])
		if self.ep ~= 0 then
			local f = (self.ep - 2) % 10
			h1 = bxor(h1, Z_EP1[f])
			h2 = bxor(h2, Z_EP2[f])
		end
		self.h1 = h1
		self.h2 = h2
	end

	function Board:loadFen(fen)
		local parts = {}
		for tok in string.gmatch(fen, "%S+") do
			parts[#parts + 1] = tok
		end
		local b = self.board
		for i = 1, 120 do
			b[i] = OFF
		end
		for i = 1, 64 do
			b[SQUARES[i]] = EMPTY
		end
		self.kingSq[1] = 0
		self.kingSq[-1] = 0

		local rank, file = 7, 0
		local placement = parts[1] or ""
		for i = 1, #placement do
			local ch = string.sub(placement, i, i)
			if ch == "/" then
				rank -= 1
				file = 0
			else
				local n = tonumber(ch)
				if n then
					file += n
				else
					local low = string.lower(ch)
					local pt = CHAR_TO_PIECE[low]
					if pt and rank >= 0 and file <= 7 then
						local col = (ch ~= low) and 1 or -1
						local sq = 22 + file + rank * 10
						b[sq] = pt * col
						if pt == KING then
							self.kingSq[col] = sq
						end
					end
					file += 1
				end
			end
		end

		self.side = (parts[2] == "b") and -1 or 1
		local cs = parts[3] or "-"
		local cm = 0
		if string.find(cs, "K", 1, true) and b[26] == KING and b[29] == ROOK then cm += 1 end
		if string.find(cs, "Q", 1, true) and b[26] == KING and b[22] == ROOK then cm += 2 end
		if string.find(cs, "k", 1, true) and b[96] == -KING and b[99] == -ROOK then cm += 4 end
		if string.find(cs, "q", 1, true) and b[96] == -KING and b[92] == -ROOK then cm += 8 end
		self.castling = cm

		local epStr = parts[4]
		self.ep = (epStr and epStr ~= "-") and (PureChess.algToSq(epStr) or 0) or 0
		self.halfmove = tonumber(parts[5]) or 0
		self.fullmove = tonumber(parts[6]) or 1
		self.ply = 0
		self:computeHash()
		self.posH1[0] = self.h1
		self.posH2[0] = self.h2
	end

	function Board:getFen()
		local b = self.board
		local ranks = {}
		for r = 7, 0, -1 do
			local row = ""
			local emp = 0
			for f = 0, 7 do
				local pc = b[22 + f + r * 10]
				if pc == EMPTY then
					emp += 1
				else
					if emp > 0 then
						row ..= tostring(emp)
						emp = 0
					end
					local ch = PIECE_LOWER[abs(pc)]
					row ..= (pc > 0) and string.upper(ch) or ch
				end
			end
			if emp > 0 then
				row ..= tostring(emp)
			end
			ranks[#ranks + 1] = row
		end
		local cs = ""
		if band(self.castling, 1) ~= 0 then cs ..= "K" end
		if band(self.castling, 2) ~= 0 then cs ..= "Q" end
		if band(self.castling, 4) ~= 0 then cs ..= "k" end
		if band(self.castling, 8) ~= 0 then cs ..= "q" end
		if cs == "" then cs = "-" end
		local epStr = (self.ep ~= 0) and PureChess.sqToAlg(self.ep) or "-"
		return table.concat(ranks, "/")
			.. " " .. (self.side == 1 and "w" or "b")
			.. " " .. cs
			.. " " .. epStr
			.. " " .. tostring(self.halfmove)
			.. " " .. tostring(self.fullmove)
	end

	function Board:isAttacked(sq, bySide)
		local b = self.board
		-- Pawns
		if bySide == 1 then
			if b[sq - 9] == 1 or b[sq - 11] == 1 then return true end
		else
			if b[sq + 9] == -1 or b[sq + 11] == -1 then return true end
		end
		-- Knights
		local kn = 2 * bySide
		for i = 1, 8 do
			if b[sq + KNIGHT_DIRS[i]] == kn then return true end
		end
		-- Bishops / Queens
		local bi, qu = 3 * bySide, 5 * bySide
		for i = 1, 4 do
			local dir = BISHOP_DIRS[i]
			local cur = sq + dir
			while true do
				local pc = b[cur]
				if pc ~= 0 then
					if pc == bi or pc == qu then return true end
					break
				end
				cur += dir
			end
		end
		-- Rooks / Queens
		local rk = 4 * bySide
		for i = 1, 4 do
			local dir = ROOK_DIRS[i]
			local cur = sq + dir
			while true do
				local pc = b[cur]
				if pc ~= 0 then
					if pc == rk or pc == qu then return true end
					break
				end
				cur += dir
			end
		end
		-- King
		local kg = 6 * bySide
		for i = 1, 8 do
			if b[sq + KING_DIRS[i]] == kg then return true end
		end
		return false
	end

	function Board:inCheck()
		local ksq = self.kingSq[self.side]
		return ksq ~= 0 and self:isAttacked(ksq, -self.side)
	end

	function Board:genPseudo(out, capturesOnly)
		local n = 0
		local b = self.board
		local side = self.side
		local ep = self.ep

		for i = 1, 64 do
			local sq = SQUARES[i]
			local pc = b[sq]
			if pc ~= 0 and (pc > 0) == (side > 0) then
				local pt = abs(pc)
				if pt == PAWN then
					local dir = side * 10
					local rank = (sq - 22) // 10
					local promoRank = (side == 1) and 6 or 1
					local startRank = (side == 1) and 1 or 6

					-- Captures & EP (unrolled: zero per-pawn table allocation)
					for ci = -1, 1, 2 do
						local toSq = sq + dir + ci
						local cap = b[toSq]
						if cap ~= OFF and cap ~= 0 and (cap > 0) ~= (side > 0) then
							if rank == promoRank then
								n += 1; out[n] = encodeMove(sq, toSq, QUEEN, F_NONE)
								n += 1; out[n] = encodeMove(sq, toSq, KNIGHT, F_NONE)
								n += 1; out[n] = encodeMove(sq, toSq, ROOK, F_NONE)
								n += 1; out[n] = encodeMove(sq, toSq, BISHOP, F_NONE)
							else
								n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
							end
						elseif toSq == ep and ep ~= 0 then
							n += 1; out[n] = encodeMove(sq, toSq, 0, F_EP)
						end
					end

					-- Quiet pushes & quiet promotions
					local one = sq + dir
					if b[one] == EMPTY then
						if rank == promoRank then
							n += 1; out[n] = encodeMove(sq, one, QUEEN, F_NONE)
							if not capturesOnly then
								n += 1; out[n] = encodeMove(sq, one, KNIGHT, F_NONE)
								n += 1; out[n] = encodeMove(sq, one, ROOK, F_NONE)
								n += 1; out[n] = encodeMove(sq, one, BISHOP, F_NONE)
							end
						elseif not capturesOnly then
							n += 1; out[n] = encodeMove(sq, one, 0, F_NONE)
							if rank == startRank then
								local two = sq + dir * 2
								if b[two] == EMPTY then
									n += 1; out[n] = encodeMove(sq, two, 0, F_DOUBLE)
								end
							end
						end
					end
				elseif pt == KNIGHT then
					for d = 1, 8 do
						local toSq = sq + KNIGHT_DIRS[d]
						local cap = b[toSq]
						if cap ~= OFF then
							if cap == EMPTY then
								if not capturesOnly then
									n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
								end
							elseif (cap > 0) ~= (side > 0) then
								n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
							end
						end
					end
				elseif pt == KING then
					for d = 1, 8 do
						local toSq = sq + KING_DIRS[d]
						local cap = b[toSq]
						if cap ~= OFF then
							if cap == EMPTY then
								if not capturesOnly then
									n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
								end
							elseif (cap > 0) ~= (side > 0) then
								n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
							end
						end
					end
					-- Castling
					if not capturesOnly then
						local cs = self.castling
						if side == 1 and sq == 26 then
							if band(cs, 1) ~= 0 and b[27] == EMPTY and b[28] == EMPTY and b[29] == ROOK then
								if not self:isAttacked(26, -1) and not self:isAttacked(27, -1) and not self:isAttacked(28, -1) then
									n += 1; out[n] = encodeMove(26, 28, 0, F_OO)
								end
							end
							if band(cs, 2) ~= 0 and b[25] == EMPTY and b[24] == EMPTY and b[23] == EMPTY and b[22] == ROOK then
								if not self:isAttacked(26, -1) and not self:isAttacked(25, -1) and not self:isAttacked(24, -1) then
									n += 1; out[n] = encodeMove(26, 24, 0, F_OOO)
								end
							end
						elseif side == -1 and sq == 96 then
							if band(cs, 4) ~= 0 and b[97] == EMPTY and b[98] == EMPTY and b[99] == -ROOK then
								if not self:isAttacked(96, 1) and not self:isAttacked(97, 1) and not self:isAttacked(98, 1) then
									n += 1; out[n] = encodeMove(96, 98, 0, F_OO)
								end
							end
							if band(cs, 8) ~= 0 and b[95] == EMPTY and b[94] == EMPTY and b[93] == EMPTY and b[92] == -ROOK then
								if not self:isAttacked(96, 1) and not self:isAttacked(95, 1) and not self:isAttacked(94, 1) then
									n += 1; out[n] = encodeMove(96, 94, 0, F_OOO)
								end
							end
						end
					end
				else
					-- Sliders: Bishop (3), Rook (4), Queen (5)
					if pt == BISHOP or pt == QUEEN then
						for d = 1, 4 do
							local dir = BISHOP_DIRS[d]
							local toSq = sq + dir
							while true do
								local cap = b[toSq]
								if cap == EMPTY then
									if not capturesOnly then
										n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
									end
								else
									if cap ~= OFF and (cap > 0) ~= (side > 0) then
										n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
									end
									break
								end
								toSq += dir
							end
						end
					end
					if pt == ROOK or pt == QUEEN then
						for d = 1, 4 do
							local dir = ROOK_DIRS[d]
							local toSq = sq + dir
							while true do
								local cap = b[toSq]
								if cap == EMPTY then
									if not capturesOnly then
										n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
									end
								else
									if cap ~= OFF and (cap > 0) ~= (side > 0) then
										n += 1; out[n] = encodeMove(sq, toSq, 0, F_NONE)
									end
									break
								end
								toSq += dir
							end
						end
					end
				end
			end
		end
		return n
	end

	function Board:makeMove(m)
		local b = self.board
		local side = self.side
		local fromSq = band(m, 127)
		local toSq = extract(m, 7, 7)
		local promo = extract(m, 14, 3)
		local flag = extract(m, 17, 3)

		local ply = self.ply + 1
		self.ply = ply
		self.uMove[ply] = m
		local cap = b[toSq]
		self.uCap[ply] = cap
		self.uCastle[ply] = self.castling
		self.uEp[ply] = self.ep
		self.uHalf[ply] = self.halfmove
		self.uH1[ply] = self.h1
		self.uH2[ply] = self.h2

		local h1, h2 = self.h1, self.h2
		if self.ep ~= 0 then
			local f = (self.ep - 2) % 10
			h1 = bxor(h1, Z_EP1[f])
			h2 = bxor(h2, Z_EP2[f])
			self.ep = 0
		end
		h1 = bxor(h1, Z_CASTLE1[self.castling])
		h2 = bxor(h2, Z_CASTLE2[self.castling])

		local pc = b[fromSq]
		local kFrom = (pc + 6) * 120 + fromSq
		h1 = bxor(h1, Z_PC1[kFrom])
		h2 = bxor(h2, Z_PC2[kFrom])
		b[fromSq] = EMPTY

		if cap ~= EMPTY then
			local kCap = (cap + 6) * 120 + toSq
			h1 = bxor(h1, Z_PC1[kCap])
			h2 = bxor(h2, Z_PC2[kCap])
		end

		local placed = (promo ~= 0) and (promo * side) or pc
		b[toSq] = placed
		local kTo = (placed + 6) * 120 + toSq
		h1 = bxor(h1, Z_PC1[kTo])
		h2 = bxor(h2, Z_PC2[kTo])

		if abs(pc) == KING then
			self.kingSq[side] = toSq
		end

		if flag == F_EP then
			local capSq = toSq - side * 10
			local epPc = b[capSq]
			b[capSq] = EMPTY
			local kEp = (epPc + 6) * 120 + capSq
			h1 = bxor(h1, Z_PC1[kEp])
			h2 = bxor(h2, Z_PC2[kEp])
		elseif flag == F_DOUBLE then
			self.ep = fromSq + side * 10
			local f = (self.ep - 2) % 10
			h1 = bxor(h1, Z_EP1[f])
			h2 = bxor(h2, Z_EP2[f])
		elseif flag == F_OO then
			local rFrom = (side == 1) and 29 or 99
			local rTo = (side == 1) and 27 or 97
			local rk = b[rFrom]
			b[rFrom] = EMPTY
			b[rTo] = rk
			local k1 = (rk + 6) * 120 + rFrom
			local k2 = (rk + 6) * 120 + rTo
			h1 = bxor(h1, bxor(Z_PC1[k1], Z_PC1[k2]))
			h2 = bxor(h2, bxor(Z_PC2[k1], Z_PC2[k2]))
		elseif flag == F_OOO then
			local rFrom = (side == 1) and 22 or 92
			local rTo = (side == 1) and 25 or 95
			local rk = b[rFrom]
			b[rFrom] = EMPTY
			b[rTo] = rk
			local k1 = (rk + 6) * 120 + rFrom
			local k2 = (rk + 6) * 120 + rTo
			h1 = bxor(h1, bxor(Z_PC1[k1], Z_PC1[k2]))
			h2 = bxor(h2, bxor(Z_PC2[k1], Z_PC2[k2]))
		end

		self.castling = band(self.castling, band(CASTLE_MASK[fromSq], CASTLE_MASK[toSq]))
		h1 = bxor(h1, Z_CASTLE1[self.castling])
		h2 = bxor(h2, Z_CASTLE2[self.castling])

		if abs(pc) == PAWN or cap ~= EMPTY or flag == F_EP then
			self.halfmove = 0
		else
			self.halfmove += 1
		end
		if side == -1 then
			self.fullmove += 1
		end

		self.side = -side
		self.h1 = bxor(h1, Z_SIDE1)
		self.h2 = bxor(h2, Z_SIDE2)
		self.posH1[ply] = self.h1
		self.posH2[ply] = self.h2
	end

	function Board:undoMove()
		local ply = self.ply
		self.ply = ply - 1
		local side = -self.side
		self.side = side

		local m = self.uMove[ply]
		local fromSq = band(m, 127)
		local toSq = extract(m, 7, 7)
		local promo = extract(m, 14, 3)
		local flag = extract(m, 17, 3)

		local b = self.board
		local moved = (promo ~= 0) and (PAWN * side) or b[toSq]
		b[fromSq] = moved
		b[toSq] = self.uCap[ply]

		if abs(moved) == KING then
			self.kingSq[side] = fromSq
		end

		if flag == F_EP then
			b[toSq - side * 10] = -side
		elseif flag == F_OO then
			local rFrom = (side == 1) and 29 or 99
			local rTo = (side == 1) and 27 or 97
			b[rFrom] = b[rTo]
			b[rTo] = EMPTY
		elseif flag == F_OOO then
			local rFrom = (side == 1) and 22 or 92
			local rTo = (side == 1) and 25 or 95
			b[rFrom] = b[rTo]
			b[rTo] = EMPTY
		end

		self.castling = self.uCastle[ply]
		self.ep = self.uEp[ply]
		self.halfmove = self.uHalf[ply]
		self.h1 = self.uH1[ply]
		self.h2 = self.uH2[ply]
		if side == -1 then
			self.fullmove -= 1
		end
	end

	function Board:makeNull()
		local ply = self.ply + 1
		self.ply = ply
		self.uMove[ply] = 0
		self.uCap[ply] = 0
		self.uCastle[ply] = self.castling
		self.uEp[ply] = self.ep
		self.uHalf[ply] = self.halfmove
		self.uH1[ply] = self.h1
		self.uH2[ply] = self.h2
		if self.ep ~= 0 then
			local f = (self.ep - 2) % 10
			self.h1 = bxor(self.h1, Z_EP1[f])
			self.h2 = bxor(self.h2, Z_EP2[f])
			self.ep = 0
		end
		self.side = -self.side
		self.h1 = bxor(self.h1, Z_SIDE1)
		self.h2 = bxor(self.h2, Z_SIDE2)
		self.posH1[ply] = self.h1
		self.posH2[ply] = self.h2
	end

	function Board:undoNull()
		local ply = self.ply
		self.ply = ply - 1
		self.side = -self.side
		self.ep = self.uEp[ply]
		self.h1 = self.uH1[ply]
		self.h2 = self.uH2[ply]
	end

	function Board:legalMoves()
		local pseudo = {}
		local cnt = self:genPseudo(pseudo, false)
		local legal = {}
		local side = self.side
		for i = 1, cnt do
			local m = pseudo[i]
			self:makeMove(m)
			if not self:isAttacked(self.kingSq[side], -side) then
				legal[#legal + 1] = m
			end
			self:undoMove()
		end
		return legal
	end

	function Board:moveFromUci(uci)
		if type(uci) ~= "string" or #uci < 4 then return nil end
		local fromSq = PureChess.algToSq(string.sub(uci, 1, 2))
		local toSq = PureChess.algToSq(string.sub(uci, 3, 4))
		if not fromSq or not toSq then return nil end
		local promoCh = string.lower(string.sub(uci, 5, 5))
		local promo = (promoCh ~= "") and (CHAR_TO_PIECE[promoCh] or 0) or 0
		for _, m in ipairs(self:legalMoves()) do
			if band(m, 127) == fromSq and extract(m, 7, 7) == toSq and extract(m, 14, 3) == promo then
				return m
			end
		end
		return nil
	end

	function Board:applyUciFast(uci)
		if type(uci) ~= "string" or #uci < 4 then return false end
		local fromSq = PureChess.algToSq(string.sub(uci, 1, 2))
		local toSq = PureChess.algToSq(string.sub(uci, 3, 4))
		if not fromSq or not toSq then return false end
		local pc = self.board[fromSq]
		if pc == EMPTY or pc == OFF or (pc > 0) ~= (self.side > 0) then
			return false
		end
		local pt = abs(pc)
		local promoCh = string.lower(string.sub(uci, 5, 5))
		local promo = (promoCh ~= "") and (CHAR_TO_PIECE[promoCh] or 0) or 0
		local flag = F_NONE
		if pt == KING and abs(toSq - fromSq) == 2 then
			flag = (toSq > fromSq) and F_OO or F_OOO
		elseif pt == PAWN then
			if abs(toSq - fromSq) == 20 then
				flag = F_DOUBLE
			elseif toSq == self.ep and self.ep ~= 0 then
				flag = F_EP
			end
		end
		self:makeMove(encodeMove(fromSq, toSq, promo, flag))
		return true
	end

	function Board:moveToSan(m)
		local b = self.board
		local fromSq = band(m, 127)
		local toSq = extract(m, 7, 7)
		local promo = extract(m, 14, 3)
		local flag = extract(m, 17, 3)
		local pc = b[fromSq]
		local pt = abs(pc)
		local san
		if flag == F_OO then
			san = "O-O"
		elseif flag == F_OOO then
			san = "O-O-O"
		else
			local isCap = (b[toSq] ~= EMPTY) or (flag == F_EP)
			if pt == PAWN then
				san = isCap and (FILES[(fromSq - 2) % 10 + 1] .. "x" .. PureChess.sqToAlg(toSq)) or PureChess.sqToAlg(toSq)
				if promo ~= 0 then
					san = san .. "=" .. SAN_LETTER[promo]
				end
			else
				local ambig, sameFile, sameRank = false, false, false
				for _, lm in ipairs(self:legalMoves()) do
					local lf = band(lm, 127)
					if lf ~= fromSq and extract(lm, 7, 7) == toSq and b[lf] == pc then
						ambig = true
						if (lf - 2) % 10 == (fromSq - 2) % 10 then sameFile = true end
						if (lf - 22) // 10 == (fromSq - 22) // 10 then sameRank = true end
					end
				end
				local dis = ""
				if ambig then
					if not sameFile then
						dis = FILES[(fromSq - 2) % 10 + 1]
					elseif not sameRank then
						dis = tostring((fromSq - 22) // 10 + 1)
					else
						dis = PureChess.sqToAlg(fromSq)
					end
				end
				san = SAN_LETTER[pt] .. dis .. (isCap and "x" or "") .. PureChess.sqToAlg(toSq)
			end
		end
		self:makeMove(m)
		if self:inCheck() then
			san = san .. (#self:legalMoves() == 0 and "#" or "+")
		end
		self:undoMove()
		return san
	end

	function Board:evaluate()
		local b = self.board
		local mgW, mgB, egW, egB, phase = 0, 0, 0, 0, 0
		local bishW, bishB = 0, 0
		local wPCount, bPCount = 0, 0
		for f = 1, 8 do
			evalWMinR[f] = 8
			evalBMaxR[f] = -1
		end
		for i = 1, 64 do
			local sq = SQUARES[i]
			local pc = b[sq]
			if pc > 0 then
				local idx = PST_IDX_W[sq]
				mgW += MG_VAL[pc] + MG_PST[pc][idx]
				egW += EG_VAL[pc] + EG_PST[pc][idx]
				phase += PHASE_W[pc]
				if pc == BISHOP then
					bishW += 1
				elseif pc == PAWN then
					wPCount += 1
					evalWPawns[wPCount] = sq
					local fi = (sq - 2) % 10 + 1
					local r = (sq - 22) // 10
					if r < evalWMinR[fi] then evalWMinR[fi] = r end
				end
			elseif pc < 0 then
				local pt = -pc
				local idx = PST_IDX_B[sq]
				mgB += MG_VAL[pt] + MG_PST[pt][idx]
				egB += EG_VAL[pt] + EG_PST[pt][idx]
				phase += PHASE_W[pt]
				if pt == BISHOP then
					bishB += 1
				elseif pt == PAWN then
					bPCount += 1
					evalBPawns[bPCount] = sq
					local fi = (sq - 2) % 10 + 1
					local r = (sq - 22) // 10
					if r > evalBMaxR[fi] then evalBMaxR[fi] = r end
				end
			end
		end
		if bishW >= 2 then mgW += 30; egW += 45 end
		if bishB >= 2 then mgB += 30; egB += 45 end

		-- Passed-pawn bonus (zero-alloc via per-file min/max opposing rank arrays)
		for i = 1, wPCount do
			local sq = evalWPawns[i]
			local fi = (sq - 2) % 10 + 1
			local r = (sq - 22) // 10
			if (fi == 1 or evalBMaxR[fi - 1] <= r) and evalBMaxR[fi] <= r and (fi == 8 or evalBMaxR[fi + 1] <= r) then
				mgW += PASSED_MG[r] or 0
				egW += PASSED_EG[r] or 0
			end
		end
		for i = 1, bPCount do
			local sq = evalBPawns[i]
			local fi = (sq - 2) % 10 + 1
			local r = (sq - 22) // 10
			if (fi == 1 or evalWMinR[fi - 1] >= r) and evalWMinR[fi] >= r and (fi == 8 or evalWMinR[fi + 1] >= r) then
				local relR = 7 - r
				mgB += PASSED_MG[relR] or 0
				egB += PASSED_EG[relR] or 0
			end
		end

		-- Endgame mop-up: drive enemy king to corner & close king distance when winning
		if phase <= 6 then
			local rawEg = egW - egB
			if rawEg > 220 or rawEg < -220 then
				local winCol = (rawEg > 0) and 1 or -1
				local winK = self.kingSq[winCol]
				local loseK = self.kingSq[-winCol]
				if winK ~= 0 and loseK ~= 0 then
					local wf, wr = (winK - 2) % 10, (winK - 22) // 10
					local lf, lr = (loseK - 2) % 10, (loseK - 22) // 10
					local md = abs(wf - lf) + abs(wr - lr)
					local mopUp = CENTER_DIST[loseK] * 14 + (14 - md) * 6
					if winCol == 1 then
						egW += mopUp
					else
						egB += mopUp
					end
				end
			end
		end

		local mg = mgW - mgB
		local eg = egW - egB
		if phase > 24 then phase = 24 end
		local score = floor((mg * phase + eg * (24 - phase)) / 24)
		return score * self.side
	end

	function Board:hasNonPawnMaterial()
		local b = self.board
		local side = self.side
		for i = 1, 64 do
			local pc = b[SQUARES[i]]
			if pc ~= 0 and (pc > 0) == (side > 0) then
				local pt = abs(pc)
				if pt >= KNIGHT and pt <= QUEEN then
					return true
				end
			end
		end
		return false
	end

	-- Fixed-size Transposition Table (32,768 slots)
	local TT_SIZE = 32768
	local TT_MASK = TT_SIZE - 1
	local ttH1 = table.create(TT_SIZE, -1)
	local ttH2 = table.create(TT_SIZE, 0)
	local ttDepth = table.create(TT_SIZE, -1)
	local ttScore = table.create(TT_SIZE, 0)
	local ttFlag = table.create(TT_SIZE, 0) -- 1=EXACT, 2=LOWER, 3=UPPER
	local ttMove = table.create(TT_SIZE, 0)

	function PureChess.clearTT()
		for i = 1, TT_SIZE do
			ttH1[i] = -1
		end
	end

	local function fen4(fen)
		local p = string.split(fen, " ")
		return (p[1] or "") .. " " .. (p[2] or "w") .. " " .. (p[3] or "-") .. " " .. (p[4] or "-")
	end

	function PureChess.search(fen, maxDepth, timeBudget, cancelFn, recentUcis)
		local t0 = os.clock()
		local board = PureChess.new(fen)

		-- Opening book instant lookup
		local bookList = BOOK[fen4(fen)]
		if bookList and #bookList > 0 then
			local pick = bookList[math.random(1, #bookList)]
			local bm = board:moveFromUci(pick)
			if bm then
				return {
					best = pick,
					ponder = nil,
					evalCp = 25 * board.side,
					mate = nil,
					depth = 0,
					nodes = 0,
					ms = 1,
					pv = { pick },
					san = board:moveToSan(bm),
					source = "Book",
				}
			end
		end

		-- Precompute reversible game-history hashes so won endgames avoid 3-fold draws
		local histH1, histH2 = {}, {}
		local histCount = 0
		if type(recentUcis) == "table" then
			if type(recentUcis.h1) == "table" and type(recentUcis.h2) == "table" then
				for i = 1, #recentUcis.h1 do
					histCount += 1
					histH1[histCount] = recentUcis.h1[i]
					histH2[histCount] = recentUcis.h2[i]
				end
			elseif #recentUcis > 0 and board.halfmove > 0 then
				local hb = PureChess.new()
				local okReplay = true
				for i = 1, #recentUcis do
					if not hb:applyUciFast(recentUcis[i]) then
						okReplay = false
						break
					end
				end
				if okReplay and hb.h1 == board.h1 and hb.h2 == board.h2 then
					local startP = math.max(0, hb.ply - hb.halfmove)
					for p = startP, hb.ply - 1 do
						histCount += 1
						histH1[histCount] = hb.posH1[p]
						histH2[histCount] = hb.posH2[p]
					end
				end
			end
		end

		local deadline = t0 + (timeBudget or 0.55)
		local maxD = math.clamp(maxDepth or 6, 1, 10)
		local nodes = 0
		local aborted = false
		local lastYield = t0
		local killers1 = table.create(64, 0)
		local killers2 = table.create(64, 0)
		local history = {}
		local iterBestMove = 0
		local iterBestScore = -INF

		local function checkStop()
			if cancelFn and cancelFn() then
				aborted = true
				return true
			end
			local now = os.clock()
			if now >= deadline then
				aborted = true
				return true
			end
			if now - lastYield >= 0.012 then
				lastYield = now
				task.wait()
				if cancelFn and cancelFn() then
					aborted = true
					return true
				end
				if os.clock() >= deadline then
					aborted = true
					return true
				end
			end
			return false
		end

		local function scoreMove(m, ttM, ply)
			if m == ttM then return 10000000 end
			local toSq = extract(m, 7, 7)
			local promo = extract(m, 14, 3)
			local flag = extract(m, 17, 3)
			local cap = board.board[toSq]
			if cap ~= EMPTY or flag == F_EP then
				local victim = (flag == F_EP) and PAWN or abs(cap)
				local attacker = abs(board.board[band(m, 127)])
				return 1000000 + MVV_VAL[victim] * 10 - attacker
			end
			if promo ~= 0 then
				return 900000 + MVV_VAL[promo]
			end
			if m == killers1[ply] then return 800000 end
			if m == killers2[ply] then return 750000 end
			return history[band(m, 16383)] or 0
		end

		local function pickBest(moves, scores, startIdx, count)
			local bestI = startIdx
			local bestS = scores[startIdx]
			for j = startIdx + 1, count do
				if scores[j] > bestS then
					bestS = scores[j]
					bestI = j
				end
			end
			if bestI ~= startIdx then
				moves[startIdx], moves[bestI] = moves[bestI], moves[startIdx]
				scores[startIdx], scores[bestI] = scores[bestI], scores[startIdx]
			end
			return moves[startIdx]
		end

		local function qsearch(alpha, beta, ply)
			nodes += 1
			if band(nodes, 511) == 0 and checkStop() then
				return 0
			end
			if ply >= 60 then
				return board:evaluate()
			end
			local inChk = board:inCheck()
			if not inChk then
				local standPat = board:evaluate()
				if standPat >= beta then
					return beta
				end
				if standPat > alpha then
					alpha = standPat
				end
			end

			local moves = {}
			local cnt = board:genPseudo(moves, not inChk)
			if cnt == 0 then
				return inChk and (-MATE + ply) or alpha
			end
			local scores = table.create(cnt, 0)
			for i = 1, cnt do
				scores[i] = scoreMove(moves[i], 0, ply)
			end

			local side = board.side
			local legalCount = 0
			for i = 1, cnt do
				local m = pickBest(moves, scores, i, cnt)
				board:makeMove(m)
				if not board:isAttacked(board.kingSq[side], -side) then
					legalCount += 1
					local sc = -qsearch(-beta, -alpha, ply + 1)
					board:undoMove()
					if aborted then return 0 end
					if sc >= beta then return beta end
					if sc > alpha then alpha = sc end
				else
					board:undoMove()
				end
			end
			if inChk and legalCount == 0 then
				return -MATE + ply
			end
			return alpha
		end

		local function isRepetition()
			local curPly = board.ply
			local limit = math.max(0, curPly - board.halfmove)
			local ch1, ch2 = board.h1, board.h2
			for p = curPly - 2, limit, -2 do
				if board.posH1[p] == ch1 and board.posH2[p] == ch2 then
					return true
				end
			end
			if histCount > 0 then
				for i = 1, histCount do
					if histH1[i] == ch1 and histH2[i] == ch2 then
						return true
					end
				end
			end
			return false
		end

		local function negamax(depth, alpha, beta, ply, allowNull)
			nodes += 1
			if band(nodes, 511) == 0 and checkStop() then
				return 0
			end
			if ply >= 60 then
				return board:evaluate()
			end
			if ply > 0 and (board.halfmove >= 100 or isRepetition()) then
				return 0
			end

			local inChk = board:inCheck()
			if inChk then
				depth += 1
			end
			if depth <= 0 then
				return qsearch(alpha, beta, ply)
			end

			local origAlpha = alpha
			local slot = band(board.h1, TT_MASK) + 1
			local ttM = 0
			if ttH1[slot] == board.h1 and ttH2[slot] == board.h2 then
				ttM = ttMove[slot]
				if ply > 0 and ttDepth[slot] >= depth then
					local sc = ttScore[slot]
					if sc > MATE - 200 then sc -= ply
					elseif sc < -MATE + 200 then sc += ply end
					local fl = ttFlag[slot]
					if fl == 1 then return sc
					elseif fl == 2 and sc > alpha then alpha = sc
					elseif fl == 3 and sc < beta then beta = sc end
					if alpha >= beta then return sc end
				end
			end

			-- Null-Move Pruning
			if allowNull and not inChk and depth >= 3 and ply > 0 and board:hasNonPawnMaterial() then
				board:makeNull()
				local nullScore = -negamax(depth - 3, -beta, -beta + 1, ply + 1, false)
				board:undoNull()
				if aborted then return 0 end
				if nullScore >= beta then
					return beta
				end
			end

			local moves = {}
			local cnt = board:genPseudo(moves, false)
			local scores = table.create(cnt, 0)
			for i = 1, cnt do
				scores[i] = scoreMove(moves[i], ttM, ply)
			end

			local side = board.side
			local bestMove = 0
			local bestScore = -INF
			local legalCount = 0

			for i = 1, cnt do
				local m = pickBest(moves, scores, i, cnt)
				local toSq = extract(m, 7, 7)
				local isQuiet = (board.board[toSq] == EMPTY) and (extract(m, 14, 3) == 0) and (extract(m, 17, 3) ~= F_EP)

				board:makeMove(m)
				if not board:isAttacked(board.kingSq[side], -side) then
					legalCount += 1
					local sc
					if legalCount == 1 then
						sc = -negamax(depth - 1, -beta, -alpha, ply + 1, true)
					else
						-- Late Move Reduction + PVS
						local reduction = (depth >= 3 and legalCount >= 4 and isQuiet and not inChk and not board:inCheck()) and 1 or 0
						sc = -negamax(depth - 1 - reduction, -alpha - 1, -alpha, ply + 1, true)
						if sc > alpha and reduction > 0 and not aborted then
							sc = -negamax(depth - 1, -alpha - 1, -alpha, ply + 1, true)
						end
						if sc > alpha and sc < beta and not aborted then
							sc = -negamax(depth - 1, -beta, -alpha, ply + 1, true)
						end
					end
					board:undoMove()
					if aborted then return 0 end

					if sc > bestScore then
						bestScore = sc
						bestMove = m
						if ply == 0 then
							iterBestMove = m
							iterBestScore = sc
						end
					end
					if sc > alpha then
						alpha = sc
						if alpha >= beta then
							if isQuiet then
								killers2[ply] = killers1[ply]
								killers1[ply] = m
								local hk = band(m, 16383)
								history[hk] = math.min((history[hk] or 0) + depth * depth, 500000)
							end
							break
						end
					end
				else
					board:undoMove()
				end
			end

			if legalCount == 0 then
				return inChk and (-MATE + ply) or 0
			end

			if not aborted then
				local storeScore = bestScore
				if storeScore > MATE - 200 then storeScore += ply
				elseif storeScore < -MATE + 200 then storeScore -= ply end
				local fl = (bestScore <= origAlpha) and 3 or ((bestScore >= beta) and 2 or 1)
				ttH1[slot] = board.h1
				ttH2[slot] = board.h2
				ttDepth[slot] = depth
				ttScore[slot] = storeScore
				ttFlag[slot] = fl
				ttMove[slot] = bestMove
			end

			return bestScore
		end

		local function extractPv(maxLen)
			local pv = {}
			local seen = {}
			local pushed = 0
			for _ = 1, maxLen do
				local slot = band(board.h1, TT_MASK) + 1
				if ttH1[slot] ~= board.h1 or ttH2[slot] ~= board.h2 then break end
				local m = ttMove[slot]
				if m == 0 then break end
				local sig = tostring(board.h1) .. ":" .. tostring(board.h2)
				if seen[sig] then break end
				seen[sig] = true
				local valid = false
				for _, lm in ipairs(board:legalMoves()) do
					if lm == m then valid = true; break end
				end
				if not valid then break end
				pv[#pv + 1] = PureChess.moveToUci(m)
				board:makeMove(m)
				pushed += 1
			end
			for _ = 1, pushed do
				board:undoMove()
			end
			return pv
		end

		local legalRoot = board:legalMoves()
		if #legalRoot == 0 then
			return nil
		end

		local bestMove = legalRoot[1]
		local bestScore = 0
		local reachedDepth = 1

		-- Only 1 legal move? Still evaluate quickly at depth 2 for eval bar, then return
		local targetDepth = (#legalRoot == 1) and math.min(2, maxD) or maxD

		for d = 1, targetDepth do
			iterBestMove = 0
			iterBestScore = -INF
			local sc = negamax(d, -INF, INF, 0, true)
			if aborted then
				if iterBestMove ~= 0 then
					bestMove = iterBestMove
					bestScore = iterBestScore
				end
				break
			end
			if iterBestMove ~= 0 then
				bestMove = iterBestMove
			else
				local slot = band(board.h1, TT_MASK) + 1
				if ttH1[slot] == board.h1 and ttH2[slot] == board.h2 and ttMove[slot] ~= 0 then
					bestMove = ttMove[slot]
				end
			end
			bestScore = sc
			reachedDepth = d
			if abs(bestScore) > MATE - 200 then
				break
			end
			if os.clock() >= deadline then
				break
			end
		end

		local pv = extractPv(6)
		local bestUci = PureChess.moveToUci(bestMove)
		if pv[1] ~= bestUci then
			pv = { bestUci }
		end

		-- Convert score to White's perspective
		local whiteScore = bestScore * board.side
		local mateVal = nil
		if abs(whiteScore) > MATE - 200 then
			local pliesToMate = MATE - abs(whiteScore)
			local movesToMate = math.max(1, math.ceil(pliesToMate / 2))
			mateVal = (whiteScore > 0) and movesToMate or -movesToMate
		end

		return {
			best = bestUci,
			ponder = pv[2],
			evalCp = whiteScore,
			mate = mateVal,
			depth = reachedDepth,
			nodes = nodes,
			ms = math.floor((os.clock() - t0) * 1000),
			pv = pv,
			san = board:moveToSan(bestMove),
			source = "Luau",
		}
	end

	-- Plausible Human-Like Blunder / Weak-Play Picker (never touches main TT; ~4-12ms)
	function PureChess.pickHumanBlunder(fen, minDropCp, maxDropCp, opts)
		local t0 = os.clock()
		local board = PureChess.new(fen)
		local legal = board:legalMoves()
		local cnt = #legal
		if cnt == 0 then
			return nil
		end

		local mySide = board.side
		local oppSide = -mySide
		local minDrop = minDropCp or 250
		local maxDrop = maxDropCp or 650
		local allowMateIn1 = (type(opts) == "table" and opts.allowMateIn1 == true)
		local inCheckNow = board:inCheck()

		local totalPieces = 0
		for i = 1, 64 do
			if board.board[SQUARES[i]] ~= EMPTY then
				totalPieces += 1
			end
		end

		if cnt == 1 then
			local onlyM = legal[1]
			local onlyUci = PureChess.moveToUci(onlyM)
			local sc = board:evaluate() * mySide
			return {
				best = onlyUci,
				ponder = nil,
				evalCp = sc,
				mate = nil,
				depth = 1,
				ms = math.floor((os.clock() - t0) * 1000),
				pv = { onlyUci },
				san = board:moveToSan(onlyM),
				source = "FarmBlunder",
				blunderDropCp = 0,
				engineLabel = "Farm · Forced",
				engineKind = "farm",
			}
		end

		local nodes = 0
		local lastYield = t0
		local cands = {}
		local bestScore = -INF
		local oppBuf = {}
		local capBuf = {}

		for i = 1, cnt do
			local m = legal[i]
			local fromSq = band(m, 127)
			local toSq = extract(m, 7, 7)
			local flag = extract(m, 17, 3)
			local pc = board.board[fromSq]
			local pt = abs(pc)
			local isCap = (board.board[toSq] ~= EMPTY) or (flag == F_EP)
			local fromRank = (fromSq - 22) // 10
			local toRank = (toSq - 22) // 10
			local isAdvance = (mySide == 1 and toRank > fromRank) or (mySide == -1 and toRank < fromRank)
			local isEdgeRook = (pt == ROOK) and (not isCap) and (fromRank == toRank) and (fromRank == 0 or fromRank == 7)

			board:makeMove(m)
			local givesCheck = board:inCheck()

			local oppCnt = board:genPseudo(oppBuf, false)
			local oppLegal = 0
			local worstForMe = INF
			local allowsMate1 = false

			for j = 1, oppCnt do
				local r = oppBuf[j]
				board:makeMove(r)
				if not board:isAttacked(board.kingSq[oppSide], mySide) then
					oppLegal += 1
					nodes += 1
					local scoreForMe
					if board:inCheck() then
						local myReplies = board:legalMoves()
						if #myReplies == 0 then
							allowsMate1 = true
							scoreForMe = -MATE + 2
						else
							scoreForMe = board:evaluate()
						end
					else
						scoreForMe = board:evaluate()
						local cCnt = board:genPseudo(capBuf, true)
						for k = 1, cCnt do
							local cm = capBuf[k]
							board:makeMove(cm)
							if not board:isAttacked(board.kingSq[mySide], oppSide) then
								local recScore = -board:evaluate()
								if recScore > scoreForMe then
									scoreForMe = recScore
								end
							end
							board:undoMove()
						end
					end
					if scoreForMe < worstForMe then
						worstForMe = scoreForMe
					end
				end
				board:undoMove()
				if band(nodes, 1023) == 0 then
					local now = os.clock()
					if now - lastYield >= 0.012 then
						lastYield = now
						task.wait()
					end
				end
			end

			local deliversMate = false
			if oppLegal == 0 then
				if givesCheck then
					deliversMate = true
					worstForMe = MATE - 1
				else
					worstForMe = 0
				end
			end
			board:undoMove()

			if worstForMe > bestScore then
				bestScore = worstForMe
			end
			cands[#cands + 1] = {
				m = m,
				score = worstForMe,
				allowsMate1 = allowsMate1,
				deliversMate = deliversMate,
				pt = pt,
				flag = flag,
				isCap = isCap,
				givesCheck = givesCheck,
				isAdvance = isAdvance,
				isEdgeRook = isEdgeRook,
			}
		end

		local midDrop = (minDrop + maxDrop) * 0.5
		local dropSpan = math.max(80, maxDrop - minDrop)
		for _, c in ipairs(cands) do
			local drop = math.max(0, bestScore - c.score)
			c.drop = drop
			local p = 0
			if c.pt == KING and c.flag ~= F_OO and c.flag ~= F_OOO and totalPieces > 12 and not inCheckNow then
				p -= 400
			end
			if c.isEdgeRook then
				p -= 120
			end
			if drop > 950 then
				p -= 80
			end
			if c.isAdvance then
				p += 80
			end
			if c.isCap or c.givesCheck then
				p += 70
			end
			if c.pt == PAWN or c.pt == KNIGHT or c.pt == BISHOP or c.pt == QUEEN then
				p += 45
			end
			p += 50 * math.max(0, 1 - abs(drop - midDrop) / dropSpan)
			c.plaus = p
		end

		local function pickFromPool(pool)
			if #pool == 0 then
				return nil
			end
			table.sort(pool, function(a, b)
				return a.plaus > b.plaus
			end)
			local topN = math.min(#pool, 3)
			local weights = { 55, 30, 15 }
			local totalW = 0
			for idx = 1, topN do
				totalW += weights[idx]
			end
			local roll = math.random() * totalW
			local acc = 0
			for idx = 1, topN do
				acc += weights[idx]
				if roll <= acc then
					return pool[idx]
				end
			end
			return pool[1]
		end

		local pool1, pool2, pool3, pool4 = {}, {}, {}, {}
		for _, c in ipairs(cands) do
			if not c.deliversMate then
				pool4[#pool4 + 1] = c
				if not c.allowsMate1 and c.drop >= minDrop and c.drop <= maxDrop then
					pool1[#pool1 + 1] = c
				elseif not c.allowsMate1 and c.drop >= 130 and c.drop <= 880 then
					pool2[#pool2 + 1] = c
				end
				if (allowMateIn1 or not c.allowsMate1) and c.drop >= 50 then
					pool3[#pool3 + 1] = c
				end
			end
		end

		local picked = pickFromPool(pool1) or pickFromPool(pool2) or pickFromPool(pool3)
		if not picked then
			if #pool4 > 0 then
				table.sort(pool4, function(a, b)
					return a.score < b.score
				end)
				picked = pool4[1]
			else
				picked = cands[1]
			end
		end

		local bestUci = PureChess.moveToUci(picked.m)
		local whiteScore = picked.score * mySide
		local mateVal = nil
		if abs(whiteScore) > MATE - 200 then
			local pliesToMate = MATE - abs(whiteScore)
			local movesToMate = math.max(1, math.ceil(pliesToMate / 2))
			mateVal = (whiteScore > 0) and movesToMate or -movesToMate
		end

		return {
			best = bestUci,
			ponder = nil,
			evalCp = whiteScore,
			mate = mateVal,
			depth = 2,
			ms = math.floor((os.clock() - t0) * 1000),
			pv = { bestUci },
			san = board:moveToSan(picked.m),
			source = "FarmBlunder",
			blunderDropCp = picked.drop,
			engineLabel = string.format("Farm · Blunder (-%dcp)", picked.drop),
			engineKind = "farm",
		}
	end
end


local function isStockfishSource(src)
	return src == "VpsSF" or src == "Stockfish" or src == "LocalSF"
end

local function enrichMoveInfo(fen, res)
	if not res or type(res.best) ~= "string" or #res.best < 4 then
		return nil
	end
	local board = PureChess.new(fen)
	local m = board:moveFromUci(res.best)
	if not m then
		return nil
	end
	res.fromSq = PureChess.algToIndex64(string.sub(res.best, 1, 2))
	res.toSq = PureChess.algToIndex64(string.sub(res.best, 3, 4))
	local promoCh = string.lower(string.sub(res.best, 5, 5))
	local promoMap = { q = 5, r = 4, b = 3, n = 2 }
	res.promo = promoMap[promoCh] or 0
	res.promoChar = promoCh ~= "" and string.upper(promoCh) or nil
	res.san = res.san or board:moveToSan(m)
	res.isCapture = (type(res.san) == "string" and string.find(res.san, "x", 1, true) ~= nil)

	if type(res.ponder) == "string" and #res.ponder >= 4 then
		res.ponderFrom = PureChess.algToIndex64(string.sub(res.ponder, 1, 2))
		res.ponderTo = PureChess.algToIndex64(string.sub(res.ponder, 3, 4))
	else
		res.ponderFrom = nil
		res.ponderTo = nil
	end
	return res
end

-- Non-blocking HTTP request with hard timeout + cancel check (prevents Stockfish hangs!)
local function httpRequestWithTimeout(opts, timeoutSec, cancelFn)
	if type(httpRequest) ~= "function" then
		return false, "no_http"
	end
	local box = { done = false, ok = false, res = nil }
	task.spawn(function()
		local ok, res = pcall(httpRequest, opts)
		box.ok = ok
		box.res = res
		box.done = true
	end)
	local deadline = os.clock() + (timeoutSec or 2.6)
	while not box.done do
		if (not STATE.Alive) or (cancelFn and cancelFn()) then
			return false, "cancelled"
		end
		if os.clock() >= deadline then
			return false, "timeout"
		end
		task.wait(0.03)
	end
	return box.ok, box.res
end

local function hasVpsConfigured()
	return type(CONFIG.VpsApiUrl) == "string" and string.match(CONFIG.VpsApiUrl, "^https?://.+") ~= nil
end

local function queryVpsStockfish(fen, depth, movetimeMs, multipv, timeoutSec, cancelFn, reqOpts)
	if type(httpRequest) ~= "function" then
		return nil, "no_http"
	end
	if not hasVpsConfigured() then
		return nil, "no_vps"
	end
	if os.clock() < STATE.VpsCooldownUntil then
		return nil, "vps_cooldown"
	end
	local isSpeculative = (type(reqOpts) == "table" and reqOpts.speculative == true)
	local noPenalty = isSpeculative or (type(reqOpts) == "table" and reqOpts.noPenalty == true)

	local base = string.gsub(CONFIG.VpsApiUrl, "/+$", "")
	local d = math.clamp(depth or 15, 1, 22)
	local mt = math.clamp(math.floor(movetimeMs or 280), 0, 3000)
	local mpv = math.clamp(math.floor(multipv or 1), 1, 3)
	local t0 = os.clock()
	local url = base .. "/eval?fen=" .. HttpService:UrlEncode(fen) .. "&depth=" .. tostring(d) .. "&multipv=" .. tostring(mpv)
	if mt > 0 then
		url = url .. "&movetime=" .. tostring(mt)
	end
	if isSpeculative then
		url = url .. "&speculative=1"
	end
	local headers = { ["Accept"] = "application/json" }
	if type(CONFIG.VpsApiKey) == "string" and CONFIG.VpsApiKey ~= "" then
		headers["X-Api-Key"] = CONFIG.VpsApiKey
	end

	local ok, res = httpRequestWithTimeout({
		Url = url,
		Method = "GET",
		Headers = headers,
	}, timeoutSec or 2.0, cancelFn)
	local ms = math.floor((os.clock() - t0) * 1000)

	if res == "cancelled" then
		return nil, "cancelled"
	end
	if not ok or type(res) ~= "table" or not res.Success or res.StatusCode ~= 200 then
		if not noPenalty then
			STATE.VpsFailStreak += 1
			if STATE.VpsFailStreak >= 2 then
				STATE.VpsCooldownUntil = os.clock() + 12
			end
		end
		return nil, tostring(res)
	end
	local dok, data = pcall(HttpService.JSONDecode, HttpService, res.Body or "")
	if not dok or type(data) ~= "table" or data.success ~= true then
		if dok and type(data) == "table" and data.preempted == true then
			return nil, "preempted"
		end
		if not noPenalty then
			STATE.VpsFailStreak += 1
			if STATE.VpsFailStreak >= 2 then
				STATE.VpsCooldownUntil = os.clock() + 12
			end
		end
		return nil, "bad_json"
	end
	local bestUci = (type(data.best) == "string" and #data.best >= 4) and data.best
		or string.match(tostring(data.bestmove or ""), "bestmove%s+([a-h][1-8][a-h][1-8][qrbn]?)")
	if not bestUci then
		return nil, "no_move"
	end
	if not noPenalty then
		STATE.VpsFailStreak = 0
		STATE.VpsCooldownUntil = 0
	end

	local ponderUci = (type(data.ponder) == "string" and #data.ponder >= 4) and data.ponder
		or string.match(tostring(data.bestmove or ""), "ponder%s+([a-h][1-8][a-h][1-8][qrbn]?)")
	local pv = {}
	if type(data.pv) == "table" and #data.pv > 0 then
		for i = 1, math.min(#data.pv, 6) do
			pv[i] = tostring(data.pv[i])
		end
	elseif type(data.continuation) == "string" then
		for mv in string.gmatch(data.continuation, "%S+") do
			pv[#pv + 1] = mv
			if #pv >= 6 then break end
		end
	end
	if #pv == 0 then pv[1] = bestUci end
	if not ponderUci and pv[2] then ponderUci = pv[2] end

	local mateVal = tonumber(data.mate)
	local evalCp = tonumber(data.evalCp)
	if not evalCp then
		local evPawns = tonumber(data.evaluation)
		evalCp = evPawns and math.floor(evPawns * 100 + 0.5) or (mateVal and (mateVal > 0 and 29000 or -29000) or 0)
	end
	local engName = (type(data.engine) == "string" and data.engine ~= "") and data.engine or "Stockfish 19"

	local lines = nil
	if type(data.lines) == "table" and #data.lines >= 1 then
		lines = {}
		for i = 1, math.min(#data.lines, 3) do
			local ln = data.lines[i]
			if type(ln) == "table" and type(ln.best) == "string" and #ln.best >= 4 then
				local lpv = {}
				if type(ln.pv) == "table" then
					for j = 1, math.min(#ln.pv, 6) do
						lpv[j] = tostring(ln.pv[j])
					end
				end
				if #lpv == 0 then lpv[1] = ln.best end
				table.insert(lines, {
					rank = tonumber(ln.rank) or i,
					best = ln.best,
					ponder = (type(ln.ponder) == "string" and #ln.ponder >= 4) and ln.ponder or lpv[2],
					evalCp = tonumber(ln.evalCp) or 0,
					mate = tonumber(ln.mate),
					depth = tonumber(ln.depth) or d,
					pv = lpv,
				})
			end
		end
	end

	return enrichMoveInfo(fen, {
		best = bestUci,
		ponder = ponderUci,
		evalCp = evalCp,
		mate = mateVal,
		depth = tonumber(data.depth) or d,
		ms = ms,
		pv = pv,
		lines = lines,
		pvGapCp = tonumber(data.pvGapCp),
		multipv = tonumber(data.multipv) or (lines and #lines or 1),
		source = "VpsSF",
		engineName = engName,
	})
end

local function queryStockfishOnline(fen, depth, timeoutSec, cancelFn)
	if type(httpRequest) ~= "function" then
		return nil, "no_http"
	end
	if os.clock() < STATE.SfCooldownUntil then
		return nil, "cooldown"
	end
	local d = math.clamp(depth or 12, 1, 15)
	local t0 = os.clock()
	local url = "https://stockfish.online/api/s/v2.php?fen=" .. HttpService:UrlEncode(fen) .. "&depth=" .. tostring(d)
	local ok, res = httpRequestWithTimeout({
		Url = url,
		Method = "GET",
		Headers = { ["Accept"] = "application/json" },
	}, timeoutSec or 2.4, cancelFn)
	local ms = math.floor((os.clock() - t0) * 1000)

	if res == "cancelled" then
		return nil, "cancelled"
	end
	if not ok or type(res) ~= "table" or not res.Success or res.StatusCode ~= 200 then
		STATE.SfFailStreak += 1
		if STATE.SfFailStreak >= 2 then
			STATE.SfCooldownUntil = os.clock() + 15
		end
		return nil, tostring(res)
	end
	local dok, data = pcall(HttpService.JSONDecode, HttpService, res.Body or "")
	if not dok or type(data) ~= "table" or data.success ~= true then
		STATE.SfFailStreak += 1
		if STATE.SfFailStreak >= 2 then
			STATE.SfCooldownUntil = os.clock() + 12
		end
		return nil, "bad_json"
	end
	local bestStr = tostring(data.bestmove or "")
	local bestUci = string.match(bestStr, "bestmove%s+([a-h][1-8][a-h][1-8][qrbn]?)")
	if not bestUci then
		return nil, "no_move"
	end
	STATE.SfFailStreak = 0
	STATE.SfCooldownUntil = 0

	local ponderUci = string.match(bestStr, "ponder%s+([a-h][1-8][a-h][1-8][qrbn]?)")
	local pv = {}
	if type(data.continuation) == "string" then
		for mv in string.gmatch(data.continuation, "%S+") do
			pv[#pv + 1] = mv
			if #pv >= 6 then break end
		end
	end
	if #pv == 0 then pv[1] = bestUci end
	if not ponderUci and pv[2] then ponderUci = pv[2] end

	local mateVal = tonumber(data.mate)
	local evalCp = tonumber(data.evaluation)
	evalCp = evalCp and math.floor(evalCp * 100 + 0.5) or (mateVal and (mateVal > 0 and 29000 or -29000) or 0)

	return enrichMoveInfo(fen, {
		best = bestUci,
		ponder = ponderUci,
		evalCp = evalCp,
		mate = mateVal,
		depth = d,
		ms = ms,
		pv = pv,
		source = "Stockfish",
	})
end


-- ============================================================================
-- 3B. LOCAL WS + GM MOVE SHAPER + HYBRID ENGINE ROUTER
-- ============================================================================
local function fen4Key(fen)
	local a, b, c, d = string.match(fen or "", "^(%S+)%s+(%S+)%s+(%S+)%s+(%S+)")
	if not a then return fen or "" end
	return a .. " " .. b .. " " .. c .. " " .. d
end

local function cachePut(key, val)
	if STATE.Cache[key] == nil then
		table.insert(STATE.CacheOrder, key)
		while #STATE.CacheOrder > STATE.CacheMax do
			local old = table.remove(STATE.CacheOrder, 1)
			STATE.Cache[old] = nil
		end
	end
	STATE.Cache[key] = val
end

local function countFenPieces(fen)
	local placement = string.match(fen or "", "^(%S+)") or ""
	local n = 0
	for i = 1, #placement do
		local b = string.byte(placement, i)
		if (b >= 65 and b <= 90) or (b >= 97 and b <= 122) then
			n = n + 1
		end
	end
	return n
end

local function queryLocalWs(fen, depth, cancelFn)
	if not wsLibrary or type(wsLibrary.connect) ~= "function" then
		return nil, "no_ws"
	end
	if not STATE.WsConn then
		local ok, conn = pcall(wsLibrary.connect, CONFIG.LocalWsUrl)
		if not ok or not conn then
			return nil, "ws_connect_failed"
		end
		STATE.WsConn = conn
	end
	local conn = STATE.WsConn
	local t0 = os.clock()
	local done, reply = false, nil
	local msgConn
	pcall(function()
		msgConn = conn.OnMessage:Connect(function(msg)
			reply = msg
			done = true
		end)
		conn:Send(HttpService:JSONEncode({ fen = fen, depth = depth or CONFIG.StockfishDepth }))
	end)
	local deadline = os.clock() + 3.0
	while not done do
		if (not STATE.Alive) or (cancelFn and cancelFn()) then
			if msgConn then pcall(function() msgConn:Disconnect() end) end
			return nil, "cancelled"
		end
		if os.clock() >= deadline then
			if msgConn then pcall(function() msgConn:Disconnect() end) end
			return nil, "timeout"
		end
		task.wait(0.03)
	end
	if msgConn then pcall(function() msgConn:Disconnect() end) end
	local dok, data = pcall(HttpService.JSONDecode, HttpService, tostring(reply or ""))
	if not dok or type(data) ~= "table" or type(data.best) ~= "string" then
		return nil, "bad_ws_json"
	end
	return enrichMoveInfo(fen, {
		best = data.best,
		ponder = data.ponder,
		evalCp = tonumber(data.evalCp) or 0,
		mate = tonumber(data.mate),
		depth = tonumber(data.depth) or depth or 15,
		ms = math.floor((os.clock() - t0) * 1000),
		pv = type(data.pv) == "table" and data.pv or { data.best },
		source = "LocalSF",
	})
end

local GM_STYLE_PROFILES = {
	SuperGM = { openGap = 25, midGap = 26, winGap = 45, endGap = 18, p2Close = 0.36, p3Close = 0.09, p2Med = 0.20, openW = { 56, 30, 14 } },
	GM = { openGap = 38, midGap = 52, winGap = 78, endGap = 30, p2Close = 0.50, p3Close = 0.16, p2Med = 0.34, openW = { 44, 34, 22 } },
	Master = { openGap = 52, midGap = 85, winGap = 115, endGap = 48, p2Close = 0.58, p3Close = 0.24, p2Med = 0.42, openW = { 36, 36, 28 } },
}

local function isEdgePawnPush(uci)
	return uci == "a2a3" or uci == "a2a4" or uci == "h2h3" or uci == "h2h4"
		or uci == "a7a6" or uci == "a7a5" or uci == "h7h6" or uci == "h7h5"
end

-- Ported from RoChess applyGmMoveShaper: proper side perspective, opening repertoire weights,
-- phase-aware centipawn gaps, defense tightening, edge-pawn avoidance, and eval-floor guards.
local function applyGmMoveShaper(fen, rawRes, ply, isMyTurn)
	if not rawRes then return nil end
	local out = table.clone(rawRes)
	local baseName = (rawRes.source == "VpsSF") and ((rawRes.engineName or "Stockfish 19") .. " VPS")
		or (rawRes.engineName or rawRes.source or "Stockfish")

	local effStyle = CONFIG.PlayStyle or "GM"
	local prof = GM_STYLE_PROFILES[effStyle]
	if not prof or not isMyTurn then
		out.gmRank = 1
		out.gmLossCp = 0
		out.engineKind = (rawRes.source == "VpsSF") and "vpssf" or (rawRes.engineKind or "stockfish")
		out.engineLabel = string.format("%s · %s (PV1)", baseName, effStyle)
		return out
	end

	local fenParts = string.split(fen, " ")
	local side = (fenParts[2] == "b") and -1 or 1
	local pv1 = (type(rawRes.lines) == "table" and rawRes.lines[1]) or nil
	local rawTopCp = (pv1 and pv1.evalCp) or rawRes.evalCp or 0
	local myEval1 = rawTopCp * side

	-- Ensure pvGapCp is populated even when the server omits it
	if out.pvGapCp == nil and type(rawRes.lines) == "table" and rawRes.lines[2] and pv1 then
		local ln2 = rawRes.lines[2]
		if pv1.mate == nil and ln2.mate == nil then
			out.pvGapCp = math.max(0, myEval1 - ((ln2.evalCp or 0) * side))
		end
	end

	if type(rawRes.lines) ~= "table" or #rawRes.lines < 2 or not pv1 then
		out.gmRank = 1
		out.gmLossCp = 0
		out.engineKind = "gm"
		out.engineLabel = string.format("%s · %s (PV1)", baseName, effStyle)
		return out
	end

	-- Never deviate from forced mate sequences
	if pv1.mate ~= nil then
		out.gmRank = 1
		out.gmLossCp = 0
		out.engineKind = "gm"
		out.engineLabel = string.format("%s · %s (PV1)", baseName, effStyle)
		return out
	end

	local curPly = tonumber(ply) or 0
	local totalPieces = countFenPieces(fen)

	local function getGap(ln)
		if not ln or ln.mate ~= nil then
			return 99999
		end
		return math.max(0, myEval1 - ((ln.evalCp or 0) * side))
	end

	-- Eval-floor guard: never throw away a winning position or blunder into a lost game
	local function isSafeCandidate(ln)
		if not ln or ln.mate ~= nil then
			return false
		end
		local candEval = (ln.evalCp or 0) * side
		if myEval1 >= 150 and candEval < 60 then
			return false
		end
		if myEval1 >= -60 and candEval < -160 then
			return false
		end
		return true
	end

	local pv2 = rawRes.lines[2]
	local pv3 = rawRes.lines[3]
	local gap2 = getGap(pv2)
	local gap3 = getGap(pv3)
	local picked = pv1
	local pickedGap = 0

	if curPly <= 7 then
		-- Opening repertoire diversity (e4/d4/Nf3/c4, Sicilian/e5/Caro-Kann/etc.)
		local cands = { { ln = pv1, w = prof.openW[1], g = 0 } }
		if pv2 and gap2 <= prof.openGap and isSafeCandidate(pv2) then
			table.insert(cands, { ln = pv2, w = prof.openW[2], g = gap2 })
		end
		if pv3 and gap3 <= prof.openGap and isSafeCandidate(pv3) then
			table.insert(cands, { ln = pv3, w = prof.openW[3], g = gap3 })
		end
		local totalW = 0
		for _, c in ipairs(cands) do totalW += c.w end
		local roll = math.random() * totalW
		local acc = 0
		for _, c in ipairs(cands) do
			acc += c.w
			if roll <= acc then
				picked = c.ln
				pickedGap = c.g
				break
			end
		end
	else
		local maxGap = (totalPieces <= (CONFIG.EndgamePieces or 10)) and prof.endGap
			or ((myEval1 >= 180) and prof.winGap or prof.midGap)
		if myEval1 < -120 then
			-- Tighten precision while defending so we don't collapse
			maxGap = math.max(10, math.floor(maxGap * 0.5))
		end

		local closeCut = math.max(6, math.floor(maxGap * 0.40))
		local medCut = math.max(closeCut + 2, math.floor(maxGap * 0.72))

		if pv2 and gap2 <= maxGap and isSafeCandidate(pv2) then
			local r = math.random()
			local edgeBonus = (gap2 <= closeCut and isEdgePawnPush(pv1.best) and not isEdgePawnPush(pv2.best)) and 0.16 or 0
			local pv3Ok = pv3 and isSafeCandidate(pv3)
			if gap2 <= closeCut then
				local p3 = (pv3Ok and gap3 <= math.min(maxGap, medCut)) and prof.p3Close or 0
				local p2 = math.min(0.70, prof.p2Close + edgeBonus)
				if r < p3 then
					picked, pickedGap = pv3, gap3
				elseif r < p3 + p2 then
					picked, pickedGap = pv2, gap2
				end
			elseif gap2 <= medCut then
				local p3 = (pv3Ok and gap3 <= maxGap) and (prof.p3Close * 0.55) or 0
				local p2 = math.min(0.56, prof.p2Med + edgeBonus)
				if r < p3 then
					picked, pickedGap = pv3, gap3
				elseif r < p3 + p2 then
					picked, pickedGap = pv2, gap2
				end
			else
				if r < (prof.p2Med * 0.55) then
					picked, pickedGap = pv2, gap2
				end
			end
		end
	end

	if picked.rank and picked.rank > 1 then
		out.best = picked.best
		out.ponder = picked.ponder
		out.evalCp = picked.evalCp
		out.mate = picked.mate
		out.pv = picked.pv
		out.san = nil
		out.ponderFrom = nil
		out.ponderTo = nil
		out = enrichMoveInfo(fen, out) or out
		out.gmRank = picked.rank
		out.gmLossCp = pickedGap
		out.engineLabel = string.format("%s · %s (PV%d -%dcp)", baseName, effStyle, picked.rank, pickedGap)
		out.engineKind = "gm"
	else
		out.gmRank = 1
		out.gmLossCp = 0
		out.engineLabel = string.format("%s · %s (PV1)", baseName, effStyle)
		out.engineKind = "gm"
	end
	return out
end

local function solvePosition(fen, recentUcis, gen, myClockMs, isMyTurn)
	local f4 = fen4Key(fen)
	local wantMultiPv = 1
	if (CONFIG.PlayStyle or "GM") ~= "Full" and not CONFIG.TimerBlitz then
		if type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 12000 then
			wantMultiPv = 1
		elseif type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 25000 then
			wantMultiPv = 2
		else
			wantMultiPv = 3
		end
	end
	local cacheGroup = (wantMultiPv >= 3) and "sf3" or ((wantMultiPv == 2) and "sf2" or "sf")
	local ckey = f4 .. "|" .. CONFIG.EngineMode .. "|" .. cacheGroup
	local plyNow = type(recentUcis) == "table" and #recentUcis or 0
	if STATE.Cache[ckey] then
		local cached = STATE.Cache[ckey]
		if cached.source == "VpsSF" and isMyTurn then
			return applyGmMoveShaper(fen, cached, plyNow, true)
		end
		return cached
	end
	local cancelFn = function()
		return (not STATE.Alive) or STATE.SearchGen ~= gen
	end
	local mode = CONFIG.EngineMode
	local depth = math.clamp(CONFIG.StockfishDepth or 15, 8, 18)
	local lowClock = (type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 15000) or CONFIG.TimerBlitz or CONFIG.TimerFast
	local res = nil

	if mode == "LocalWS" then
		res = queryLocalWs(fen, depth, cancelFn)
		if res then res.engineKind = "localws" end
	elseif mode == "Hybrid" or mode == "Stockfish" then
		if hasVpsConfigured() and os.clock() >= STATE.VpsCooldownUntil then
			local mt = lowClock and 120 or (wantMultiPv == 3 and 300 or (wantMultiPv == 2 and 120 or 260))
			local dReq = lowClock and math.min(depth, 14) or depth
			local timeout = lowClock and 1.35 or 2.4
			res = queryVpsStockfish(fen, dReq, mt, lowClock and 1 or wantMultiPv, timeout, cancelFn)
			if res then
				res.engineKind = (CONFIG.PlayStyle == "Full") and "vpssf" or "gm"
			end
		end
		if not res and not cancelFn() and os.clock() >= STATE.SfCooldownUntil then
			res = queryStockfishOnline(fen, math.min(depth, 15), 2.4, cancelFn)
			if res then res.engineKind = "stockfish" end
		end
	end

	if not res and not cancelFn() and mode ~= "Stockfish" then
		local budget = lowClock and 0.20 or math.clamp(CONFIG.LuauTimeBudget or 0.55, 0.15, 2.0)
		local ld = lowClock and math.min(CONFIG.LuauMaxDepth or 6, 4) or math.clamp(CONFIG.LuauMaxDepth or 6, 3, 8)
		local okL, lres = pcall(PureChess.search, fen, ld, budget, cancelFn, recentUcis)
		if okL and type(lres) == "table" and lres.best then
			res = enrichMoveInfo(fen, {
				best = lres.best,
				ponder = lres.ponder,
				evalCp = lres.evalCp or 0,
				mate = lres.mate,
				depth = lres.depth or ld,
				ms = lres.ms or 0,
				pv = lres.pv or { lres.best },
				source = "PureChess",
				engineName = "Luau Engine",
				engineKind = (mode == "Luau") and "luau" or "fallback",
			})
		end
	elseif not res and not cancelFn() then
		-- Fallback even in Stockfish mode if network is down
		local okL, lres = pcall(PureChess.search, fen, 4, 0.35, cancelFn, recentUcis)
		if okL and type(lres) == "table" and lres.best then
			res = enrichMoveInfo(fen, {
				best = lres.best,
				ponder = lres.ponder,
				evalCp = lres.evalCp or 0,
				mate = lres.mate,
				depth = lres.depth or 4,
				ms = lres.ms or 0,
				pv = lres.pv or { lres.best },
				source = "PureChess",
				engineName = "Luau Fallback",
				engineKind = "fallback",
			})
		end
	end

	if res and not cancelFn() then
		cachePut(ckey, res)
		if res.source == "VpsSF" and isMyTurn then
			return applyGmMoveShaper(fen, res, plyNow, true)
		end
	end
	return res
end

-- ============================================================================
-- 4. CHESSBOX [UPD 3] NATIVE ADAPTER (Board2DApi + Live Tables + Exact SAN->FEN)
-- ============================================================================
local PIECE_FEN_CHAR = { [1] = "P", [2] = "N", [3] = "B", [4] = "R", [5] = "Q", [6] = "K" }

local function findTablesDictFromCallback(cb)
	if type(cb) ~= "function" then return nil end
	local ok, ups = pcall(getupvalues, cb)
	if not ok or type(ups) ~= "table" then return nil end
	for _, v in pairs(ups) do
		if type(v) == "table" then
			local hits = 0
			for _, entry in pairs(v) do
				if type(entry) == "table" and rawget(entry, "board") ~= nil and rawget(entry, "sq") ~= nil and rawget(entry, "data") ~= nil then
					hits = hits + 1
					if hits >= 2 then
						return v
					end
				end
			end
		end
	end
	return nil
end

local function connectToChessBox()
	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	if not pg then return false end
	local api = pg:FindFirstChild("Board2DApi")
	if not api or not api:IsA("BindableFunction") then return false end
	STATE.Api = api
	if type(getcallbackvalue) == "function" then
		local ok, cb = pcall(getcallbackvalue, api, "OnInvoke")
		if ok and type(cb) == "function" then
			STATE.Tables = findTablesDictFromCallback(cb)
		end
	end
	return true
end

local function getActiveMatchState()
	local api = STATE.Api
	if not api or not api.Parent then
		if not connectToChessBox() then return nil end
		api = STATE.Api
	end
	local ok, st = pcall(api.Invoke, api, "state")
	if not ok or type(st) ~= "table" then return nil end
	if not st.id or st.status ~= "playing" then return nil end
	local t = STATE.Tables and STATE.Tables[st.id] or nil
	return st, t
end

local function boardMatchesGameBoard(pcBoard, gameBoard)
	if type(gameBoard) ~= "table" then return false end
	local b = pcBoard.board
	for rank = 0, 7 do
		for file = 0, 7 do
			local idx64 = rank * 8 + file + 1
			local sq120 = 22 + file + rank * 10
			if (b[sq120] or 0) ~= (gameBoard[idx64] or 0) then
				return false
			end
		end
	end
	return true
end

local function stripSanDecor(s)
	s = tostring(s or "")
	s = string.gsub(s, "[+#!?]+$", "")
	s = string.gsub(s, "^%s+", "")
	s = string.gsub(s, "%s+$", "")
	s = string.gsub(s, "0%-0%-0", "O-O-O")
	s = string.gsub(s, "0%-0", "O-O")
	return s
end

local function buildFallbackFen(gameBoard, turn, ply)
	local ranks = {}
	for rank = 7, 0, -1 do
		local row = ""
		local emp = 0
		for file = 0, 7 do
			local pc = gameBoard[rank * 8 + file + 1] or 0
			if pc == 0 then
				emp = emp + 1
			else
				if emp > 0 then
					row = row .. tostring(emp)
					emp = 0
				end
				local ch = PIECE_FEN_CHAR[math.abs(pc)] or "p"
				row = row .. (pc > 0 and ch or string.lower(ch))
			end
		end
		if emp > 0 then row = row .. tostring(emp) end
		ranks[#ranks + 1] = row
	end
	local side = (turn == -1) and "b" or "w"
	local cs = ""
	if gameBoard[5] == 6 then
		if gameBoard[8] == 4 then cs = cs .. "K" end
		if gameBoard[1] == 4 then cs = cs .. "Q" end
	end
	if gameBoard[61] == -6 then
		if gameBoard[64] == -4 then cs = cs .. "k" end
		if gameBoard[57] == -4 then cs = cs .. "q" end
	end
	if cs == "" then cs = "-" end
	local fullmove = math.max(1, math.floor((ply or 0) / 2) + 1)
	return table.concat(ranks, "/") .. " " .. side .. " " .. cs .. " - 0 " .. tostring(fullmove)
end

local function buildExactPosition(st, t)
	local d = (t and type(t.data) == "table") and t.data or st
	local gameBoard = d.board or st.board
	local turn = d.turn or st.turn or 1
	local ply = tonumber(d.ply or st.ply) or 0
	local sanList = d.san or st.san
	local recentUcis = {}

	if type(sanList) == "table" and #sanList > 0 then
		local ok, fen, ucis = pcall(function()
			local b = PureChess.new()
			local list = {}
			for i = 1, #sanList do
				local want = stripSanDecor(sanList[i])
				local matched = nil
				local legal = b:legalMoves()
				for _, m in ipairs(legal) do
					if stripSanDecor(b:moveToSan(m)) == want then
						matched = m
						break
					end
				end
				if not matched then return nil end
				list[#list + 1] = PureChess.moveToUci(matched)
				b:makeMove(matched)
			end
			if b.side ~= turn then return nil end
			if not boardMatchesGameBoard(b, gameBoard) then return nil end
			return b:getFen(), list
		end)
		if ok and type(fen) == "string" then
			return fen, ucis, true
		end
	elseif type(gameBoard) == "table" and ply == 0 then
		local b = PureChess.new()
		if boardMatchesGameBoard(b, gameBoard) and b.side == turn then
			return b:getFen(), {}, true
		end
	end

	return buildFallbackFen(gameBoard, turn, ply), recentUcis, false
end

local function getLiveClockMs(d, color)
	local clk = d and d.clock
	if type(clk) ~= "table" then return nil end
	local rem = (color == -1) and tonumber(clk.black) or tonumber(clk.white)
	if not rem then return nil end
	if clk.running and tonumber(clk.since) and ((d.turn or 1) == color) then
		local nowServer = workspace:GetServerTimeNow()
		local elapsed = math.max(0, nowServer - clk.since)
		rem = math.max(0, rem - elapsed)
	end
	return math.floor(rem * 1000 + 0.5)
end

-- ============================================================================
-- 5. DUAL OVERLAY (3D SurfaceGui on Table.Board + 2D Board2D Overlay)
-- ============================================================================
local BADGE_COLORS = {
	mate = Color3.fromRGB(245, 196, 81),
	turbo = Color3.fromRGB(255, 76, 92),
	vpssf = Color3.fromRGB(56, 200, 255),
	gm = Color3.fromRGB(56, 217, 169),
	stockfish = Color3.fromRGB(72, 190, 255),
	localws = Color3.fromRGB(115, 225, 185),
	luau = Color3.fromRGB(178, 128, 255),
	fallback = Color3.fromRGB(240, 178, 86),
	idle = Color3.fromRGB(140, 150, 168),
}

local function resolveAccentColor(res)
	if res and res.mate and res.mate ~= 0 then
		return BADGE_COLORS.mate
	end
	if not CONFIG.DynamicModeColors then
		return CONFIG.ArrowColor
	end
	local k = res and res.engineKind or STATE.ActiveEngineKind
	return BADGE_COLORS[k] or CONFIG.ArrowColor
end

local function createOverlayRoot(parent, is3D)
	local root = Instance.new("Frame")
	root.Name = "PlayArea"
	root.BackgroundTransparency = 1
	root.BorderSizePixel = 0
	root.AnchorPoint = Vector2.new(0.5, 0.5)
	root.Position = UDim2.fromScale(0.5, 0.5)
	root.Size = UDim2.fromScale(1, 1)
	root.Parent = parent

	local function makeSqHighlight(name)
		local f = Instance.new("Frame")
		f.Name = name
		f.Size = UDim2.fromScale(1 / 8, 1 / 8)
		f.BackgroundColor3 = CONFIG.ArrowColor
		f.BackgroundTransparency = 0.62
		f.BorderSizePixel = 0
		f.Visible = false
		f.ZIndex = 2
		f.Parent = root
		local st = Instance.new("UIStroke")
		st.Thickness = is3D and 3 or 2
		st.Color = CONFIG.ArrowColor
		st.Transparency = 0.1
		st.Parent = f
		return f, st
	end

	local hlFrom, hlFromStroke = makeSqHighlight("FromHL")
	local hlTo, hlToStroke = makeSqHighlight("ToHL")

	local function makeArrow(name, z)
		local line = Instance.new("Frame")
		line.Name = name .. "_Shaft"
		line.AnchorPoint = Vector2.new(0.5, 0.5)
		line.BorderSizePixel = 0
		line.BackgroundColor3 = CONFIG.ArrowColor
		line.BackgroundTransparency = 0.18
		line.Visible = false
		line.ZIndex = z
		line.Parent = root
		local lc = Instance.new("UICorner")
		lc.CornerRadius = UDim.new(1, 0)
		lc.Parent = line

		local head = Instance.new("Frame")
		head.Name = name .. "_Head"
		head.AnchorPoint = Vector2.new(0.5, 0.5)
		head.BackgroundTransparency = 1
		head.BorderSizePixel = 0
		head.Visible = false
		head.ZIndex = z + 1
		head.Parent = root

		local w1 = Instance.new("Frame")
		w1.Name = "Wing1"
		w1.AnchorPoint = Vector2.new(1, 0.5)
		w1.Position = UDim2.fromScale(1, 0.5)
		w1.Size = UDim2.new(0.85, 0, 0.28, 0)
		w1.Rotation = 38
		w1.BorderSizePixel = 0
		w1.BackgroundColor3 = CONFIG.ArrowColor
		w1.ZIndex = z + 1
		w1.Parent = head
		local w1c = Instance.new("UICorner"); w1c.CornerRadius = UDim.new(1, 0); w1c.Parent = w1

		local w2 = Instance.new("Frame")
		w2.Name = "Wing2"
		w2.AnchorPoint = Vector2.new(1, 0.5)
		w2.Position = UDim2.fromScale(1, 0.5)
		w2.Size = UDim2.new(0.85, 0, 0.28, 0)
		w2.Rotation = -38
		w2.BorderSizePixel = 0
		w2.BackgroundColor3 = CONFIG.ArrowColor
		w2.ZIndex = z + 1
		w2.Parent = head
		local w2c = Instance.new("UICorner"); w2c.CornerRadius = UDim.new(1, 0); w2c.Parent = w2

		return line, head
	end

	local mainShaft, mainHead = makeArrow("MainArrow", 4)
	local pdrShaft, pdrHead = makeArrow("PonderArrow", 3)

	local promoLbl = Instance.new("TextLabel")
	promoLbl.Name = "PromoBadge"
	promoLbl.AnchorPoint = Vector2.new(0.5, 0.5)
	promoLbl.Size = UDim2.fromScale(0.06, 0.06)
	promoLbl.BackgroundColor3 = Color3.fromRGB(18, 22, 28)
	promoLbl.BackgroundTransparency = 0.1
	promoLbl.TextColor3 = Color3.fromRGB(255, 215, 90)
	promoLbl.Font = Enum.Font.GothamBold
	promoLbl.TextScaled = true
	promoLbl.Visible = false
	promoLbl.ZIndex = 7
	promoLbl.Parent = root
	local pc = Instance.new("UICorner")
	pc.CornerRadius = UDim.new(1, 0)
	pc.Parent = promoLbl

	return {
		root = root,
		hlFrom = hlFrom, hlFromStroke = hlFromStroke,
		hlTo = hlTo, hlToStroke = hlToStroke,
		mainShaft = mainShaft, mainHead = mainHead,
		pdrShaft = pdrShaft, pdrHead = pdrHead,
		promoLbl = promoLbl,
	}
end

local function sqCenterNorm(idx64, mode, flipped)
	local file = (idx64 - 1) % 8 + 1 -- 1=a .. 8=h
	local rank = math.floor((idx64 - 1) / 8) + 1 -- 1..8
	if mode == "3d" then
		-- Verified live from PlayerGui.BoardCoords_1 on NormalId.Top:
		-- rank 1 -> X=0.111, rank 8 -> X=0.889; file a -> Y=0.111, file h -> Y=0.889
		return (rank - 0.5) / 8, (file - 0.5) / 8
	end
	-- Standard 2D UI board
	local col = flipped and (8 - file) or (file - 1)
	local row = flipped and (rank - 1) or (8 - rank)
	return (col + 0.5) / 8, (row + 0.5) / 8
end

local function placeArrow(shaft, head, fromSq, toSq, mode, flipped, color, transp, pxSize)
	if not fromSq or not toSq or fromSq == toSq then
		shaft.Visible = false
		head.Visible = false
		return
	end
	local fx, fy = sqCenterNorm(fromSq, mode, flipped)
	local tx, ty = sqCenterNorm(toSq, mode, flipped)
	local dx = (tx - fx) * pxSize
	local dy = (ty - fy) * pxSize
	local len = math.sqrt(dx * dx + dy * dy)
	if len < 4 then
		shaft.Visible = false
		head.Visible = false
		return
	end
	local thick = math.max(5, pxSize * 0.026)
	local headSz = math.max(16, pxSize * 0.072)
	local angle = math.deg(math.atan2(dy, dx))
	local ux, uy = dx / len, dy / len
	local shaftLen = math.max(4, len - headSz * 0.28)
	local sx = (fx * pxSize) + ux * (shaftLen * 0.5)
	local sy = (fy * pxSize) + uy * (shaftLen * 0.5)

	shaft.Size = UDim2.fromOffset(shaftLen, thick)
	shaft.Position = UDim2.fromOffset(sx, sy)
	shaft.Rotation = angle
	shaft.BackgroundColor3 = color
	shaft.BackgroundTransparency = transp
	shaft.Visible = true

	head.Size = UDim2.fromOffset(headSz, headSz)
	head.Position = UDim2.fromOffset(tx * pxSize, ty * pxSize)
	head.Rotation = angle
	for _, w in ipairs(head:GetChildren()) do
		if w:IsA("Frame") then
			w.BackgroundColor3 = color
			w.BackgroundTransparency = math.max(0, transp - 0.08)
		end
	end
	head.Visible = true
end

local function hideOverlay(ov)
	if not ov then return end
	ov.hlFrom.Visible = false
	ov.hlTo.Visible = false
	ov.mainShaft.Visible = false
	ov.mainHead.Visible = false
	ov.pdrShaft.Visible = false
	ov.pdrHead.Visible = false
	ov.promoLbl.Visible = false
end

local function drawOverlay(ov, mode, flipped, res, accent, pxSize)
	if not ov then return end
	if not res or not res.fromSq or not res.toSq then
		hideOverlay(ov)
		return
	end
	local fx, fy = sqCenterNorm(res.fromSq, mode, flipped)
	local tx, ty = sqCenterNorm(res.toSq, mode, flipped)
	if CONFIG.ShowHighlights then
		ov.hlFrom.Position = UDim2.fromScale(fx - 1/16, fy - 1/16)
		ov.hlTo.Position = UDim2.fromScale(tx - 1/16, ty - 1/16)
		ov.hlFrom.BackgroundColor3 = accent
		ov.hlTo.BackgroundColor3 = accent
		ov.hlFromStroke.Color = accent
		ov.hlToStroke.Color = accent
		ov.hlFrom.Visible = true
		ov.hlTo.Visible = true
	else
		ov.hlFrom.Visible = false
		ov.hlTo.Visible = false
	end

	if CONFIG.ShowArrows then
		placeArrow(ov.mainShaft, ov.mainHead, res.fromSq, res.toSq, mode, flipped, accent, 0.16, pxSize)
	else
		ov.mainShaft.Visible = false
		ov.mainHead.Visible = false
	end

	if CONFIG.ShowPonder and res.ponderFrom and res.ponderTo then
		placeArrow(ov.pdrShaft, ov.pdrHead, res.ponderFrom, res.ponderTo, mode, flipped, Color3.fromRGB(160, 175, 200), 0.52, pxSize)
	else
		ov.pdrShaft.Visible = false
		ov.pdrHead.Visible = false
	end

	if res.promoChar then
		ov.promoLbl.Text = res.promoChar
		ov.promoLbl.Position = UDim2.fromScale(tx, ty)
		ov.promoLbl.Visible = true
	else
		ov.promoLbl.Visible = false
	end
end

-- ScreenGui host for 2D overlay, Eval Bar & Tactical HUD
local uiParent = (type(gethui) == "function" and gethui()) or CoreGui
local overlayGui = Instance.new("ScreenGui")
overlayGui.Name = "BeverlyHub_ChessBlox"
overlayGui.ResetOnSpawn = false
overlayGui.IgnoreGuiInset = true
overlayGui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
pcall(function() overlayGui.Parent = uiParent end)
if not overlayGui.Parent then
	overlayGui.Parent = LocalPlayer:WaitForChild("PlayerGui")
end

-- 2D board proxy frame (mirrors PlayerGui.Board2D.Board.Squares when 2D mode is enabled)
local board2DProxy = Instance.new("Frame")
board2DProxy.Name = "Board2DProxy"
board2DProxy.BackgroundTransparency = 1
board2DProxy.Visible = false
board2DProxy.Parent = overlayGui
local ov2D = createOverlayRoot(board2DProxy, false)

-- 3D SurfaceGui host on a thin invisible plane ABOVE the 64 opaque tiles (top=0.0875)
-- and BELOW the 3D chess pieces, so arrows never clip under tiles or through pieces.
local overlayPart3D = Instance.new("Part")
overlayPart3D.Name = "BeverlyHub_ChessBlox3DPlate"
overlayPart3D.Anchored = true
overlayPart3D.CanCollide = false
overlayPart3D.CanQuery = false
overlayPart3D.CanTouch = false
overlayPart3D.CastShadow = false
overlayPart3D.Transparency = 1
overlayPart3D.Size = Vector3.new(3, 0.002, 3)
overlayPart3D.Parent = workspace

local surf3D = Instance.new("SurfaceGui")
surf3D.Name = "BeverlyHub_ChessBlox3D"
surf3D.Face = Enum.NormalId.Top
surf3D.SizingMode = Enum.SurfaceGuiSizingMode.FixedSize
surf3D.CanvasSize = Vector2.new(512, 512)
surf3D.LightInfluence = 0
surf3D.AlwaysOnTop = false
surf3D.ResetOnSpawn = false
surf3D.Enabled = false
surf3D.Adornee = overlayPart3D
pcall(function() surf3D.Parent = LocalPlayer:WaitForChild("PlayerGui") end)
local ov3D = createOverlayRoot(surf3D, true)

-- Floating Tactical Status HUD (draggable; bottom-left clear of Roblox topbar & opponent card)
local hud = Instance.new("Frame")
hud.Name = "StatusHUD"
hud.AnchorPoint = Vector2.new(0, 1)
hud.Position = UDim2.new(0, 16, 1, -16)
hud.Size = UDim2.fromOffset(330, 54)
hud.BackgroundColor3 = Color3.fromRGB(14, 17, 22)
hud.BackgroundTransparency = 0.14
hud.BorderSizePixel = 0
hud.Active = true
hud.Draggable = true
hud.Visible = true
hud.Parent = overlayGui
local hc = Instance.new("UICorner"); hc.CornerRadius = UDim.new(0, 8); hc.Parent = hud
local hs = Instance.new("UIStroke"); hs.Color = Color3.fromRGB(58, 66, 80); hs.Thickness = 1; hs.Parent = hud

local hudStrip = Instance.new("Frame")
hudStrip.Size = UDim2.new(0, 4, 1, -12)
hudStrip.Position = UDim2.fromOffset(6, 6)
hudStrip.BackgroundColor3 = BADGE_COLORS.idle
hudStrip.BorderSizePixel = 0
hudStrip.Parent = hud
local hsc = Instance.new("UICorner"); hsc.CornerRadius = UDim.new(1, 0); hsc.Parent = hudStrip

local hudTitle = Instance.new("TextLabel")
hudTitle.BackgroundTransparency = 1
hudTitle.Position = UDim2.fromOffset(18, 6)
hudTitle.Size = UDim2.new(1, -96, 0, 20)
hudTitle.Font = Enum.Font.GothamBold
hudTitle.TextSize = 13
hudTitle.TextXAlignment = Enum.TextXAlignment.Left
hudTitle.TextColor3 = Color3.fromRGB(238, 242, 248)
hudTitle.Text = "ChessBlox · Ready"
hudTitle.Parent = hud

local hudSub = Instance.new("TextLabel")
hudSub.BackgroundTransparency = 1
hudSub.Position = UDim2.fromOffset(18, 27)
hudSub.Size = UDim2.new(1, -26, 0, 18)
hudSub.Font = Enum.Font.Gotham
hudSub.TextSize = 11
hudSub.TextXAlignment = Enum.TextXAlignment.Left
hudSub.TextColor3 = Color3.fromRGB(172, 182, 198)
hudSub.Text = "Duduk di meja untuk mulai analisis"
hudSub.Parent = hud

local evalPill = Instance.new("TextLabel")
evalPill.AnchorPoint = Vector2.new(1, 0)
evalPill.Position = UDim2.new(1, -8, 0, 7)
evalPill.Size = UDim2.fromOffset(66, 20)
evalPill.BackgroundColor3 = Color3.fromRGB(26, 32, 42)
evalPill.Font = Enum.Font.GothamBold
evalPill.TextSize = 12
evalPill.TextColor3 = Color3.fromRGB(235, 240, 248)
evalPill.Text = "0.00"
evalPill.Parent = hud
local epc = Instance.new("UICorner"); epc.CornerRadius = UDim.new(0, 5); epc.Parent = evalPill

-- Vertical Eval Bar (right edge, unobstructed by opponent card or Roblox topbar)
local evalBar = Instance.new("Frame")
evalBar.Name = "EvalBar"
evalBar.AnchorPoint = Vector2.new(1, 0.5)
evalBar.Position = UDim2.new(1, -14, 0.5, 0)
evalBar.Size = UDim2.fromOffset(16, 220)
evalBar.BackgroundColor3 = Color3.fromRGB(26, 28, 34)
evalBar.BorderSizePixel = 0
evalBar.Visible = false
evalBar.Parent = overlayGui
local ebc = Instance.new("UICorner"); ebc.CornerRadius = UDim.new(0, 5); ebc.Parent = evalBar
local ebs = Instance.new("UIStroke"); ebs.Color = Color3.fromRGB(62, 70, 84); ebs.Thickness = 1; ebs.Parent = evalBar

local evalWhiteFill = Instance.new("Frame")
evalWhiteFill.AnchorPoint = Vector2.new(0, 1)
evalWhiteFill.Position = UDim2.fromScale(0, 1)
evalWhiteFill.Size = UDim2.fromScale(1, 0.5)
evalWhiteFill.BackgroundColor3 = Color3.fromRGB(240, 242, 245)
evalWhiteFill.BorderSizePixel = 0
evalWhiteFill.Parent = evalBar
local ewfc = Instance.new("UICorner"); ewfc.CornerRadius = UDim.new(0, 5); ewfc.Parent = evalWhiteFill

local function formatEval(cp, mate)
	if mate and mate ~= 0 then
		return (mate > 0 and "+M" or "-M") .. tostring(math.abs(mate))
	end
	local v = (cp or 0) / 100
	if v > 0 then return string.format("+%.2f", v) end
	return string.format("%.2f", v)
end

local function updateEvalVisual(whiteCp, mate, flipped)
	if not evalBar then return end
	evalPill.Text = formatEval(whiteCp, mate)
	local frac
	if mate and mate ~= 0 then
		frac = mate > 0 and 0.98 or 0.02
	else
		frac = 1 / (1 + math.exp(-math.clamp(whiteCp or 0, -1200, 1200) / 260))
	end
	evalWhiteFill.AnchorPoint = flipped and Vector2.new(0, 0) or Vector2.new(0, 1)
	evalWhiteFill.Position = flipped and UDim2.fromScale(0, 0) or UDim2.fromScale(0, 1)
	evalWhiteFill.Size = UDim2.fromScale(1, math.clamp(frac, 0.02, 0.98))
end

-- ============================================================================
-- 6. SAFE NATIVE AUTO PLAY (via Board2DApi:Invoke("move", from, to, promo))
-- ============================================================================
local function getTimerModeLabel()
	if CONFIG.TimerBlitz then return "BLITZ" end
	if CONFIG.TimerFast then return "FAST" end
	if CONFIG.TimerHumanizer then return "HUMAN" end
	return "FIXED"
end

local function randTriangular(lo, hi)
	if hi <= lo then return lo end
	return lo + ((math.random() + math.random()) * 0.5) * (hi - lo)
end

-- Ported from RoChess computeSmartAutoDelay: time-control scaling, forced/mate snap,
-- opening ramp, recapture detection, complexity-aware middlegame (pvGapCp & evalSwing),
-- monotonic clock safety cap, Max Clock Lead Cap, and anti-repeat jitter.
local function computeAutoDelay(fen, res, myClockMs, oppClockMs, baseMs, ply, lastOppUci)
	if CONFIG.TimerBlitz then
		local lo, hi = 0.14, 0.32
		if type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 12000 then
			hi = 0.22
		end
		local delay = CONFIG.TimerHumanizer and randTriangular(lo, hi) or (lo + hi) * 0.5
		if CONFIG.TimerRandomizer then
			local spread = math.clamp(tonumber(CONFIG.TimerRandomRange) or 0, 0, 5.0) * 0.22
			delay = delay + ((math.random() + math.random()) * 0.5 - 0.5) * spread
		end
		delay = math.clamp(delay, 0.10, 0.60)
		STATE.LastDelaySec = delay
		return delay, "Blitz"
	end

	if CONFIG.TimerFast then
		local lo, hi = 0.26, 0.58
		if type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 12000 then
			lo, hi = 0.12, 0.24
		end
		local delay = CONFIG.TimerHumanizer and randTriangular(lo, hi) or (lo + hi) * 0.5
		if CONFIG.TimerRandomizer then
			local spread = math.clamp(tonumber(CONFIG.TimerRandomRange) or 0, 0, 5.0) * 0.35
			delay = delay + ((math.random() + math.random()) * 0.5 - 0.5) * spread
		end
		delay = math.clamp(delay, 0.12, 1.20)
		STATE.LastDelaySec = delay
		return delay, "Fast"
	end

	local lo = math.min(CONFIG.AutoDelayMin or 1.0, CONFIG.AutoDelayMax or 5.0)
	local hi = math.max(CONFIG.AutoDelayMin or 1.0, CONFIG.AutoDelayMax or 5.0)
	if type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 12000 then
		local d = CONFIG.TimerHumanizer and randTriangular(0.10, 0.24) or 0.16
		STATE.LastDelaySec = d
		return d, "Scramble"
	end

	if not CONFIG.TimerHumanizer then
		local d = (lo + hi) * 0.5
		if CONFIG.TimerRandomizer then
			local spread = math.clamp(tonumber(CONFIG.TimerRandomRange) or 0, 0, 5.0)
			d = d + (math.random() - 0.5) * spread
		end
		d = math.clamp(d, 0.18, 12.0)
		STATE.LastDelaySec = d
		return d, "Fixed"
	end

	-- Scale middlegame AutoDelayMin/Max smoothly by time control (1+0 -> 0.33x, 2+1 -> 0.67x, 3+0+ -> 1.0x)
	local tcScale = (type(baseMs) == "number" and baseMs > 0) and math.clamp(baseMs / 180000, 0.30, 1.0) or 1.0
	local isBullet = (type(baseMs) == "number" and baseMs > 0 and baseMs <= 120000)
	local effLo = math.max(0.22, lo * tcScale)
	local effHi = math.max(effLo + 0.12, hi * tcScale)

	local target = randTriangular(effLo, effHi)
	local phaseTag = "Middlegame"
	local curPly = tonumber(ply) or 0
	local fullMove = math.floor(curPly / 2) + 1
	local totalPieces = countFenPieces(fen)
	local isForcedMate = (res and res.mate ~= nil and math.abs(res.mate) <= 2)
	local onlyOneLegal = false
	pcall(function()
		local b = PureChess.new(fen)
		if #b:legalMoves() == 1 then onlyOneLegal = true end
	end)
	local isRecapture = (type(lastOppUci) == "string" and #lastOppUci >= 4 and res and type(res.best) == "string" and #res.best >= 4)
		and (string.sub(lastOppUci, 3, 4) == string.sub(res.best, 3, 4))
	local isOpening = (CONFIG.FastOpeningMoves > 0 and fullMove <= CONFIG.FastOpeningMoves)

	if isForcedMate or onlyOneLegal then
		target = randTriangular(math.min(effLo, 0.18), math.min(effHi, 0.55))
		phaseTag = onlyOneLegal and "Forced" or "Mate Snap"
	elseif isOpening then
		local progress = (fullMove - 1) / math.max(1, CONFIG.FastOpeningMoves)
		local openLo = math.min(effLo, (0.28 + progress * 0.14) * math.max(0.65, tcScale))
		local openHi = math.min(effHi, (0.72 + progress * 0.38) * math.max(0.65, tcScale))
		target = randTriangular(openLo, math.max(openLo + 0.08, openHi))
		phaseTag = "Opening #" .. tostring(fullMove)
	elseif totalPieces <= (CONFIG.EndgamePieces or 10) then
		if totalPieces <= 6 then
			target = randTriangular(math.min(effLo, 0.18), math.min(effHi, 0.55))
		else
			target = randTriangular(math.min(effLo, 0.28), math.min(effHi, 0.90))
		end
		phaseTag = "Endgame"
	elseif isRecapture then
		target = math.max(0.30, randTriangular(effLo, effHi) * 0.48)
		phaseTag = "Recapture"
	else
		local mid = 0.65 * randTriangular(effLo, effHi) + 0.35 * (effLo + math.random() * math.max(0.05, effHi - effLo))
		local pvGap = res and res.pvGapCp or nil
		local evalSwing = (res and res.evalSwing) or 0
		local isQuietSharp = (not (res and res.isCapture)) and ((pvGap ~= nil and pvGap >= 55 and pvGap <= 280) or evalSwing >= 140)
		local isCalm = (pvGap ~= nil and pvGap <= 18 and evalSwing < 55)
		if isQuietSharp then
			target = math.min(effHi + 2.4 * tcScale, mid * randTriangular(1.22, 1.60))
			phaseTag = "Deep Think"
		elseif isCalm then
			target = math.max(effLo * 0.72, mid * randTriangular(0.68, 0.92))
			phaseTag = "Calm Mid"
		else
			target = mid
			phaseTag = "Middlegame"
		end
	end

	-- Monotonic clock safety cap
	local safetyCap = 12.0
	if type(myClockMs) == "number" and myClockMs > 0 then
		local secLeft = myClockMs / 1000
		if secLeft < 12 then
			safetyCap = 0.24
		elseif secLeft < 15 then
			safetyCap = 0.32
		elseif secLeft < 30 then
			safetyCap = math.clamp(secLeft * 0.028, 0.32, 0.85)
		elseif secLeft < 120 then
			safetyCap = math.max(0.85, secLeft * 0.04)
		end
		target = math.min(target, safetyCap)
	end

	-- Max Clock Lead Cap (keeps remaining clock naturally balanced vs opponent)
	local leadCap = CONFIG.MaxClockLead or 30
	if leadCap > 0
		and type(myClockMs) == "number" and myClockMs > 0
		and type(oppClockMs) == "number" and oppClockMs > 0
		and not isBullet
		and not onlyOneLegal
		and not isRecapture
		and not isOpening
		and not isForcedMate
	then
		local mySec = myClockMs / 1000
		local oppSec = oppClockMs / 1000
		local leadSec = mySec - oppSec
		if leadSec > 0 and mySec >= 42 then
			local safeBleedBudget = math.max(0, mySec - 35)
			local maxThink = math.min(12.0, safeBleedBudget, safetyCap * 2.5)
			local cushionStart = math.max(1, leadCap - 7)
			if leadSec > leadCap then
				local excess = leadSec - leadCap
				local bleed = excess * randTriangular(0.55, 0.90) + randTriangular(0.4, 1.8)
				target = math.min(maxThink, math.max(target + bleed * 0.55, bleed))
				phaseTag = string.format("Lead +%ds", math.floor(leadSec + 0.5))
			elseif leadSec >= cushionStart and mySec >= 55 then
				local span = math.max(1, leadCap - cushionStart)
				local closeness = math.clamp((leadSec - cushionStart) / span, 0, 1)
				target = math.min(maxThink, target + closeness * randTriangular(0.5, 1.9))
			end
		end
	end

	if CONFIG.TimerRandomizer then
		local spread = math.clamp(tonumber(CONFIG.TimerRandomRange) or 0, 0, 5.0)
		local sample = (math.random() + math.random()) * 0.5
		target = target + (sample - 0.5) * spread
	end

	-- Anti-repeat: never land on virtually the exact same timing twice in a row
	if STATE.LastDelaySec > 0 and math.abs(target - STATE.LastDelaySec) < 0.11 then
		target = target + (math.random() < 0.5 and -1 or 1) * (0.14 + math.random() * 0.22)
	end

	target = math.clamp(target, 0.16, 12.0)
	STATE.LastDelaySec = target
	return target, phaseTag
end

-- Real ChessBox hand hover & piece-lift habit (safe, always restores local piece CFrame)
local handRemote = nil
local function getHandRemote()
	if handRemote and handRemote.Parent then return handRemote end
	local rs = game:GetService("ReplicatedStorage")
	local cr = rs:FindFirstChild("ChessRemotes")
	local h = cr and cr:FindFirstChild("Hand")
	if h and (h:IsA("UnreliableRemoteEvent") or h:IsA("RemoteEvent")) then
		handRemote = h
		return h
	end
	return nil
end

local function tableSquareCFrame(t, sqIdx, pieceCode, liftY)
	local file = (sqIdx - 1) % 8 + 1
	local rank = math.floor((sqIdx - 1) / 8) + 1
	local surf = (type(t.surface) == "number") and t.surface or 0.0895
	local cf = t.board.CFrame * CFrame.new((file - 4.5) * t.sq, surf + (liftY or 0), -(rank - 4.5) * t.sq)
	if (pieceCode or 0) < 0 then
		cf = cf * CFrame.Angles(0, math.pi, 0)
	end
	return cf
end

local function executeMoveViaApi(fromSq, toSq, promo)
	local api = STATE.Api
	if not api or not api.Parent then return false end
	local promoArg = (promo and promo > 0) and promo or nil
	local ok, ret = pcall(api.Invoke, api, "move", fromSq, toSq, promoArg)
	if not ok or ret == false then
		return false
	end
	-- Auto-confirm if the user enabled ChessBox's MoveConfirm setting
	local okC, confirming = pcall(api.Invoke, api, "confirming")
	if okC and confirming == true then
		pcall(api.Invoke, api, "confirm", true)
	end
	return true
end

local function scheduleAutoPlay(st, fen, res, myClockMs, oppClockMs, baseMs, lastOppUci)
	if not CONFIG.AutoPlay or not CONFIG.Enabled then return end
	if CONFIG.PauseOnBlur and not STATE.WindowFocused then return end
	if not res or not res.fromSq or not res.toSq then return end
	if st.turn ~= st.color or st.status ~= "playing" or st.busy or st.botMoving then return end
	if os.clock() < (STATE.AutoRetryAfter or 0) then return end

	local key = tostring(st.id) .. "|" .. tostring(st.ply) .. "|" .. tostring(res.best)
	if STATE.LastAutoKey == key or STATE.AutoPending then return end

	STATE.LastAutoKey = key
	STATE.AutoPending = true
	STATE.AutoGen = STATE.AutoGen + 1
	local myGen = STATE.AutoGen
	local targetTotal, phaseTag = computeAutoDelay(fen, res, myClockMs, oppClockMs, baseMs, st.ply, lastOppUci)
	local spentSec = (tonumber(res.ms) or 0) / 1000
	local waitSec = math.max((CONFIG.TimerBlitz or (type(myClockMs) == "number" and myClockMs < 12000)) and 0.05 or 0.12, targetTotal - spentSec)
	STATE.AutoPendingAt = os.clock()
	STATE.AutoExpectedWait = waitSec
	STATE.AutoPhaseTag = phaseTag or ""
	local searchedPly = st.ply
	local tableObj = STATE.Tables and STATE.Tables[st.id] or nil
	local tableId = st.id
	local fromSq, toSq = res.fromSq, res.toSq

	task.spawn(function()
		local t0 = os.clock()
		local deadline = t0 + waitSec
		-- Glitch-free 3D hand hover ONLY: never call PivotTo/restorePiece on the piece model
		-- (ChessBox animates the piece natively on Board2DApi:Invoke("move")).
		-- Never send carrySq/holding=true so server replication can't conflict with the move animation.
		local useHover = CONFIG.TimerHumanizer and (not CONFIG.TimerBlitz) and waitSec >= 0.45
			and tableObj ~= nil and tableObj.board ~= nil and tableObj.board.Parent ~= nil
			and type(tableObj.sq) == "number" and type(tableObj.pieces) == "table"
		local handRem = useHover and getHandRemote() or nil
		local leadArrive = 0.10 -- aim hand over toSq slightly before invoking move to offset ping
		local hoverTotal = useHover and math.clamp(waitSec * 0.55, 0.28, 0.72) or 0
		local moveHandAt = deadline - hoverTotal
		local glideHandAt = deadline - math.min(0.24, hoverTotal * 0.48) - leadArrive
		local lastHandSend = 0
		local swaySeed = math.random() * 100
		local sentToDest = false

		-- Optional decoy hover square (40% chance when thinking >= 1.35s)
		local decoySq = nil
		local decoyUntil = 0
		if handRem and waitSec >= 1.35 and math.random() < 0.40 then
			local mySign = st.color or 1
			local cands = {}
			for sq, p in pairs(tableObj.pieces) do
				if sq ~= fromSq and type(p) == "table" and p.code and math.sign(p.code) == mySign then
					cands[#cands + 1] = sq
				end
			end
			if #cands > 0 then
				decoySq = cands[math.random(1, #cands)]
				decoyUntil = t0 + math.max(0.2, (moveHandAt - t0) * (0.55 + math.random() * 0.30))
			end
		end

		local function sendHandHover(pos)
			if not handRem then return end
			local nowH = os.clock()
			if nowH - lastHandSend < 0.08 then return end
			lastHandSend = nowH
			pcall(handRem.FireServer, handRem, tableId, pos, 0, false)
		end

		while os.clock() < deadline do
			if (not STATE.Alive) or (not CONFIG.Enabled) or (not CONFIG.AutoPlay) or STATE.AutoGen ~= myGen then
				STATE.AutoPending = false
				if STATE.LastAutoKey == key then STATE.LastAutoKey = "" end
				return
			end
			if CONFIG.PauseOnBlur and not STATE.WindowFocused then
				STATE.AutoPending = false
				if STATE.LastAutoKey == key then STATE.LastAutoKey = "" end
				return
			end

			if handRem and tableObj.board and tableObj.board.Parent then
				local now = os.clock()
				if now >= moveHandAt then
					local fromPos = tableSquareCFrame(tableObj, fromSq, st.color, 0.34).Position
					local toPos = tableSquareCFrame(tableObj, toSq, st.color, 0.32).Position
					if now >= glideHandAt then
						local dur = math.max(0.06, (deadline - leadArrive) - glideHandAt)
						local g = math.clamp((now - glideHandAt) / dur, 0, 1)
						g = g * g * (3 - 2 * g)
						local arcY = math.sin(g * math.pi) * 0.22
						local pos = fromPos:Lerp(toPos, g) + tableObj.board.CFrame.UpVector * arcY
						sendHandHover(pos)
						if g >= 0.99 then sentToDest = true end
					else
						local sway = Vector3.new(
							math.sin((now + swaySeed) * 3.1) * 0.02,
							math.sin((now + swaySeed) * 2.2) * 0.03,
							math.cos((now + swaySeed) * 2.4) * 0.02
						)
						sendHandHover(fromPos + sway)
					end
				elseif decoySq and now >= t0 + 0.18 and now < decoyUntil then
					local dPos = tableSquareCFrame(tableObj, decoySq, st.color, 0.36).Position
					sendHandHover(dPos)
				end
			end
			task.wait(0.03)
		end

		if handRem and (not sentToDest) and tableObj and tableObj.board and tableObj.board.Parent then
			local endPos = tableSquareCFrame(tableObj, toSq, st.color, 0.30).Position
			pcall(handRem.FireServer, handRem, tableId, endPos, 0, false)
		end

		STATE.AutoPending = false
		if (not STATE.Alive) or (not CONFIG.Enabled) or (not CONFIG.AutoPlay) or STATE.AutoGen ~= myGen then
			return
		end
		local curSt = getActiveMatchState()
		if not curSt or curSt.status ~= "playing" or curSt.turn ~= curSt.color or curSt.ply ~= searchedPly then
			return
		end
		if curSt.busy or curSt.botMoving or not executeMoveViaApi(res.fromSq, res.toSq, res.promo) then
			if STATE.LastAutoKey == key then STATE.LastAutoKey = "" end
			STATE.AutoRetryAfter = os.clock() + 0.35
		end
	end)
end

-- ============================================================================
-- 7. BEVERLYLIB UI (optional; script still works via HUD + API if offline)
-- ============================================================================
local function httpGetText(url, retries)
	local attempts = retries or 2
	for i = 1, attempts do
		local ok, res = pcall(function() return game:HttpGet(url) end)
		if ok and type(res) == "string" and #res > 50 and not string.find(res, "^404:") then
			return res
		end
		if type(httpRequest) == "function" then
			local rok, rres = pcall(httpRequest, { Url = url, Method = "GET" })
			if rok and type(rres) == "table" and rres.Success and type(rres.Body) == "string" and #rres.Body > 50 then
				return rres.Body
			end
		end
		if i < attempts then task.wait(0.25 * i) end
	end
	return nil
end

local function loadBeverlyLib()
	local src = httpGetText(LIB_BASE .. "Library.lua", 2)
	if not src then return nil end
	local fn = loadstring(src)
	if type(fn) ~= "function" then return nil end
	local ok, lib = pcall(fn)
	if not ok or type(lib) ~= "table" then return nil end
	return lib
end

local Library = loadBeverlyLib()
local Window = nil
if Library then
	pcall(function()
		Window = Library:CreateWindow({
			Title = "BeverlyHub",
			Badge = "ChessBlox",
			Footer = "ChessBox [UPD 3] · SF19 Full",
			FooterLeft = "BeverlyHub",
			FooterRight = "v" .. HUB_VERSION,
			Size = UDim2.fromOffset(490, 425),
			Center = true,
			ToggleKeybind = Enum.KeyCode.RightShift,
		})
		local function triggerRecalc()
			STATE.LastKey = ""
			STATE.LastAutoKey = ""
			STATE.AutoPending = false
			STATE.AutoGen = STATE.AutoGen + 1
			STATE.Cache = {}
			STATE.CacheOrder = {}
		end

		local MainTab = Window:AddTab("ChessBlox")
		local LeftBox = MainTab:AddLeftGroupbox("Assistant")
		LeftBox:AddToggle("CB_Enabled", {
			Text = "Enabled",
			Default = CONFIG.Enabled,
			Callback = function(v) CONFIG.Enabled = v; triggerRecalc() end,
		})
		LeftBox:AddToggle("CB_AutoPlay", {
			Text = "Auto Play",
			Default = CONFIG.AutoPlay,
			Callback = function(v)
				CONFIG.AutoPlay = v
				STATE.LastAutoKey = ""
				STATE.AutoRetryAfter = 0
				if not v then
					STATE.AutoGen = STATE.AutoGen + 1
					STATE.AutoPending = false
				end
			end,
		})
		LeftBox:AddDropdown("CB_PlayStyle", {
			Values = { "Full", "SuperGM", "GM", "Master" },
			Default = 3,
			Text = "Strength",
			Callback = function(v) CONFIG.PlayStyle = v; triggerRecalc() end,
		})
		LeftBox:AddDropdown("CB_EngineMode", {
			Values = { "Hybrid", "Stockfish", "Luau", "LocalWS" },
			Default = 1,
			Text = "Engine",
			Callback = function(v) CONFIG.EngineMode = v; triggerRecalc() end,
		})
		LeftBox:AddButton({ Text = "Recalculate", Func = triggerRecalc })

		local RightBox = MainTab:AddRightGroupbox("Tuning")
		RightBox:AddToggle("CB_Visuals", {
			Text = "Show Visuals",
			Default = true,
			Callback = function(v)
				CONFIG.ShowArrows = v
				CONFIG.Show3DOverlay = v
				CONFIG.Show2DOverlay = v
				CONFIG.ShowHighlights = v
				CONFIG.ShowPonder = v
				CONFIG.ShowEvalBar = v
			end,
		})
		RightBox:AddSlider("CB_Depth", {
			Text = "SF Depth",
			Default = CONFIG.StockfishDepth, Min = 8, Max = 18, Rounding = 0,
			Callback = function(v) CONFIG.StockfishDepth = v; triggerRecalc() end,
		})
		RightBox:AddSlider("CB_Delay", {
			Text = "Auto Delay (s)",
			Default = 2.5, Min = 0.4, Max = 5.0, Rounding = 2,
			Callback = function(v)
				CONFIG.AutoDelayMin = math.max(0.35, v * 0.40)
				CONFIG.AutoDelayMax = math.max(CONFIG.AutoDelayMin + 0.5, v * 2.0)
			end,
		})
		RightBox:AddToggle("CB_PauseBlur", {
			Text = "Pause On Blur",
			Default = CONFIG.PauseOnBlur,
			Callback = function(v) CONFIG.PauseOnBlur = v end,
		})

		local timerSyncing = false
		local TimerBox = MainTab:AddRightGroupbox("Auto Timer")
		TimerBox:AddToggle("CB_Humanizer", {
			Text = "Humanizer",
			Default = CONFIG.TimerHumanizer,
			Callback = function(v) CONFIG.TimerHumanizer = v end,
		})
		TimerBox:AddToggle("CB_Randomizer", {
			Text = "Randomizer",
			Default = CONFIG.TimerRandomizer,
			Callback = function(v) CONFIG.TimerRandomizer = v end,
		})
		TimerBox:AddSlider("CB_RandRange", {
			Text = "Randomizer (s)",
			Default = CONFIG.TimerRandomRange, Min = 0.1, Max = 5.0, Rounding = 2,
			Callback = function(v) CONFIG.TimerRandomRange = v end,
		})
		TimerBox:AddToggle("CB_Fast", {
			Text = "Fast",
			Default = CONFIG.TimerFast,
			Callback = function(v)
				CONFIG.TimerFast = v
				if v and not timerSyncing and Library.Toggles and Library.Toggles.CB_Blitz then
					timerSyncing = true
					CONFIG.TimerBlitz = false
					pcall(function() Library.Toggles.CB_Blitz:SetValue(false) end)
					timerSyncing = false
				end
			end,
		})
		TimerBox:AddToggle("CB_Blitz", {
			Text = "Blitz",
			Default = CONFIG.TimerBlitz,
			Callback = function(v)
				CONFIG.TimerBlitz = v
				if v and not timerSyncing and Library.Toggles and Library.Toggles.CB_Fast then
					timerSyncing = true
					CONFIG.TimerFast = false
					pcall(function() Library.Toggles.CB_Fast:SetValue(false) end)
					timerSyncing = false
				end
			end,
		})
		TimerBox:AddToggle("CB_Premove", {
			Text = "Premove (Aggro)",
			Default = CONFIG.AggressivePremove,
			Callback = function(v)
				CONFIG.AggressivePremove = v
				STATE.PremoveKey = ""
				STATE.PremoveGen = STATE.PremoveGen + 1
				if not v then
					STATE.PremoveQueued = nil
					local api = STATE.Api
					if api and api.Parent then pcall(api.Invoke, api, "cancelPremove") end
				end
			end,
		})
	end)
end

-- ============================================================================
-- 8. MAIN LOOP + FOCUS TRACKING + PUBLIC API + CLEANUP
-- ============================================================================
trackConn(UserInputService.WindowFocusReleased:Connect(function()
	STATE.WindowFocused = false
end))
trackConn(UserInputService.WindowFocused:Connect(function()
	STATE.WindowFocused = true
end))

local lastPollAt = 0
local lastFen = ""
local lastExact = false

local function cancelQueuedPremove()
	STATE.PremoveQueued = nil
	local api = STATE.Api
	if api and api.Parent then
		pcall(api.Invoke, api, "cancelPremove")
	end
end

-- Check whether playing fromSq -> toSq on `oppBoard` (if opponent ignores ponder!) leaves the piece hanging
local function isPremoveSafeOnAltBoard(curFen, fromSq, toSq, myColor)
	local ok, safe = pcall(function()
		local b = PureChess.new(curFen)
		-- Flip side to test our piece's safety if opponent plays a neutral/unrelated move
		b.side = myColor
		b.ep = 0
		b:computeHash()
		local legal = b:legalMoves()
		local match = nil
		for _, m in ipairs(legal) do
			if PureChess.algToIndex64(string.sub(PureChess.moveToUci(m), 1, 2)) == fromSq
				and PureChess.algToIndex64(string.sub(PureChess.moveToUci(m), 3, 4)) == toSq
			then
				match = m
				break
			end
		end
		if not match then return false end
		local pcVal = { [1]=1, [2]=3, [3]=3, [4]=5, [5]=9, [6]=99 }
		local from120 = PureChess.algToSq(PureChess.index64ToAlg(fromSq))
		local to120 = PureChess.algToSq(PureChess.index64ToAlg(toSq))
		local myPc = math.abs(b.board[from120] or 0)
		local capPc = math.abs(b.board[to120] or 0)
		b:makeMove(match)
		if b:isAttacked(to120, -myColor) then
			-- Allow only if capturing >= our piece value (equal/winning trade)
			if (pcVal[capPc] or 0) < (pcVal[myPc] or 0) then
				-- Also verify square isn't defended? Even defended, hanging Q to pawn is bad
				if myPc >= 4 or (pcVal[myPc] or 0) > (pcVal[capPc] or 0) then
					return false
				end
			end
		end
		return true
	end)
	return ok and safe == true
end

local function scheduleAdaptivePremove(st, t, myGen)
	if not (CONFIG.AutoPlay and CONFIG.AggressivePremove and CONFIG.Enabled) then return end
	if LocalPlayer:GetAttribute("SetPremove") == false then return end
	if st.turn == st.color or st.status ~= "playing" then return end
	if CONFIG.PauseOnBlur and not STATE.WindowFocused then return end

	local pmKey = tostring(st.id) .. "|" .. tostring(st.ply)
	if STATE.PremoveKey == pmKey then return end
	STATE.PremoveKey = pmKey
	STATE.PremoveGen = STATE.PremoveGen + 1
	local pGen = STATE.PremoveGen

	local curFen = buildExactPosition(st, t)
	local d = (t and type(t.data) == "table") and t.data or st
	local myClockMs = getLiveClockMs(d, st.color)
	local oppClockMs = getLiveClockMs(d, -st.color)
	local lastRes = STATE.LastMyTurnResult
	if lastRes and (lastRes.tableId ~= st.id or lastRes.ply ~= (st.ply - 1)) then
		lastRes = nil
	end
	local timeUrgent = CONFIG.TimerBlitz or CONFIG.TimerFast
		or (type(myClockMs) == "number" and myClockMs > 0 and myClockMs < 25000)

	task.spawn(function()
		local function aborted()
			return (not STATE.Alive) or (not CONFIG.Enabled) or (not CONFIG.AutoPlay)
				or (not CONFIG.AggressivePremove) or STATE.PremoveGen ~= pGen or STATE.SearchGen ~= myGen
		end

		local ponderUci = lastRes and (lastRes.ponder or (lastRes.pv and lastRes.pv[2])) or nil
		local oppBoard = nil
		local oppForced = false
		pcall(function()
			oppBoard = PureChess.new(curFen)
			oppForced = (#oppBoard:legalMoves() == 1)
		end)
		if not oppBoard or aborted() then return end

		-- If no ponder cached from our last move, predict opponent's best reply quickly
		if not ponderUci or not oppBoard:moveFromUci(ponderUci) then
			if oppForced then
				local l = oppBoard:legalMoves()
				ponderUci = PureChess.moveToUci(l[1])
			else
				local pRes = solvePosition(curFen, {}, myGen, oppClockMs, false)
				if pRes and pRes.best and oppBoard:moveFromUci(pRes.best) then
					ponderUci = pRes.best
				end
			end
		end
		if aborted() or not ponderUci then return end
		local oppMove = oppBoard:moveFromUci(ponderUci)
		if not oppMove then return end

		oppBoard:makeMove(oppMove)
		local afterFen = oppBoard:getFen()

		-- Candidate follow-up: reuse pv[3] if legal, otherwise run a fast search on afterFen
		local candRes = nil
		local pv3 = lastRes and lastRes.pv and lastRes.pv[3] or nil
		if pv3 and #pv3 >= 4 then
			candRes = enrichMoveInfo(afterFen, {
				best = pv3,
				evalCp = lastRes.evalCp or 0,
				mate = lastRes.mate,
				depth = lastRes.depth or 0,
				source = "PV",
				engineKind = "gm",
			})
		end
		if not candRes and not aborted() then
			candRes = solvePosition(afterFen, {}, myGen, myClockMs, false)
		end
		if aborted() or not candRes or not candRes.fromSq or not candRes.toSq then return end

		-- Adaptive safety check:
		-- If opponent is forced (#legal==1) -> always queue premove!
		-- Otherwise allow if safe on current board, OR urgent clock/blitz/fast with non-mate danger.
		local safeAlt = isPremoveSafeOnAltBoard(curFen, candRes.fromSq, candRes.toSq, st.color)
		local mateDanger = (candRes.mate and candRes.mate < 0)
		local allow = oppForced or (safeAlt and not mateDanger) or (timeUrgent and not mateDanger)
		if not allow then
			return
		end

		local curSt = getActiveMatchState()
		if not curSt or curSt.status ~= "playing" or curSt.turn == curSt.color or curSt.ply ~= st.ply then
			return
		end
		if aborted() then return end

		local api = STATE.Api
		if api and api.Parent then
			local promoArg = (candRes.promo and candRes.promo > 0) and candRes.promo or nil
			local ok, invoked = pcall(api.Invoke, api, "move", candRes.fromSq, candRes.toSq, promoArg)
			if ok and invoked ~= false then
				STATE.PremoveQueued = {
					fromSq = candRes.fromSq,
					toSq = candRes.toSq,
					promo = candRes.promo,
					uci = candRes.best,
					san = candRes.san,
					ply = st.ply,
					reason = oppForced and "forced" or (safeAlt and "safe" or "aggro"),
				}
				STATE.PremoveQueuedAt = os.clock()
			end
		end
	end)
end

trackConn(RunService.Heartbeat:Connect(function()
	if not STATE.Alive then return end
	local now = os.clock()
	if now - lastPollAt < 0.08 then return end
	lastPollAt = now

	hud.Visible = CONFIG.Enabled and CONFIG.ShowEngineBadge
	if not CONFIG.Enabled then
		hideOverlay(ov2D)
		hideOverlay(ov3D)
		surf3D.Enabled = false
		board2DProxy.Visible = false
		evalBar.Visible = false
		return
	end

	local st, t = getActiveMatchState()
	if not st then
		hideOverlay(ov2D)
		hideOverlay(ov3D)
		surf3D.Enabled = false
		board2DProxy.Visible = false
		evalBar.Visible = false
		STATE.LastKey = ""
		STATE.PremoveKey = ""
		STATE.PremoveQueued = nil
		STATE.LastMyTurnResult = nil
		STATE.LastEvalCp = nil
		STATE.LastOppUci = nil
		STATE.AutoPhaseTag = ""
		STATE.CurrentResult = nil
		STATE.ActiveEngine = "Ready"
		STATE.ActiveEngineKind = "idle"
		hudStrip.BackgroundColor3 = BADGE_COLORS.idle
		hudTitle.Text = "ChessBlox · Ready"
		local strikes = tonumber(LocalPlayer:GetAttribute("FPStrikes")) or 0
		hudSub.Text = strikes > 0
			and string.format("Duduk di meja · FPStrikes: %d", strikes)
			or "Duduk di meja untuk mulai analisis"
		return
	end

	local isMyTurn = (st.turn == st.color)
	local posKey = tostring(st.id) .. "|" .. tostring(st.ply) .. "|" .. tostring(st.turn)
	if posKey ~= STATE.LastKey then
		STATE.LastKey = posKey
		STATE.AutoPending = false
		STATE.AutoGen = STATE.AutoGen + 1
		STATE.CurrentResult = nil
		STATE.SearchGen = STATE.SearchGen + 1
		local myGen = STATE.SearchGen

		if isMyTurn then
			STATE.PremoveQueued = nil
			STATE.PremoveGen = STATE.PremoveGen + 1
		end

		if CONFIG.OnlyMyTurn and not isMyTurn then
			STATE.Searching = false
			STATE.ActiveEngine = "Waiting opponent..."
			STATE.ActiveEngineKind = "idle"
			scheduleAdaptivePremove(st, t, myGen)
		else
			local fen, recentUcis, exact = buildExactPosition(st, t)
			lastFen = fen
			lastExact = exact
			local d = (t and type(t.data) == "table") and t.data or st
			local myClockMs = getLiveClockMs(d, st.color)
			local oppClockMs = getLiveClockMs(d, -st.color)
			local baseSec = type(d.clock) == "table" and tonumber(d.clock.base) or nil
			local baseMs = baseSec and math.floor(baseSec * 1000 + 0.5) or nil
			local lastOppUci = (isMyTurn and type(recentUcis) == "table" and #recentUcis > 0) and recentUcis[#recentUcis] or nil
			STATE.LastOppUci = lastOppUci

			STATE.Searching = true
			STATE.SearchStartedAt = now
			STATE.ActiveEngine = "Thinking..."
			STATE.ActiveEngineKind = "idle"

			task.spawn(function()
				local res = solvePosition(fen, recentUcis, myGen, myClockMs, isMyTurn)
				if (not STATE.Alive) or STATE.SearchGen ~= myGen then return end
				STATE.Searching = false
				if res then
					local rawTopCp = (type(res.lines) == "table" and res.lines[1] and res.lines[1].evalCp) or res.evalCp
					res.evalSwing = (STATE.LastEvalCp ~= nil and rawTopCp ~= nil) and math.abs(rawTopCp - STATE.LastEvalCp) or 0
					if rawTopCp ~= nil then STATE.LastEvalCp = rawTopCp end

					STATE.CurrentResult = res
					if isMyTurn then
						STATE.LastMyTurnResult = {
							tableId = st.id,
							ply = st.ply,
							ponder = res.ponder,
							pv = res.pv,
							evalCp = res.evalCp,
							mate = res.mate,
							depth = res.depth,
						}
					end
					-- All engines (VPS SF19, stockfish.online, PureChess) return White-perspective evalCp
					STATE.EvalWhiteCp = res.evalCp or 0
					STATE.EvalMate = res.mate
					STATE.ActiveEngine = res.engineLabel or res.engineName or res.source or "Engine"
					STATE.ActiveEngineKind = res.engineKind or "idle"
					updateEvalVisual(STATE.EvalWhiteCp, STATE.EvalMate, st.color == -1)
					scheduleAutoPlay(st, fen, res, myClockMs, oppClockMs, baseMs, lastOppUci)
				else
					STATE.ActiveEngine = "No move"
					STATE.ActiveEngineKind = "idle"
				end
			end)
		end
	end

	-- Also allow toggling Aggressive Premove ON mid-opponent-turn
	if (not isMyTurn) and CONFIG.AutoPlay and CONFIG.AggressivePremove and (not STATE.PremoveQueued) and STATE.PremoveKey ~= (tostring(st.id) .. "|" .. tostring(st.ply)) then
		scheduleAdaptivePremove(st, t, STATE.SearchGen)
	end

	-- Adaptive timeout safety: cancel non-forced risky premove if opponent thinks > 2.5s
	if (not isMyTurn) and STATE.PremoveQueued and STATE.PremoveQueued.reason == "aggro" then
		if now - STATE.PremoveQueuedAt > 2.5 then
			local dNow = (t and type(t.data) == "table") and t.data or st
			local myClk = getLiveClockMs(dNow, st.color)
			if not CONFIG.TimerBlitz and (type(myClk) ~= "number" or myClk > 25000) then
				cancelQueuedPremove()
			end
		end
	end

	-- Update HUD & Eval Bar + ensure Auto Play triggers even when toggled ON mid-turn
	local res = STATE.CurrentResult
	if CONFIG.AutoPlay and isMyTurn and res and (not STATE.AutoPending) and (not STATE.Searching) then
		local dCur = (t and type(t.data) == "table") and t.data or st
		local bSec = type(dCur.clock) == "table" and tonumber(dCur.clock.base) or nil
		local bMs = bSec and math.floor(bSec * 1000 + 0.5) or nil
		scheduleAutoPlay(st, lastFen, res, getLiveClockMs(dCur, st.color), getLiveClockMs(dCur, -st.color), bMs, STATE.LastOppUci)
	end
	local pm = (not isMyTurn) and STATE.PremoveQueued or nil
	local accent = pm and Color3.fromRGB(190, 120, 255) or resolveAccentColor(res)
	hudStrip.BackgroundColor3 = accent
	local sideLbl = (st.color == -1) and "Black" or "White"
	if pm then
		hudTitle.Text = string.format("PM: %s (%s)", pm.san or pm.uci, pm.reason or "aggro")
		hudSub.Text = string.format("%s · %s · Premove queued", sideLbl, getTimerModeLabel())
	elseif STATE.Searching then
		hudTitle.Text = string.format("ChessBlox · %s · Thinking...", sideLbl)
		hudSub.Text = string.format("Table %s · Ply %d · %s", tostring(st.id), tonumber(st.ply) or 0, lastExact and "SAN FEN" or "Board FEN")
	elseif res then
		local blurNote = (CONFIG.AutoPlay and CONFIG.PauseOnBlur and not STATE.WindowFocused) and " [PAUSED BLUR]" or ""
		local pvTag = (res.gmRank and res.gmRank > 1) and string.format(" PV%d -%dcp", res.gmRank, res.gmLossCp or 0) or ""
		hudTitle.Text = string.format("%s · %s%s (d%d · %dms)%s", res.san or res.best, res.source or "?", pvTag, res.depth or 0, res.ms or 0, blurNote)
		local pLabel = (STATE.AutoPhaseTag and STATE.AutoPhaseTag ~= "") and (STATE.AutoPhaseTag .. " ") or ""
		local extra = STATE.AutoPending and string.format("%s%.1fs", pLabel, math.max(0, STATE.AutoExpectedWait - (now - STATE.AutoPendingAt)))
			or (CONFIG.AutoPlay and "Auto ON" or "Manual")
		local rTag = CONFIG.TimerRandomizer and string.format("±%.1f", (tonumber(CONFIG.TimerRandomRange) or 0) * 0.5) or ""
		local pmTag = CONFIG.AggressivePremove and " · PM" or ""
		hudSub.Text = string.format("%s · %s · %s%s%s · %s", sideLbl, extra, getTimerModeLabel(), rTag, pmTag, CONFIG.PlayStyle)
	else
		hudTitle.Text = string.format("ChessBlox · %s · Waiting", sideLbl)
		hudSub.Text = string.format("Table %s · Ply %d", tostring(st.id), tonumber(st.ply) or 0)
	end

	evalBar.Visible = CONFIG.ShowEvalBar

	local drawRes = (res ~= nil and (not CONFIG.OnlyMyTurn or isMyTurn)) and res or (pm and { fromSq = pm.fromSq, toSq = pm.toSq } or nil)
	local showMove = drawRes ~= nil
	local flipped = (st.color == -1)

	-- 2D Board overlay
	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	local b2d = pg and pg:FindFirstChild("Board2D")
	local sqFrame = b2d and b2d:FindFirstChild("Board") and b2d.Board:FindFirstChild("Squares")
	if CONFIG.Show2DOverlay and b2d and b2d.Enabled and sqFrame and sqFrame.AbsoluteSize.X > 40 and showMove then
		local p = sqFrame.AbsolutePosition
		local sz = sqFrame.AbsoluteSize
		board2DProxy.Position = UDim2.fromOffset(p.X, p.Y)
		board2DProxy.Size = UDim2.fromOffset(sz.X, sz.Y)
		board2DProxy.Visible = true
		drawOverlay(ov2D, "2d", flipped, drawRes, accent, sz.X)
	else
		board2DProxy.Visible = false
		hideOverlay(ov2D)
	end

	-- 3D Table SurfaceGui overlay (aligned directly onto elevated invisible plate above tiles)
	if CONFIG.Show3DOverlay and t and t.board and t.board.Parent and type(t.sq) == "number" and showMove then
		local topOffset = (type(t.surface) == "number" and t.surface > 0) and t.surface or 0.0895
		local playSpan = 8 * t.sq
		overlayPart3D.Size = Vector3.new(playSpan, 0.002, playSpan)
		overlayPart3D.CFrame = t.board.CFrame * CFrame.new(0, topOffset + 0.006, 0)
		if surf3D.Adornee ~= overlayPart3D then
			surf3D.Adornee = overlayPart3D
		end
		ov3D.root.Size = UDim2.fromScale(1, 1)
		surf3D.Enabled = true
		drawOverlay(ov3D, "3d", false, drawRes, accent, 512)
	else
		surf3D.Enabled = false
		hideOverlay(ov3D)
	end
end))

globalEnv.__ChessBloxHubCleanup = function()
	STATE.Alive = false
	STATE.SearchGen = STATE.SearchGen + 1
	STATE.AutoGen = STATE.AutoGen + 1
	for _, c in ipairs(STATE.Connections) do
		pcall(function() c:Disconnect() end)
	end
	table.clear(STATE.Connections)
	pcall(function() overlayGui:Destroy() end)
	pcall(function() surf3D:Destroy() end)
	pcall(function() overlayPart3D:Destroy() end)
	if STATE.WsConn then
		pcall(function() STATE.WsConn:Close() end)
		STATE.WsConn = nil
	end
	if Library and type(Library.Unload) == "function" then
		pcall(function() Library:Unload() end)
	end
end

globalEnv.ChessBlox = {
	Version = HUB_VERSION,
	Config = CONFIG,
	Status = function()
		return {
			alive = STATE.Alive,
			connected = STATE.Api ~= nil,
			tablesCount = STATE.Tables and (function() local n=0 for _ in pairs(STATE.Tables) do n=n+1 end return n end)() or 0,
			engineMode = CONFIG.EngineMode,
			playStyle = CONFIG.PlayStyle,
			autoPlay = CONFIG.AutoPlay,
			timerMode = getTimerModeLabel(),
			randomizer = CONFIG.TimerRandomizer,
			randomRange = CONFIG.TimerRandomRange,
			aggressivePremove = CONFIG.AggressivePremove,
			premoveQueued = STATE.PremoveQueued and STATE.PremoveQueued.san or nil,
			searching = STATE.Searching,
			best = STATE.CurrentResult and STATE.CurrentResult.best or nil,
			san = STATE.CurrentResult and STATE.CurrentResult.san or nil,
			source = STATE.CurrentResult and STATE.CurrentResult.source or nil,
			fen = lastFen,
			exactFen = lastExact,
		}
	end,
	SetAutoPlay = function(on)
		CONFIG.AutoPlay = (on == true)
		if not CONFIG.AutoPlay then
			STATE.AutoGen = STATE.AutoGen + 1
			STATE.AutoPending = false
		end
		return CONFIG.AutoPlay
	end,
	SetPremove = function(on)
		CONFIG.AggressivePremove = (on == true)
		STATE.PremoveKey = ""
		STATE.PremoveGen = STATE.PremoveGen + 1
		if not CONFIG.AggressivePremove then
			cancelQueuedPremove()
		end
		return CONFIG.AggressivePremove
	end,
	Recalc = function()
		STATE.LastKey = ""
		STATE.Cache = {}
		STATE.CacheOrder = {}
	end,
	Cleanup = globalEnv.__ChessBloxHubCleanup,
}

connectToChessBox()
return string.format("BeverlyHub ChessBlox v%s loaded (tables=%s, ui=%s)", HUB_VERSION, tostring(globalEnv.ChessBlox.Status().tablesCount), tostring(Library ~= nil))
