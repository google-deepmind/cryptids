/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf157.Core.RM
public import Cryptids.Zf157.Core.PhysBase

/-!
# The register program of the 157-state machine as a named-register program
-/

@[expose] public section

namespace ConjectureMachines.Zf157.RM
open ZfcIndependentTm ZfcIndependentTm.VMCorrectness

def regOf (r : Fin 8) : Reg :=
  match r.val with
  | 0 => .W | 1 => .Y | 2 => .T | 3 => .L | 4 => .A | 5 => .D | 6 => .H | _ => .X

def finOf : Reg → Fin 8
  | .W => 0 | .Y => 1 | .T => 2 | .L => 3 | .A => 4 | .D => 5 | .H => 6 | .X => 7

theorem finOf_regOf (r : Fin 8) : finOf (regOf r) = r := by
  fin_cases r <;> rfl

theorem regOf_finOf (r : Reg) : regOf (finOf r) = r := by
  cases r <;> rfl

def toNI : RMInstr 8 z157Len → NI
  | .inc r q => .inc (regOf r) q.val
  | .decNZ r z nz => .dec (regOf r) z.val nz.val
  | .jmp q => .jmp q.val
  | .halt => .halt

/-- The physical register program with named registers and sites as numbers. -/
def z157N : NProg := fun n =>
  if h : n < z157Len then toNI (z157GhostProg ⟨n, h⟩) else .halt

/-! ## The formula word -/

/-- The 183 letters of the formula word. -/
def word157 : List Letter :=
  [.h, .d, .I, .plus, .a, .R, .D, .d, .I, .D, .d, .I, .d, .a, .I, .h, .a, .I, .I, .I, .h, .d,
   .I, .plus, .a, .I, .a, .I, .d, .I, .plus, .a, .d, .I, .plus, .P, .plus, .plus, .I, .h, .I,
   .I, .a, .d, .I, .plus, .plus, .a, .h, .I, .plus, .plus, .I, .d, .a, .I, .plus, .plus, .h,
   .a, .I, .plus, .plus, .I, .h, .d, .I, .plus, .plus, .plus, .I, .I, .h, .d, .I, .plus,
   .plus, .plus, .I, .a, .d, .h, .I, .plus, .plus, .I, .a, .d, .h, .I, .plus, .plus, .I, .a,
   .I, .plus, .I, .a, .d, .I, .plus, .plus, .a, .h, .I, .plus, .plus, .I, .a, .I, .plus, .d,
   .a, .I, .plus, .plus, .a, .I, .a, .I, .d, .I, .plus, .a, .I, .d, .I, .plus, .I, .h, .I,
   .plus, .a, .I, .h, .I, .plus, .d, .a, .I, .plus, .plus, .I, .d, .I, .plus, .d, .a, .I,
   .plus, .plus, .a, .I, .a, .I, .d, .I, .plus, .a, .I, .d, .I, .plus, .h, .d, .I, .plus,
   .plus, .plus, .I, .I, .d, .I, .plus, .a, .I, .plus, .I, .I, .P, .plus, .plus, .I]

set_option maxRecDepth 100000 in
theorem word157_end : 37 + wsum word157 = 2303 := by decide +kernel

set_option maxRecDepth 100000 in
theorem word157_ok : checkWord z157N word157 37 = true := by decide +kernel

/-! ## Checked blocks and sites outside the word -/

theorem ck_unpairA_25 : checkUnpair z157N .A 25 = true := by decide +kernel
theorem ck_popW_8 : checkPopW z157N 8 = true := by decide +kernel
theorem ck_unpairD_2325 : checkUnpair z157N .D 2325 = true := by decide +kernel
theorem ck_push_2335 : checkPush z157N 2335 = true := by decide +kernel
theorem ck_loadD_2345 : checkLoad z157N .D 2345 = true := by decide +kernel
theorem ck_popW_2350 : checkPopW z157N 2350 = true := by decide +kernel
theorem ck_triMul_2358 : checkTriMul z157N 2358 = true := by decide +kernel
theorem ck_push_2378 : checkPush z157N 2378 = true := by decide +kernel
theorem ck_loadA_2388 : checkLoad z157N .A 2388 = true := by decide +kernel
theorem ck_transfer_2393 : checkTransfer z157N 2393 2404 = true := by decide +kernel

theorem f0 : z157N 0 = .jmp 3 := by decide +kernel
theorem f1 : z157N 1 = .dec .X 4 3 := by decide +kernel
theorem f2 : z157N 2 = .dec .X 7 4 := by decide +kernel
theorem f3 : z157N 3 = .dec .H 2 1 := by decide +kernel
theorem f4 : z157N 4 = .jmp 2414 := by decide +kernel
theorem f5 : z157N 5 = .dec .H 6 5 := by decide +kernel
theorem f6 : z157N 6 = .dec .H 8 2418 := by decide +kernel
theorem f7 : z157N 7 = .halt := by decide +kernel
theorem f16 : z157N 16 = .dec .X 18 17 := by decide +kernel
theorem f17 : z157N 17 = .inc .H 16 := by decide +kernel
theorem f18 : z157N 18 = .dec .W 19 21 := by decide +kernel
theorem f19 : z157N 19 = .dec .T 20 19 := by decide +kernel
theorem f20 : z157N 20 = .inc .T 23 := by decide +kernel
theorem f21 : z157N 21 = .inc .W 22 := by decide +kernel
theorem f22 : z157N 22 = .dec .X 25 2419 := by decide +kernel
theorem f23 : z157N 23 = .dec .H 25 24 := by decide +kernel
theorem f24 : z157N 24 = .inc .T 2412 := by decide +kernel
theorem f35 : z157N 35 = .dec .A 2404 36 := by decide +kernel
theorem f36 : z157N 36 = .dec .A 2325 37 := by decide +kernel
theorem f2303 : z157N 2303 = .dec .A 2306 2304 := by decide +kernel
theorem f2304 : z157N 2304 = .inc .Y 2305 := by decide +kernel
theorem f2305 : z157N 2305 = .inc .X 2303 := by decide +kernel
theorem f2306 : z157N 2306 = .jmp 2309 := by decide +kernel
theorem f2307 : z157N 2307 = .dec .X 2310 2309 := by decide +kernel
theorem f2308 : z157N 2308 = .dec .X 2313 2310 := by decide +kernel
theorem f2309 : z157N 2309 = .dec .H 2308 2307 := by decide +kernel
theorem f2310 : z157N 2310 = .jmp 2415 := by decide +kernel
theorem f2311 : z157N 2311 = .dec .H 2312 2311 := by decide +kernel
theorem f2312 : z157N 2312 = .dec .H 2316 2420 := by decide +kernel
theorem f2313 : z157N 2313 = .dec .A 2325 2316 := by decide +kernel
theorem f2314 : z157N 2314 = .dec .Y 2318 2315 := by decide +kernel
theorem f2315 : z157N 2315 = .inc .X 2314 := by decide +kernel
theorem f2316 : z157N 2316 = .dec .D 2314 2317 := by decide +kernel
theorem f2317 : z157N 2317 = .inc .H 2316 := by decide +kernel
theorem f2318 : z157N 2318 = .jmp 2321 := by decide +kernel
theorem f2319 : z157N 2319 = .dec .X 2322 2321 := by decide +kernel
theorem f2320 : z157N 2320 = .dec .X 2325 2322 := by decide +kernel
theorem f2321 : z157N 2321 = .dec .H 2320 2319 := by decide +kernel
theorem f2322 : z157N 2322 = .jmp 2416 := by decide +kernel
theorem f2323 : z157N 2323 = .dec .H 2324 2323 := by decide +kernel
theorem f2324 : z157N 2324 = .dec .H 2378 2371 := by decide +kernel
theorem f2369 : z157N 2369 = .dec .T 2371 2370 := by decide +kernel
theorem f2370 : z157N 2370 = .inc .X 2369 := by decide +kernel
theorem f2371 : z157N 2371 = .jmp 2374 := by decide +kernel
theorem f2372 : z157N 2372 = .dec .X 2375 2374 := by decide +kernel
theorem f2373 : z157N 2373 = .dec .X 2378 2375 := by decide +kernel
theorem f2374 : z157N 2374 = .dec .H 2373 2372 := by decide +kernel
theorem f2375 : z157N 2375 = .jmp 2417 := by decide +kernel
theorem f2376 : z157N 2376 = .dec .H 2377 2376 := by decide +kernel
theorem f2377 : z157N 2377 = .dec .H 2404 2395 := by decide +kernel
theorem f2404 : z157N 2404 = .dec .T 2406 2405 := by decide +kernel
theorem f2405 : z157N 2405 = .inc .X 2404 := by decide +kernel
theorem f2406 : z157N 2406 = .dec .H 2409 2407 := by decide +kernel
theorem f2407 : z157N 2407 = .inc .T 2408 := by decide +kernel
theorem f2408 : z157N 2408 = .inc .X 2406 := by decide +kernel
theorem f2409 : z157N 2409 = .dec .X 2411 2410 := by decide +kernel
theorem f2410 : z157N 2410 = .inc .H 2409 := by decide +kernel
theorem f2411 : z157N 2411 = .inc .X 0 := by decide +kernel
theorem f2412 : z157N 2412 = .inc .A 2413 := by decide +kernel
theorem f2413 : z157N 2413 = .inc .L 23 := by decide +kernel
theorem f2414 : z157N 2414 = .dec .X 5 2414 := by decide +kernel
theorem f2415 : z157N 2415 = .dec .X 2311 2415 := by decide +kernel
theorem f2416 : z157N 2416 = .dec .X 2323 2416 := by decide +kernel
theorem f2417 : z157N 2417 = .dec .X 2376 2417 := by decide +kernel

end ConjectureMachines.Zf157.RM
