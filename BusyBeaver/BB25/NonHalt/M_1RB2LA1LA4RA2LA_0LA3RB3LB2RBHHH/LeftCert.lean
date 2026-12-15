/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.Core

/-!
# `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` (`BB(2,5)` `#36`) — left boundary certificate (`LeftCert`)

The price book `leftBook` for the 85 crystal positions and
`leftCert : Borders leftBook ∧ Prices leftBook`. Each of the 85 units (`cutK`, `costK`) is checked
by `decide +kernel`; `coversSum` assembles them.
-/

public section

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
open Tree

private def Covers (P : Nat → Prop) (start len : Nat) := ∀ k, start ≤ k → k < start + len → P k

private theorem coversOne {P : Nat → Prop} {n : Nat} (h : P n) : Covers P n 1 := by
  intro k a b; rw [show k=n by omega]; exact h

private theorem coversSum {P : Nat → Prop} {n k r : Nat}
    (a : Covers P n k) (b : Covers P (n+k) r) : Covers P n (k+r) := by
  intro i l u
  by_cases h : i < n+k
  · exact a _ l h
  exact b _ (by omega) (by omega)

private def portion (A : Book) (k : Nat) :=
  let j : J := jump 0 k
  borders A j = true ∧ ∃ pl, probe A j pl [] = true

private theorem total {A : Book} (h : Covers (portion A) 0 85) : Borders A ∧ Prices A := by
  have ok : ∀ j : J, borders A j = true ∧ ∃ pl, probe A j pl [] = true := by
    intro j
    have z := h j.val (Nat.zero_le _) (by have := j.isLt; omega)
    have e : jump 0 j.val = j := Fin.ext (by simp [jump,Nat.mod_eq_of_lt j.isLt])
    unfold portion at z; rw [e] at z; exact z
  exact ⟨fun j => (ok j).1, prices_ok (fun j => (ok j).2)⟩
private def ct0 := fork (leaf 4) (leaf 0)
private def ct1 := fork ct0 (leaf 4)
private def ct2 := fork (leaf 4) ct1
private def ct3 := fork ct0 ct1
private def ct4 := fork ct3 (leaf 4)
private def ct5 := fork ct2 ct4
private def ct6 := fork (leaf 0) (leaf 4)
private def ct7 := fork (leaf 0) ct6
private def ct8 := fork (leaf 4) ct7
private def ct9 := fork ct8 (leaf 0)
private def ct10 := fork ct0 ct2
private def ct11 := fork ct8 ct10
private def ct12 := fork ct9 ct11
private def ct13 := fork ct5 ct12
private def ct14 := fork ct1 (leaf 4)
private def ct15 := fork ct2 ct14
private def ct16 := fork (leaf 4) ct10
private def ct17 := fork ct9 ct16
private def ct18 := fork ct15 ct17
private def ct19 := fork ct8 ct1
private def ct20 := fork ct0 ct19
private def ct21 := fork (leaf 4) ct20
private def ct22 := fork ct2 (leaf 4)
private def ct23 := fork ct2 ct22
private def ct24 := fork ct16 ct23
private def ct25 := fork ct21 ct24
private def ct26 := fork ct18 ct25
private def ct27 := fork ct13 ct26
private def ct28 := fork (leaf 0) ct27
private def ct29 := fork (leaf 6) (leaf 22)
private def ct30 := fork ct29 (leaf 6)
private def ct31 := fork (leaf 6) ct30
private def ct32 := fork (leaf 6) ct31
private def ct33 := fork ct32 (leaf 6)
private def ct34 := fork ct33 (leaf 0)
private def ct35 := fork (leaf 6) (leaf 0)
private def row0 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct28 else (if k < 2 then
    ct34 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if k < 9
    then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k < 10
    then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct37 := fork (leaf 0) (leaf 16)
private def ct38 := fork ct37 (leaf 0)
private def ct39 := fork (leaf 0) ct38
private def ct40 := fork (leaf 0) ct39
private def ct41 := fork (leaf 16) (leaf 14)
private def ct42 := fork ct41 (leaf 14)
private def ct43 := fork (leaf 32) (leaf 50)
private def ct44 := fork (leaf 32) ct43
private def ct45 := fork ct41 ct44
private def ct46 := fork ct42 ct45
private def ct47 := fork (leaf 0) ct46
private def ct48 := fork (leaf 0) ct47
private def ct49 := fork (leaf 0) ct48
private def ct50 := fork (leaf 0) ct49
private def ct51 := fork ct40 ct50
private def ct52 := fork ct51 ct35
private def ct53 := fork ct40 (leaf 0)
private def row1 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct52 else (if k < 2 then
    ct53 else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf 0))))
    else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0))) else
    (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else (leaf
    0)))))
private def ct55 := fork (leaf 26) (leaf 12)
private def ct56 := fork ct55 (leaf 26)
private def ct57 := fork (leaf 26) ct56
private def ct58 := fork ct55 ct57
private def ct59 := fork (leaf 12) ct58
private def ct60 := fork ct59 (leaf 6)
private def ct61 := fork ct60 (leaf 0)
private def ct62 := fork (leaf 0) ct61
private def row2 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct62 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct64 := fork ct16 (leaf 0)
private def ct65 := fork ct2 (leaf 0)
private def ct66 := fork ct0 ct16
private def ct67 := fork ct22 ct66
private def ct68 := fork ct65 ct67
private def ct69 := fork ct24 ct68
private def ct70 := fork ct64 ct69
private def ct71 := fork (leaf 0) ct70
private def ct72 := fork (leaf 20) (leaf 6)
private def ct73 := fork ct72 (leaf 20)
private def ct74 := fork (leaf 20) ct73
private def ct75 := fork ct74 (leaf 6)
private def ct76 := fork ct72 ct74
private def ct77 := fork (leaf 20) ct76
private def ct78 := fork ct75 ct77
private def ct79 := fork (leaf 6) ct78
private def ct80 := fork ct79 (leaf 0)
private def row3 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct71 else (if k < 2 then
    ct80 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if k < 9
    then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k < 10
    then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct82 := fork (leaf 14) (leaf 0)
private def ct83 := fork ct82 (leaf 14)
private def ct84 := fork (leaf 14) ct83
private def ct85 := fork ct84 (leaf 0)
private def ct86 := fork ct84 (leaf 14)
private def ct87 := fork ct82 ct84
private def ct88 := fork (leaf 14) ct87
private def ct89 := fork ct82 ct88
private def ct90 := fork ct86 ct89
private def ct91 := fork ct85 ct90
private def ct92 := fork (leaf 0) ct91
private def ct93 := fork (leaf 6) (leaf 14)
private def ct94 := fork (leaf 6) ct93
private def ct95 := fork (leaf 6) ct94
private def ct96 := fork (leaf 6) ct95
private def ct97 := fork (leaf 6) ct96
private def ct98 := fork (leaf 6) ct97
private def ct99 := fork (leaf 6) ct98
private def ct100 := fork (leaf 6) ct99
private def ct101 := fork (leaf 6) ct100
private def ct102 := fork ct101 (leaf 0)
private def ct103 := fork ct92 ct102
private def row4 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct103 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct105 := fork (leaf 0) (leaf 8)
private def ct106 := fork (leaf 0) ct105
private def ct107 := fork (leaf 0) ct106
private def ct108 := fork (leaf 0) ct107
private def ct109 := fork (leaf 0) ct108
private def ct110 := fork (leaf 0) ct109
private def ct111 := fork (leaf 0) ct110
private def ct112 := fork (leaf 0) ct111
private def ct113 := fork (leaf 0) ct112
private def ct114 := fork (leaf 10) (leaf 6)
private def ct115 := fork ct114 (leaf 10)
private def ct116 := fork (leaf 10) ct115
private def ct117 := fork ct116 (leaf 6)
private def ct118 := fork (leaf 6) (leaf 8)
private def ct119 := fork (leaf 6) ct118
private def ct120 := fork (leaf 6) ct119
private def ct121 := fork (leaf 6) ct120
private def ct122 := fork (leaf 6) ct121
private def ct123 := fork (leaf 8) (leaf 6)
private def ct124 := fork (leaf 8) (leaf 26)
private def ct125 := fork (leaf 8) ct124
private def ct126 := fork ct124 ct125
private def ct127 := fork ct123 ct126
private def ct128 := fork (leaf 6) ct127
private def ct129 := fork (leaf 6) ct128
private def ct130 := fork ct122 ct129
private def ct131 := fork (leaf 6) ct130
private def ct132 := fork ct117 ct131
private def ct133 := fork ct132 (leaf 0)
private def ct134 := fork ct113 ct133
private def row5 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct134 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct136 := fork (leaf 2) (leaf 0)
private def ct137 := fork ct136 (leaf 2)
private def ct138 := fork ct136 ct137
private def ct139 := fork ct138 (leaf 0)
private def ct140 := fork (leaf 2) ct137
private def ct141 := fork ct137 (leaf 2)
private def ct142 := fork ct140 ct141
private def ct143 := fork (leaf 20) (leaf 2)
private def ct144 := fork ct143 (leaf 2)
private def ct145 := fork ct144 (leaf 0)
private def ct146 := fork (leaf 38) (leaf 0)
private def ct147 := fork (leaf 38) (leaf 20)
private def ct148 := fork (leaf 2) (leaf 20)
private def ct149 := fork ct136 ct148
private def ct150 := fork ct147 ct149
private def ct151 := fork ct146 ct150
private def ct152 := fork ct144 ct151
private def ct153 := fork ct145 ct152
private def ct154 := fork ct142 ct153
private def ct155 := fork ct139 ct154
private def ct156 := fork ct24 ct155
private def ct157 := fork ct72 (leaf 6)
private def ct158 := fork ct157 (leaf 6)
private def ct159 := fork ct158 (leaf 6)
private def ct160 := fork (leaf 6) (leaf 20)
private def ct161 := fork (leaf 6) ct160
private def ct162 := fork (leaf 6) ct161
private def ct163 := fork (leaf 6) ct162
private def ct164 := fork (leaf 6) ct163
private def ct165 := fork (leaf 6) ct164
private def ct166 := fork (leaf 6) ct165
private def ct167 := fork (leaf 6) ct166
private def ct168 := fork ct159 ct167
private def ct169 := fork ct168 (leaf 0)
private def ct170 := fork ct156 ct169
private def ct171 := fork ct64 (leaf 0)
private def ct172 := fork ct3 (leaf 0)
private def ct173 := fork ct172 (leaf 0)
private def ct174 := fork ct173 (leaf 0)
private def ct175 := fork ct0 (leaf 0)
private def ct176 := fork ct175 (leaf 0)
private def ct177 := fork ct176 (leaf 0)
private def ct178 := fork ct177 (leaf 0)
private def row6 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct170 else (if k < 2 then
    ct171 else ct174)) else (if k < 4 then ct178 else (if k < 5 then ct177 else ct177))) else (if
    k < 9 then (if k < 7 then ct176 else (if k < 8 then ct176 else ct175)) else (if k < 11 then (if
    k < 10 then ct175 else ct0) else (if k < 12 then ct0 else (leaf 4)))))
private def ct180 := fork ct82 (leaf 0)
private def ct181 := fork ct180 (leaf 0)
private def ct182 := fork (leaf 0) ct87
private def ct183 := fork (leaf 0) ct182
private def ct184 := fork (leaf 0) ct183
private def ct185 := fork (leaf 0) ct184
private def ct186 := fork ct181 ct185
private def ct187 := fork (leaf 32) (leaf 6)
private def ct188 := fork ct187 (leaf 32)
private def ct189 := fork (leaf 32) ct188
private def ct190 := fork ct189 (leaf 6)
private def ct191 := fork ct187 ct188
private def ct192 := fork ct191 (leaf 6)
private def ct193 := fork ct187 ct189
private def ct194 := fork (leaf 32) ct193
private def ct195 := fork ct192 ct194
private def ct196 := fork ct190 ct195
private def ct197 := fork ct196 (leaf 0)
private def ct198 := fork ct186 ct197
private def ct199 := fork ct181 (leaf 0)
private def ct200 := fork ct199 (leaf 0)
private def ct201 := fork ct200 (leaf 0)
private def row7 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct198 else (if k < 2 then
    ct201 else ct200)) else (if k < 4 then ct200 else (if k < 5 then ct199 else ct199))) else (if
    k < 9 then (if k < 7 then ct181 else (if k < 8 then ct181 else ct180)) else (if k < 11 then (if
    k < 10 then ct180 else ct82) else (if k < 12 then ct82 else (leaf 14)))))
private def ct203 := fork (leaf 26) (leaf 0)
private def ct204 := fork ct203 (leaf 26)
private def ct205 := fork (leaf 26) ct204
private def ct206 := fork ct203 ct205
private def ct207 := fork (leaf 26) ct206
private def ct208 := fork ct205 (leaf 26)
private def ct209 := fork ct205 ct208
private def ct210 := fork ct207 ct209
private def ct211 := fork ct203 ct204
private def ct212 := fork ct211 (leaf 0)
private def ct213 := fork ct204 (leaf 26)
private def ct214 := fork ct205 ct213
private def ct215 := fork ct203 ct207
private def ct216 := fork ct214 ct215
private def ct217 := fork ct212 ct216
private def ct218 := fork ct210 ct217
private def ct219 := fork (leaf 26) (leaf 6)
private def ct220 := fork ct219 (leaf 26)
private def ct221 := fork (leaf 26) ct220
private def ct222 := fork ct221 (leaf 6)
private def ct223 := fork ct219 ct220
private def ct224 := fork ct223 (leaf 6)
private def ct225 := fork ct219 ct221
private def ct226 := fork (leaf 26) ct225
private def ct227 := fork ct224 ct226
private def ct228 := fork ct222 ct227
private def ct229 := fork ct228 (leaf 0)
private def ct230 := fork ct218 ct229
private def ct231 := fork ct207 (leaf 0)
private def ct232 := fork ct231 (leaf 0)
private def ct233 := fork ct212 (leaf 0)
private def ct234 := fork ct233 (leaf 0)
private def ct235 := fork ct203 (leaf 0)
private def ct236 := fork ct235 (leaf 0)
private def ct237 := fork ct236 (leaf 0)
private def ct238 := fork ct237 (leaf 0)
private def row8 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct230 else (if k < 2 then
    ct232 else ct234)) else (if k < 4 then ct238 else (if k < 5 then ct237 else ct237))) else (if
    k < 9 then (if k < 7 then ct236 else (if k < 8 then ct236 else ct235)) else (if k < 11 then (if
    k < 10 then ct235 else ct203) else (if k < 12 then ct203 else (leaf 26)))))
private def ct240 := fork (leaf 20) (leaf 0)
private def ct241 := fork ct240 (leaf 20)
private def ct242 := fork (leaf 20) ct241
private def ct243 := fork ct240 ct242
private def ct244 := fork (leaf 20) ct243
private def ct245 := fork ct242 (leaf 20)
private def ct246 := fork ct242 ct245
private def ct247 := fork ct244 ct246
private def ct248 := fork ct240 ct241
private def ct249 := fork ct248 (leaf 0)
private def ct250 := fork ct241 (leaf 20)
private def ct251 := fork ct242 ct250
private def ct252 := fork ct240 ct244
private def ct253 := fork ct251 ct252
private def ct254 := fork ct249 ct253
private def ct255 := fork ct247 ct254
private def ct256 := fork (leaf 22) (leaf 18)
private def ct257 := fork (leaf 38) (leaf 54)
private def ct258 := fork (leaf 38) ct257
private def ct259 := fork (leaf 22) ct258
private def ct260 := fork ct256 ct259
private def ct261 := fork (leaf 38) ct260
private def ct262 := fork ct261 (leaf 12)
private def ct263 := fork (leaf 20) (leaf 10)
private def ct264 := fork ct263 ct73
private def ct265 := fork ct264 (leaf 6)
private def ct266 := fork (leaf 20) (leaf 38)
private def ct267 := fork ct266 (leaf 20)
private def ct268 := fork ct267 (leaf 20)
private def ct269 := fork ct268 ct76
private def ct270 := fork ct265 ct269
private def ct271 := fork ct262 ct270
private def ct272 := fork ct271 (leaf 0)
private def ct273 := fork ct255 ct272
private def ct274 := fork ct244 (leaf 0)
private def ct275 := fork ct274 (leaf 0)
private def ct276 := fork ct249 (leaf 0)
private def ct277 := fork ct276 (leaf 0)
private def ct278 := fork ct240 (leaf 0)
private def ct279 := fork ct278 (leaf 0)
private def ct280 := fork ct279 (leaf 0)
private def ct281 := fork ct280 (leaf 0)
private def row9 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct273 else (if k < 2 then
    ct275 else ct277)) else (if k < 4 then ct281 else (if k < 5 then ct280 else ct280))) else (if
    k < 9 then (if k < 7 then ct279 else (if k < 8 then ct279 else ct278)) else (if k < 11 then (if
    k < 10 then ct278 else ct240) else (if k < 12 then ct240 else (leaf 20)))))
private def ct283 := fork ct82 ct83
private def ct284 := fork ct283 (leaf 0)
private def ct285 := fork ct284 ct88
private def ct286 := fork ct85 ct285
private def ct287 := fork ct83 (leaf 0)
private def ct288 := fork ct287 ct88
private def ct289 := fork ct86 ct288
private def ct290 := fork ct82 ct87
private def ct291 := fork ct83 (leaf 14)
private def ct292 := fork ct84 ct291
private def ct293 := fork ct283 ct292
private def ct294 := fork ct88 ct293
private def ct295 := fork ct290 ct294
private def ct296 := fork ct289 ct295
private def ct297 := fork ct286 ct296
private def ct298 := fork (leaf 0) ct297
private def ct299 := fork (leaf 18) (leaf 32)
private def ct300 := fork ct299 (leaf 32)
private def ct301 := fork (leaf 32) ct300
private def ct302 := fork (leaf 16) (leaf 12)
private def ct303 := fork (leaf 32) (leaf 12)
private def ct304 := fork (leaf 48) (leaf 32)
private def ct305 := fork (leaf 32) ct304
private def ct306 := fork (leaf 32) ct305
private def ct307 := fork ct303 ct306
private def ct308 := fork (leaf 16) ct307
private def ct309 := fork ct302 ct308
private def ct310 := fork ct301 ct309
private def ct311 := fork ct310 (leaf 6)
private def ct312 := fork ct311 (leaf 0)
private def ct313 := fork (leaf 32) (leaf 18)
private def ct314 := fork (leaf 32) ct299
private def ct315 := fork ct313 ct314
private def ct316 := fork ct313 ct315
private def ct317 := fork ct316 (leaf 12)
private def ct318 := fork ct317 (leaf 6)
private def ct319 := fork ct318 (leaf 0)
private def ct320 := fork ct313 (leaf 18)
private def ct321 := fork ct320 (leaf 12)
private def ct322 := fork ct321 (leaf 6)
private def ct323 := fork ct322 (leaf 0)
private def ct324 := fork ct313 (leaf 12)
private def ct325 := fork ct324 (leaf 6)
private def ct326 := fork ct325 (leaf 0)
private def ct327 := fork ct303 (leaf 6)
private def ct328 := fork ct327 (leaf 0)
private def ct329 := fork ct187 (leaf 0)
private def ct330 := fork (leaf 32) (leaf 0)
private def row10 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct298 else (if k < 2 then
    ct312 else ct319)) else (if k < 4 then ct323 else (if k < 5 then ct326 else ct326))) else (if
    k < 9 then (if k < 7 then ct328 else (if k < 8 then ct328 else ct329)) else (if k < 11 then (if
    k < 10 then ct329 else ct330) else (if k < 12 then ct330 else (leaf 32)))))
private def ct332 := fork (leaf 8) (leaf 0)
private def ct333 := fork ct332 (leaf 8)
private def ct334 := fork (leaf 8) ct333
private def ct335 := fork ct332 ct334
private def ct336 := fork ct332 ct335
private def ct337 := fork ct336 (leaf 0)
private def ct338 := fork (leaf 26) (leaf 8)
private def ct339 := fork (leaf 26) ct338
private def ct340 := fork (leaf 8) ct339
private def ct341 := fork ct340 ct335
private def ct342 := fork ct332 ct333
private def ct343 := fork ct333 (leaf 8)
private def ct344 := fork ct334 ct343
private def ct345 := fork ct342 ct344
private def ct346 := fork ct341 ct345
private def ct347 := fork ct334 (leaf 0)
private def ct348 := fork ct334 (leaf 8)
private def ct349 := fork ct333 (leaf 0)
private def ct350 := fork (leaf 8) ct335
private def ct351 := fork ct349 ct350
private def ct352 := fork ct348 ct351
private def ct353 := fork ct347 ct352
private def ct354 := fork ct346 ct353
private def ct355 := fork ct337 ct354
private def ct356 := fork (leaf 0) ct355
private def ct357 := fork (leaf 12) ct56
private def ct358 := fork (leaf 12) (leaf 26)
private def ct359 := fork ct358 (leaf 26)
private def ct360 := fork ct359 (leaf 26)
private def ct361 := fork ct357 ct360
private def ct362 := fork ct57 ct361
private def ct363 := fork (leaf 26) (leaf 42)
private def ct364 := fork ct363 (leaf 26)
private def ct365 := fork ct219 ct364
private def ct366 := fork (leaf 26) ct365
private def ct367 := fork ct219 ct366
private def ct368 := fork (leaf 10) ct367
private def ct369 := fork ct117 ct368
private def ct370 := fork ct362 ct369
private def ct371 := fork ct370 (leaf 0)
private def ct372 := fork (leaf 12) ct358
private def ct373 := fork (leaf 26) ct372
private def ct374 := fork ct55 ct373
private def ct375 := fork ct55 ct374
private def ct376 := fork ct375 (leaf 6)
private def ct377 := fork ct376 (leaf 0)
private def ct378 := fork ct55 (leaf 12)
private def ct379 := fork ct378 (leaf 12)
private def ct380 := fork ct379 (leaf 6)
private def ct381 := fork ct380 (leaf 0)
private def ct382 := fork ct378 (leaf 6)
private def ct383 := fork ct382 (leaf 0)
private def ct384 := fork ct55 (leaf 6)
private def ct385 := fork ct384 (leaf 0)
private def ct386 := fork ct219 (leaf 0)
private def row11 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct356 else (if k < 2 then
    ct371 else ct377)) else (if k < 4 then ct381 else (if k < 5 then ct383 else ct383))) else (if
    k < 9 then (if k < 7 then ct385 else (if k < 8 then ct385 else ct386)) else (if k < 11 then (if
    k < 10 then ct386 else ct203) else (if k < 12 then ct203 else (leaf 26)))))
private def ct388 := fork ct138 (leaf 2)
private def ct389 := fork ct140 ct388
private def ct390 := fork ct140 (leaf 0)
private def ct391 := fork ct136 ct140
private def ct392 := fork (leaf 2) ct391
private def ct393 := fork ct390 ct392
private def ct394 := fork ct389 ct393
private def ct395 := fork ct136 ct392
private def ct396 := fork ct142 ct395
private def ct397 := fork ct140 (leaf 2)
private def ct398 := fork ct140 ct397
private def ct399 := fork ct392 ct398
private def ct400 := fork ct392 ct399
private def ct401 := fork ct396 ct400
private def ct402 := fork ct394 ct401
private def ct403 := fork (leaf 0) ct402
private def ct404 := fork (leaf 20) ct161
private def ct405 := fork ct404 (leaf 6)
private def ct406 := fork ct73 ct161
private def ct407 := fork ct157 ct406
private def ct408 := fork ct405 ct407
private def ct409 := fork ct408 (leaf 6)
private def ct410 := fork ct409 (leaf 0)
private def ct411 := fork ct159 (leaf 0)
private def ct412 := fork ct158 (leaf 0)
private def ct413 := fork ct157 (leaf 0)
private def ct414 := fork ct72 (leaf 0)
private def row12 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct403 else (if k < 2 then
    ct410 else ct411)) else (if k < 4 then ct411 else (if k < 5 then ct412 else ct412))) else (if
    k < 9 then (if k < 7 then ct413 else (if k < 8 then ct413 else ct414)) else (if k < 11 then (if
    k < 10 then ct414 else ct240) else (if k < 12 then ct240 else (leaf 20)))))
private def ct416 := fork (leaf 14) (leaf 6)
private def ct417 := fork ct416 (leaf 14)
private def ct418 := fork (leaf 14) ct417
private def ct419 := fork (leaf 0) (leaf 14)
private def ct420 := fork (leaf 0) ct419
private def ct421 := fork (leaf 14) ct420
private def ct422 := fork ct421 (leaf 14)
private def ct423 := fork ct418 ct422
private def ct424 := fork ct423 ct288
private def ct425 := fork ct419 (leaf 14)
private def ct426 := fork (leaf 0) ct425
private def ct427 := fork ct419 ct426
private def ct428 := fork (leaf 0) ct427
private def ct429 := fork ct82 ct428
private def ct430 := fork ct82 ct421
private def ct431 := fork ct82 ct430
private def ct432 := fork ct431 ct292
private def ct433 := fork ct88 ct432
private def ct434 := fork ct429 ct433
private def ct435 := fork ct424 ct434
private def ct436 := fork (leaf 24) (leaf 18)
private def ct437 := fork ct436 (leaf 12)
private def ct438 := fork ct437 (leaf 6)
private def ct439 := fork ct438 (leaf 0)
private def ct440 := fork ct435 ct439
private def ct441 := fork (leaf 14) ct94
private def ct442 := fork ct441 ct420
private def ct443 := fork ct442 (leaf 0)
private def ct444 := fork ct82 ct283
private def ct445 := fork (leaf 0) ct83
private def ct446 := fork (leaf 0) ct445
private def ct447 := fork ct444 ct446
private def ct448 := fork ct181 ct447
private def ct449 := fork ct443 ct448
private def ct450 := fork ct449 (leaf 0)
private def ct451 := fork ct416 (leaf 0)
private def ct452 := fork ct451 (leaf 0)
private def ct453 := fork ct452 (leaf 0)
private def ct454 := fork ct453 (leaf 0)
private def row13 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct440 else (if k < 2 then
    ct450 else ct199)) else (if k < 4 then ct454 else (if k < 5 then ct199 else ct199))) else (if
    k < 9 then (if k < 7 then ct181 else (if k < 8 then ct181 else ct180)) else (if k < 11 then (if
    k < 10 then ct180 else ct82) else (if k < 12 then ct82 else (leaf 14)))))
private def ct456 := fork ct105 (leaf 8)
private def ct457 := fork (leaf 0) ct456
private def ct458 := fork ct105 ct457
private def ct459 := fork (leaf 0) ct458
private def ct460 := fork ct332 ct459
private def ct461 := fork ct460 (leaf 0)
private def ct462 := fork (leaf 8) ct106
private def ct463 := fork ct332 ct462
private def ct464 := fork ct332 ct463
private def ct465 := fork ct464 ct344
private def ct466 := fork ct350 ct465
private def ct467 := fork ct462 ct106
private def ct468 := fork ct467 (leaf 0)
private def ct469 := fork (leaf 8) (leaf 24)
private def ct470 := fork (leaf 8) ct469
private def ct471 := fork (leaf 8) ct470
private def ct472 := fork ct462 ct471
private def ct473 := fork ct334 ct472
private def ct474 := fork ct473 ct351
private def ct475 := fork ct468 ct474
private def ct476 := fork ct466 ct475
private def ct477 := fork ct461 ct476
private def ct478 := fork (leaf 0) ct477
private def ct479 := fork (leaf 18) (leaf 12)
private def ct480 := fork ct479 (leaf 6)
private def ct481 := fork ct480 (leaf 0)
private def ct482 := fork (leaf 18) (leaf 6)
private def ct483 := fork ct482 (leaf 0)
private def ct484 := fork (leaf 18) (leaf 0)
private def row14 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct478 else (if k < 2 then
    ct481 else ct481)) else (if k < 4 then ct481 else (if k < 5 then ct481 else ct481))) else (if
    k < 9 then (if k < 7 then ct481 else (if k < 8 then ct481 else ct483)) else (if k < 11 then (if
    k < 10 then ct483 else ct484) else (if k < 12 then ct484 else (leaf 18)))))
private def ct486 := fork (leaf 12) (leaf 6)
private def ct487 := fork ct486 (leaf 0)
private def ct488 := fork (leaf 0) (leaf 2)
private def ct489 := fork (leaf 0) ct488
private def ct490 := fork (leaf 2) ct489
private def ct491 := fork ct490 (leaf 0)
private def ct492 := fork ct491 ct392
private def ct493 := fork ct389 ct492
private def ct494 := fork ct142 ct492
private def ct495 := fork ct494 ct400
private def ct496 := fork ct493 ct495
private def ct497 := fork ct487 ct496
private def ct498 := fork (leaf 12) (leaf 0)
private def row15 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct497 else (if k < 2 then
    ct487 else ct487)) else (if k < 4 then ct487 else (if k < 5 then ct487 else ct487))) else (if
    k < 9 then (if k < 7 then ct487 else (if k < 8 then ct487 else ct487)) else (if k < 11 then (if
    k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct500 := fork (leaf 12) (leaf 14)
private def ct501 := fork (leaf 12) ct500
private def ct502 := fork (leaf 12) ct501
private def ct503 := fork (leaf 30) (leaf 48)
private def ct504 := fork (leaf 30) ct503
private def ct505 := fork ct500 ct504
private def ct506 := fork ct502 ct505
private def ct507 := fork (leaf 0) ct506
private def ct508 := fork (leaf 0) ct507
private def ct509 := fork (leaf 0) ct508
private def ct510 := fork ct181 ct181
private def ct511 := fork ct509 ct510
private def ct512 := fork (leaf 0) ct511
private def ct513 := fork ct35 ct512
private def row16 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct513 else (if k < 2 then
    ct35 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if k < 9
    then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k < 10
    then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct515 := fork (leaf 18) (leaf 24)
private def ct516 := fork (leaf 18) ct515
private def ct517 := fork (leaf 18) ct516
private def ct518 := fork ct517 (leaf 18)
private def ct519 := fork ct518 (leaf 12)
private def ct520 := fork (leaf 24) (leaf 10)
private def ct521 := fork (leaf 24) (leaf 6)
private def ct522 := fork ct521 (leaf 24)
private def ct523 := fork ct520 ct522
private def ct524 := fork ct523 (leaf 6)
private def ct525 := fork ct114 ct116
private def ct526 := fork (leaf 24) ct525
private def ct527 := fork ct524 ct526
private def ct528 := fork ct519 ct527
private def ct529 := fork ct528 (leaf 0)
private def ct530 := fork (leaf 0) ct529
private def row17 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct530 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct532 := fork ct139 ct392
private def ct533 := fork ct390 ct532
private def ct534 := fork ct137 (leaf 0)
private def ct535 := fork ct534 ct392
private def ct536 := fork ct397 ct535
private def ct537 := fork ct136 ct391
private def ct538 := fork ct138 ct142
private def ct539 := fork ct392 ct538
private def ct540 := fork ct537 ct539
private def ct541 := fork ct536 ct540
private def ct542 := fork ct533 ct541
private def ct543 := fork (leaf 0) ct542
private def ct544 := fork (leaf 12) (leaf 18)
private def ct545 := fork (leaf 12) ct544
private def ct546 := fork (leaf 12) ct545
private def ct547 := fork (leaf 12) ct546
private def ct548 := fork (leaf 12) ct547
private def ct549 := fork ct548 (leaf 12)
private def ct550 := fork ct549 (leaf 6)
private def ct551 := fork ct550 (leaf 0)
private def row18 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct543 else (if k < 2 then
    ct551 else ct487)) else (if k < 4 then ct487 else (if k < 5 then ct487 else ct487))) else (if
    k < 9 then (if k < 7 then ct487 else (if k < 8 then ct487 else ct487)) else (if k < 11 then (if
    k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct553 := fork ct498 (leaf 12)
private def ct554 := fork (leaf 12) ct553
private def ct555 := fork ct498 ct554
private def ct556 := fork ct498 ct555
private def ct557 := fork ct556 (leaf 0)
private def ct558 := fork (leaf 12) ct555
private def ct559 := fork ct498 ct553
private def ct560 := fork ct553 (leaf 12)
private def ct561 := fork ct554 ct560
private def ct562 := fork ct559 ct561
private def ct563 := fork ct558 ct562
private def ct564 := fork ct563 (leaf 0)
private def ct565 := fork ct557 ct564
private def ct566 := fork (leaf 0) ct565
private def ct567 := fork (leaf 6) (leaf 12)
private def ct568 := fork (leaf 6) ct567
private def ct569 := fork (leaf 6) ct568
private def ct570 := fork (leaf 6) ct569
private def ct571 := fork (leaf 6) ct570
private def ct572 := fork (leaf 6) ct571
private def ct573 := fork (leaf 6) ct572
private def ct574 := fork ct573 (leaf 6)
private def ct575 := fork ct574 (leaf 0)
private def row19 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct566 else (if k < 2 then
    ct575 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if k < 9
    then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k < 10
    then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct577 := fork (leaf 0) (leaf 6)
private def ct578 := fork (leaf 0) ct577
private def ct579 := fork (leaf 0) ct578
private def ct580 := fork (leaf 0) ct579
private def ct581 := fork (leaf 0) ct580
private def ct582 := fork (leaf 0) ct581
private def ct583 := fork (leaf 0) ct582
private def ct584 := fork ct583 (leaf 0)
private def ct585 := fork (leaf 6) (leaf 24)
private def ct586 := fork (leaf 6) ct585
private def ct587 := fork ct521 ct586
private def ct588 := fork ct521 ct587
private def ct589 := fork (leaf 6) ct588
private def ct590 := fork (leaf 6) ct589
private def ct591 := fork (leaf 6) ct590
private def ct592 := fork ct123 (leaf 8)
private def ct593 := fork (leaf 8) ct592
private def ct594 := fork ct123 ct593
private def ct595 := fork (leaf 6) ct594
private def ct596 := fork (leaf 6) ct595
private def ct597 := fork ct591 ct596
private def ct598 := fork ct597 (leaf 0)
private def ct599 := fork ct584 ct598
private def row20 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct599 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct601 := fork (leaf 0) (leaf 18)
private def ct602 := fork (leaf 0) ct601
private def ct603 := fork (leaf 0) ct602
private def ct604 := fork (leaf 0) ct603
private def ct605 := fork (leaf 0) ct604
private def ct606 := fork ct484 (leaf 36)
private def ct607 := fork (leaf 18) (leaf 36)
private def ct608 := fork ct607 ct602
private def ct609 := fork ct606 ct608
private def ct610 := fork ct603 ct609
private def ct611 := fork ct605 ct610
private def ct612 := fork (leaf 0) ct611
private def ct613 := fork ct390 ct536
private def ct614 := fork ct612 ct613
private def ct615 := fork ct482 (leaf 6)
private def ct616 := fork ct615 (leaf 6)
private def ct617 := fork (leaf 6) (leaf 18)
private def ct618 := fork (leaf 6) ct617
private def ct619 := fork (leaf 6) ct618
private def ct620 := fork (leaf 6) ct619
private def ct621 := fork (leaf 6) ct620
private def ct622 := fork (leaf 6) ct621
private def ct623 := fork ct616 ct622
private def ct624 := fork (leaf 6) ct622
private def ct625 := fork (leaf 6) ct624
private def ct626 := fork ct623 ct625
private def ct627 := fork ct626 (leaf 0)
private def ct628 := fork ct614 ct627
private def row21 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct628 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct630 := fork (leaf 0) (leaf 12)
private def ct631 := fork (leaf 0) ct630
private def ct632 := fork (leaf 12) ct631
private def ct633 := fork ct498 ct632
private def ct634 := fork ct498 ct633
private def ct635 := fork (leaf 0) ct560
private def ct636 := fork (leaf 0) ct635
private def ct637 := fork ct634 ct636
private def ct638 := fork (leaf 0) ct553
private def ct639 := fork (leaf 0) ct638
private def ct640 := fork (leaf 0) ct639
private def ct641 := fork (leaf 0) ct640
private def ct642 := fork (leaf 0) ct641
private def ct643 := fork (leaf 0) ct642
private def ct644 := fork ct637 ct643
private def ct645 := fork (leaf 30) (leaf 6)
private def ct646 := fork ct645 (leaf 30)
private def ct647 := fork (leaf 30) ct646
private def ct648 := fork ct645 ct646
private def ct649 := fork ct648 (leaf 30)
private def ct650 := fork ct647 ct649
private def ct651 := fork ct486 (leaf 6)
private def ct652 := fork ct651 (leaf 6)
private def ct653 := fork ct645 ct647
private def ct654 := fork ct652 ct653
private def ct655 := fork ct652 ct654
private def ct656 := fork ct650 ct655
private def ct657 := fork ct656 (leaf 0)
private def ct658 := fork ct644 ct657
private def ct659 := fork ct498 (leaf 0)
private def ct660 := fork ct659 (leaf 0)
private def ct661 := fork ct660 (leaf 0)
private def ct662 := fork ct661 (leaf 0)
private def ct663 := fork ct662 (leaf 0)
private def row22 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct658 else (if k < 2 then
    ct663 else ct662)) else (if k < 4 then ct662 else (if k < 5 then ct661 else ct661))) else (if
    k < 9 then (if k < 7 then ct660 else (if k < 8 then ct660 else ct659)) else (if k < 11 then (if
    k < 10 then ct659 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct665 := fork (leaf 24) (leaf 0)
private def ct666 := fork ct665 (leaf 24)
private def ct667 := fork (leaf 24) ct666
private def ct668 := fork ct665 ct667
private def ct669 := fork (leaf 24) ct668
private def ct670 := fork ct665 ct666
private def ct671 := fork ct666 (leaf 24)
private def ct672 := fork ct667 ct671
private def ct673 := fork ct670 ct672
private def ct674 := fork ct669 ct673
private def ct675 := fork ct667 (leaf 0)
private def ct676 := fork ct667 (leaf 24)
private def ct677 := fork ct666 (leaf 0)
private def ct678 := fork ct677 ct669
private def ct679 := fork ct676 ct678
private def ct680 := fork ct675 ct679
private def ct681 := fork ct674 ct680
private def ct682 := fork (leaf 24) ct522
private def ct683 := fork ct521 ct522
private def ct684 := fork ct683 (leaf 24)
private def ct685 := fork ct682 ct684
private def ct686 := fork ct521 ct682
private def ct687 := fork (leaf 6) ct686
private def ct688 := fork (leaf 6) ct687
private def ct689 := fork ct685 ct688
private def ct690 := fork ct689 (leaf 0)
private def ct691 := fork ct681 ct690
private def ct692 := fork (leaf 24) ct586
private def ct693 := fork ct692 (leaf 0)
private def ct694 := fork ct35 (leaf 24)
private def ct695 := fork ct35 ct694
private def ct696 := fork (leaf 24) ct695
private def ct697 := fork ct665 ct696
private def ct698 := fork ct693 ct697
private def ct699 := fork ct698 (leaf 0)
private def ct700 := fork ct699 (leaf 0)
private def ct701 := fork ct665 (leaf 0)
private def ct702 := fork ct701 (leaf 0)
private def ct703 := fork ct702 (leaf 0)
private def ct704 := fork ct703 (leaf 0)
private def row23 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct691 else (if k < 2 then
    ct700 else ct704)) else (if k < 4 then ct704 else (if k < 5 then ct703 else ct703))) else (if
    k < 9 then (if k < 7 then ct702 else (if k < 8 then ct702 else ct701)) else (if k < 11 then (if
    k < 10 then ct701 else ct665) else (if k < 12 then ct665 else (leaf 24)))))
private def ct706 := fork ct484 (leaf 18)
private def ct707 := fork (leaf 18) ct706
private def ct708 := fork ct484 ct707
private def ct709 := fork (leaf 18) ct708
private def ct710 := fork ct484 ct706
private def ct711 := fork ct706 (leaf 18)
private def ct712 := fork ct707 ct711
private def ct713 := fork ct710 ct712
private def ct714 := fork ct709 ct713
private def ct715 := fork ct707 (leaf 0)
private def ct716 := fork ct707 (leaf 18)
private def ct717 := fork ct706 (leaf 0)
private def ct718 := fork ct717 ct709
private def ct719 := fork ct716 ct718
private def ct720 := fork ct715 ct719
private def ct721 := fork ct714 ct720
private def ct722 := fork (leaf 36) (leaf 18)
private def ct723 := fork (leaf 36) ct722
private def ct724 := fork (leaf 18) ct723
private def ct725 := fork ct479 ct724
private def ct726 := fork (leaf 18) ct725
private def ct727 := fork ct479 (leaf 18)
private def ct728 := fork ct479 ct727
private def ct729 := fork ct728 (leaf 18)
private def ct730 := fork ct726 ct729
private def ct731 := fork (leaf 36) (leaf 52)
private def ct732 := fork (leaf 36) ct731
private def ct733 := fork (leaf 20) ct732
private def ct734 := fork (leaf 36) (leaf 6)
private def ct735 := fork ct734 (leaf 36)
private def ct736 := fork ct733 ct735
private def ct737 := fork ct72 ct736
private def ct738 := fork (leaf 10) ct737
private def ct739 := fork ct117 ct738
private def ct740 := fork ct730 ct739
private def ct741 := fork ct740 (leaf 0)
private def ct742 := fork ct721 ct741
private def ct743 := fork (leaf 18) ct602
private def ct744 := fork ct743 (leaf 0)
private def ct745 := fork ct484 ct743
private def ct746 := fork ct744 ct745
private def ct747 := fork ct746 (leaf 0)
private def ct748 := fork ct747 (leaf 0)
private def ct749 := fork ct484 (leaf 0)
private def ct750 := fork ct749 (leaf 0)
private def ct751 := fork ct750 (leaf 0)
private def ct752 := fork ct751 (leaf 0)
private def row24 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct742 else (if k < 2 then
    ct748 else ct752)) else (if k < 4 then ct752 else (if k < 5 then ct751 else ct751))) else (if
    k < 9 then (if k < 7 then ct750 else (if k < 8 then ct750 else ct749)) else (if k < 11 then (if
    k < 10 then ct749 else ct484) else (if k < 12 then ct484 else (leaf 18)))))
private def ct754 := fork ct559 (leaf 12)
private def ct755 := fork ct554 ct754
private def ct756 := fork (leaf 0) ct555
private def ct757 := fork (leaf 0) ct756
private def ct758 := fork ct755 ct757
private def ct759 := fork ct498 ct558
private def ct760 := fork ct561 ct759
private def ct761 := fork (leaf 12) ct639
private def ct762 := fork ct632 (leaf 12)
private def ct763 := fork ct554 ct762
private def ct764 := fork ct632 ct763
private def ct765 := fork ct558 ct764
private def ct766 := fork ct761 ct765
private def ct767 := fork ct760 ct766
private def ct768 := fork ct758 ct767
private def ct769 := fork (leaf 0) ct768
private def ct770 := fork (leaf 12) ct568
private def ct771 := fork ct770 (leaf 6)
private def ct772 := fork ct486 ct770
private def ct773 := fork ct771 ct772
private def ct774 := fork ct773 (leaf 6)
private def ct775 := fork ct774 (leaf 0)
private def ct776 := fork ct652 (leaf 6)
private def ct777 := fork ct776 (leaf 0)
private def ct778 := fork ct652 (leaf 0)
private def ct779 := fork ct651 (leaf 0)
private def row25 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct769 else (if k < 2 then
    ct775 else ct777)) else (if k < 4 then ct777 else (if k < 5 then ct778 else ct778))) else (if
    k < 9 then (if k < 7 then ct779 else (if k < 8 then ct779 else ct487)) else (if k < 11 then (if
    k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct781 := fork ct35 (leaf 6)
private def ct782 := fork (leaf 6) ct781
private def ct783 := fork (leaf 6) ct578
private def ct784 := fork ct783 (leaf 6)
private def ct785 := fork ct782 ct784
private def ct786 := fork ct781 (leaf 0)
private def ct787 := fork ct521 ct781
private def ct788 := fork ct665 ct787
private def ct789 := fork (leaf 6) ct788
private def ct790 := fork ct786 ct789
private def ct791 := fork ct785 ct790
private def ct792 := fork ct35 ct782
private def ct793 := fork ct35 ct792
private def ct794 := fork (leaf 6) ct792
private def ct795 := fork ct35 ct783
private def ct796 := fork ct35 ct795
private def ct797 := fork ct781 (leaf 6)
private def ct798 := fork ct782 ct797
private def ct799 := fork ct796 ct798
private def ct800 := fork ct794 ct799
private def ct801 := fork ct793 ct800
private def ct802 := fork ct791 ct801
private def ct803 := fork ct802 ct35
private def ct804 := fork ct783 (leaf 0)
private def ct805 := fork ct35 ct781
private def ct806 := fork ct805 (leaf 0)
private def ct807 := fork (leaf 0) ct781
private def ct808 := fork (leaf 0) ct807
private def ct809 := fork (leaf 6) ct808
private def ct810 := fork ct806 ct809
private def ct811 := fork ct804 ct810
private def ct812 := fork ct811 (leaf 0)
private def ct813 := fork ct35 (leaf 0)
private def ct814 := fork ct813 (leaf 0)
private def ct815 := fork ct814 (leaf 0)
private def ct816 := fork ct815 (leaf 0)
private def row26 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct803 else (if k < 2 then
    ct812 else ct815)) else (if k < 4 then ct816 else (if k < 5 then ct815 else ct815))) else (if
    k < 9 then (if k < 7 then ct814 else (if k < 8 then ct814 else ct813)) else (if k < 11 then (if
    k < 10 then ct813 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct818 := fork (leaf 0) ct481
private def row27 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct818 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct820 := fork (leaf 12) ct559
private def ct821 := fork ct820 ct639
private def ct822 := fork ct821 (leaf 0)
private def ct823 := fork ct632 ct631
private def ct824 := fork ct823 ct763
private def ct825 := fork ct558 ct824
private def ct826 := fork ct634 (leaf 0)
private def ct827 := fork ct826 ct760
private def ct828 := fork ct825 ct827
private def ct829 := fork ct822 ct828
private def ct830 := fork (leaf 0) ct829
private def row28 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct830 else (if k < 2 then
    ct487 else ct487)) else (if k < 4 then ct487 else (if k < 5 then ct487 else ct487))) else (if
    k < 9 then (if k < 7 then ct487 else (if k < 8 then ct487 else ct487)) else (if k < 11 then (if
    k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct832 := fork ct783 ct578
private def ct833 := fork ct832 (leaf 0)
private def ct834 := fork ct35 ct805
private def ct835 := fork ct834 ct808
private def ct836 := fork ct814 ct835
private def ct837 := fork ct833 ct836
private def ct838 := fork ct786 ct794
private def ct839 := fork ct785 ct838
private def ct840 := fork ct577 (leaf 6)
private def ct841 := fork (leaf 0) ct840
private def ct842 := fork ct577 ct841
private def ct843 := fork (leaf 0) ct842
private def ct844 := fork ct35 ct843
private def ct845 := fork (leaf 6) ct29
private def ct846 := fork (leaf 6) ct845
private def ct847 := fork ct846 ct792
private def ct848 := fork ct847 ct799
private def ct849 := fork ct844 ct848
private def ct850 := fork ct839 ct849
private def ct851 := fork ct837 ct850
private def ct852 := fork ct35 ct851
private def row29 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct852 else (if k < 2 then
    ct35 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if k < 9
    then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k < 10
    then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct854 := fork (leaf 16) (leaf 6)
private def ct855 := fork ct854 (leaf 6)
private def ct856 := fork ct855 (leaf 6)
private def ct857 := fork ct856 (leaf 6)
private def ct858 := fork ct857 (leaf 6)
private def ct859 := fork ct858 (leaf 0)
private def ct860 := fork (leaf 0) ct859
private def row30 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct860 else (if k < 2 then
    (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct862 := fork (leaf 10) (leaf 0)
private def ct863 := fork (leaf 0) (leaf 10)
private def ct864 := fork (leaf 10) ct863
private def ct865 := fork ct862 ct864
private def ct866 := fork ct862 ct865
private def ct867 := fork (leaf 12) (leaf 10)
private def ct868 := fork (leaf 28) (leaf 46)
private def ct869 := fork (leaf 28) ct868
private def ct870 := fork ct867 ct869
private def ct871 := fork ct867 ct870
private def ct872 := fork ct866 ct871
private def ct873 := fork ct872 (leaf 0)
private def ct874 := fork (leaf 0) ct631
private def ct875 := fork (leaf 0) ct874
private def ct876 := fork (leaf 0) ct875
private def ct877 := fork ct640 (leaf 0)
private def ct878 := fork ct876 ct877
private def ct879 := fork ct873 ct878
private def ct880 := fork (leaf 28) (leaf 18)
private def ct881 := fork (leaf 22) (leaf 12)
private def ct882 := fork (leaf 28) (leaf 22)
private def ct883 := fork (leaf 22) ct882
private def ct884 := fork (leaf 22) ct883
private def ct885 := fork ct881 ct884
private def ct886 := fork (leaf 16) ct885
private def ct887 := fork ct302 ct886
private def ct888 := fork ct880 ct887
private def ct889 := fork ct888 (leaf 6)
private def ct890 := fork ct889 (leaf 0)
private def ct891 := fork ct879 ct890
private def ct892 := fork ct862 (leaf 0)
private def ct893 := fork ct892 (leaf 0)
private def ct894 := fork ct893 (leaf 0)
private def ct895 := fork ct894 (leaf 0)
private def ct896 := fork ct895 (leaf 0)
private def row31 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct891 else (if k < 2 then
    ct896 else ct895)) else (if k < 4 then ct895 else (if k < 5 then ct894 else ct894))) else (if
    k < 9 then (if k < 7 then ct893 else (if k < 8 then ct893 else ct892)) else (if k < 11 then (if
    k < 10 then ct892 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
private def ct898 := fork ct881 (leaf 22)
private def ct899 := fork (leaf 22) ct898
private def ct900 := fork ct899 (leaf 12)
private def ct901 := fork (leaf 16) (leaf 22)
private def ct902 := fork ct901 (leaf 16)
private def ct903 := fork ct854 ct902
private def ct904 := fork (leaf 16) ct903
private def ct905 := fork ct854 ct904
private def ct906 := fork (leaf 10) ct905
private def ct907 := fork ct117 ct906
private def ct908 := fork ct900 ct907
private def ct909 := fork ct908 (leaf 0)
private def ct910 := fork (leaf 12) (leaf 22)
private def ct911 := fork (leaf 12) ct910
private def ct912 := fork (leaf 22) ct911
private def ct913 := fork ct881 ct912
private def ct914 := fork ct881 ct913
private def ct915 := fork ct914 (leaf 6)
private def ct916 := fork ct915 (leaf 0)
private def ct917 := fork ct881 (leaf 12)
private def ct918 := fork ct917 (leaf 12)
private def ct919 := fork ct918 (leaf 6)
private def ct920 := fork ct919 (leaf 0)
private def ct921 := fork ct917 (leaf 6)
private def ct922 := fork ct921 (leaf 0)
private def ct923 := fork ct881 (leaf 6)
private def ct924 := fork ct923 (leaf 0)
private def ct925 := fork (leaf 22) (leaf 6)
private def ct926 := fork ct925 (leaf 0)
private def ct927 := fork (leaf 22) (leaf 0)
private def row32 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 0) else (if k < 2
    then ct909 else ct916)) else (if k < 4 then ct920 else (if k < 5 then ct922 else ct922))) else
    (if k < 9 then (if k < 7 then ct924 else (if k < 8 then ct924 else ct926)) else (if k < 11 then
    (if k < 10 then ct926 else ct927) else (if k < 12 then ct927 else (leaf 22)))))
private def ct929 := fork (leaf 6) (leaf 16)
private def ct930 := fork (leaf 6) ct929
private def ct931 := fork (leaf 16) ct930
private def ct932 := fork ct931 (leaf 6)
private def ct933 := fork ct854 ct931
private def ct934 := fork ct932 ct933
private def ct935 := fork ct934 (leaf 6)
private def ct936 := fork ct935 (leaf 0)
private def ct937 := fork ct857 (leaf 0)
private def ct938 := fork ct856 (leaf 0)
private def ct939 := fork ct855 (leaf 0)
private def ct940 := fork ct854 (leaf 0)
private def ct941 := fork (leaf 16) (leaf 0)
private def row33 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 0) else (if k < 2
    then ct936 else ct937)) else (if k < 4 then ct937 else (if k < 5 then ct938 else ct938))) else
    (if k < 9 then (if k < 7 then ct939 else (if k < 8 then ct939 else ct940)) else (if k < 11 then
    (if k < 10 then ct940 else ct941) else (if k < 12 then ct941 else (leaf 16)))))
private def ct943 := fork ct862 (leaf 10)
private def ct944 := fork (leaf 10) ct943
private def ct945 := fork (leaf 0) ct863
private def ct946 := fork (leaf 10) ct945
private def ct947 := fork ct946 (leaf 10)
private def ct948 := fork ct944 ct947
private def ct949 := fork ct943 (leaf 0)
private def ct950 := fork ct862 ct944
private def ct951 := fork (leaf 10) ct950
private def ct952 := fork ct949 ct951
private def ct953 := fork ct948 ct952
private def ct954 := fork ct953 (leaf 0)
private def ct955 := fork (leaf 12) (leaf 28)
private def ct956 := fork ct955 (leaf 12)
private def ct957 := fork (leaf 12) ct956
private def ct958 := fork (leaf 12) ct957
private def ct959 := fork ct958 (leaf 6)
private def ct960 := fork ct959 (leaf 0)
private def ct961 := fork ct954 ct960
private def ct962 := fork ct946 (leaf 0)
private def ct963 := fork ct862 ct943
private def ct964 := fork ct963 (leaf 0)
private def ct965 := fork (leaf 0) ct943
private def ct966 := fork (leaf 0) ct965
private def ct967 := fork (leaf 10) ct966
private def ct968 := fork ct964 ct967
private def ct969 := fork ct962 ct968
private def ct970 := fork ct969 (leaf 0)
private def row34 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct961 else (if k < 2 then
    ct970 else ct894)) else (if k < 4 then ct895 else (if k < 5 then ct894 else ct894))) else (if
    k < 9 then (if k < 7 then ct893 else (if k < 8 then ct893 else ct892)) else (if k < 11 then (if
    k < 10 then ct892 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
private def ct972 := fork (leaf 0) ct7
private def ct973 := fork (leaf 0) ct972
private def ct974 := fork (leaf 0) ct973
private def ct975 := fork ct974 (leaf 0)
private def ct976 := fork (leaf 0) ct975
private def ct977 := fork (leaf 0) ct976
private def ct978 := fork (leaf 0) ct977
private def ct979 := fork (leaf 0) ct978
private def ct980 := fork ct29 ct845
private def ct981 := fork ct29 ct980
private def ct982 := fork (leaf 6) ct981
private def ct983 := fork ct982 (leaf 6)
private def ct984 := fork (leaf 6) ct983
private def ct985 := fork (leaf 6) ct984
private def ct986 := fork ct985 (leaf 0)
private def row35 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct979 else (if k < 2 then
    ct986 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if k < 9
    then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k < 10
    then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct988 := fork (leaf 0) ct37
private def ct989 := fork ct941 ct988
private def ct990 := fork ct989 (leaf 0)
private def ct991 := fork ct990 (leaf 0)
private def ct992 := fork (leaf 34) ct988
private def ct993 := fork (leaf 34) (leaf 16)
private def ct994 := fork ct993 ct988
private def ct995 := fork ct992 ct994
private def ct996 := fork ct941 ct995
private def ct997 := fork ct996 (leaf 0)
private def ct998 := fork ct991 ct997
private def ct999 := fork (leaf 0) ct998
private def ct1000 := fork (leaf 6) ct930
private def ct1001 := fork (leaf 6) ct1000
private def ct1002 := fork (leaf 6) ct1001
private def ct1003 := fork (leaf 6) ct1002
private def ct1004 := fork ct856 ct1003
private def ct1005 := fork ct1002 ct1003
private def ct1006 := fork (leaf 6) ct1005
private def ct1007 := fork ct1004 ct1006
private def ct1008 := fork ct1007 (leaf 0)
private def ct1009 := fork ct999 ct1008
private def row36 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1009 else (if k < 2
    then (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else
    (leaf 0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf
    0))) else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0)
    else (leaf 0)))))
private def ct1011 := fork (leaf 0) ct945
private def ct1012 := fork (leaf 0) ct1011
private def ct1013 := fork ct893 ct1012
private def ct1014 := fork (leaf 0) ct947
private def ct1015 := fork ct946 ct966
private def ct1016 := fork ct949 ct1015
private def ct1017 := fork ct1014 ct1016
private def ct1018 := fork (leaf 0) ct1017
private def ct1019 := fork ct1013 ct1018
private def ct1020 := fork (leaf 28) (leaf 6)
private def ct1021 := fork ct1020 (leaf 28)
private def ct1022 := fork ct1020 ct1021
private def ct1023 := fork ct1022 (leaf 28)
private def ct1024 := fork ct1022 ct1023
private def ct1025 := fork (leaf 10) (leaf 28)
private def ct1026 := fork ct114 ct1025
private def ct1027 := fork (leaf 28) ct1026
private def ct1028 := fork ct1027 (leaf 6)
private def ct1029 := fork (leaf 28) ct1021
private def ct1030 := fork ct1020 ct1029
private def ct1031 := fork (leaf 28) ct1030
private def ct1032 := fork ct1028 ct1031
private def ct1033 := fork ct1024 ct1032
private def ct1034 := fork ct1033 (leaf 0)
private def ct1035 := fork ct1019 ct1034
private def row37 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1035 else (if k < 2
    then ct896 else ct895)) else (if k < 4 then ct895 else (if k < 5 then ct894 else ct894))) else
    (if k < 9 then (if k < 7 then ct893 else (if k < 8 then ct893 else ct892)) else (if k < 11 then
    (if k < 10 then ct892 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
private def ct1037 := fork ct927 (leaf 22)
private def ct1038 := fork (leaf 22) ct1037
private def ct1039 := fork ct927 ct1038
private def ct1040 := fork (leaf 22) ct1039
private def ct1041 := fork (leaf 4) (leaf 22)
private def ct1042 := fork (leaf 4) ct1041
private def ct1043 := fork (leaf 22) ct1042
private def ct1044 := fork ct927 ct1043
private def ct1045 := fork ct927 ct1044
private def ct1046 := fork ct1037 (leaf 22)
private def ct1047 := fork ct1038 ct1046
private def ct1048 := fork ct1045 ct1047
private def ct1049 := fork ct1040 ct1048
private def ct1050 := fork ct0 (leaf 22)
private def ct1051 := fork ct0 ct1050
private def ct1052 := fork (leaf 22) ct1051
private def ct1053 := fork ct1052 (leaf 0)
private def ct1054 := fork ct1043 (leaf 22)
private def ct1055 := fork ct1038 ct1054
private def ct1056 := fork ct1037 (leaf 0)
private def ct1057 := fork ct1056 ct1040
private def ct1058 := fork ct1055 ct1057
private def ct1059 := fork ct1053 ct1058
private def ct1060 := fork ct1049 ct1059
private def ct1061 := fork ct925 (leaf 22)
private def ct1062 := fork ct925 ct1061
private def ct1063 := fork ct1062 (leaf 22)
private def ct1064 := fork ct1062 ct1063
private def ct1065 := fork (leaf 22) ct845
private def ct1066 := fork ct1065 (leaf 6)
private def ct1067 := fork (leaf 22) ct1061
private def ct1068 := fork ct925 ct1067
private def ct1069 := fork (leaf 22) ct1068
private def ct1070 := fork ct1066 ct1069
private def ct1071 := fork ct1064 ct1070
private def ct1072 := fork ct1071 (leaf 0)
private def ct1073 := fork ct1060 ct1072
private def ct1074 := fork ct927 ct1039
private def ct1075 := fork ct1074 (leaf 0)
private def ct1076 := fork ct1075 (leaf 0)
private def ct1077 := fork ct927 (leaf 0)
private def ct1078 := fork ct1077 (leaf 0)
private def ct1079 := fork ct1078 (leaf 0)
private def ct1080 := fork ct1079 (leaf 0)
private def row38 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1073 else (if k < 2
    then ct1076 else ct1080)) else (if k < 4 then ct1080 else (if k < 5 then ct1079 else ct1079)))
    else (if k < 9 then (if k < 7 then ct1078 else (if k < 8 then ct1078 else ct1077)) else (if k <
    11 then (if k < 10 then ct1077 else ct927) else (if k < 12 then ct927 else (leaf 22)))))
private def ct1082 := fork ct941 (leaf 16)
private def ct1083 := fork (leaf 16) ct1082
private def ct1084 := fork ct941 ct1083
private def ct1085 := fork (leaf 16) ct1084
private def ct1086 := fork (leaf 16) ct988
private def ct1087 := fork ct941 ct1086
private def ct1088 := fork ct941 ct1087
private def ct1089 := fork ct1082 (leaf 16)
private def ct1090 := fork ct1083 ct1089
private def ct1091 := fork ct1088 ct1090
private def ct1092 := fork ct1085 ct1091
private def ct1093 := fork ct1086 (leaf 0)
private def ct1094 := fork ct1086 (leaf 16)
private def ct1095 := fork ct1083 ct1094
private def ct1096 := fork ct1082 (leaf 0)
private def ct1097 := fork ct1096 ct1085
private def ct1098 := fork ct1095 ct1097
private def ct1099 := fork ct1093 ct1098
private def ct1100 := fork ct1092 ct1099
private def ct1101 := fork (leaf 34) (leaf 12)
private def ct1102 := fork ct1101 ct727
private def ct1103 := fork (leaf 34) (leaf 50)
private def ct1104 := fork ct1103 (leaf 18)
private def ct1105 := fork ct1104 (leaf 34)
private def ct1106 := fork ct1102 ct1105
private def ct1107 := fork (leaf 18) ct1106
private def ct1108 := fork (leaf 10) (leaf 16)
private def ct1109 := fork ct114 ct1108
private def ct1110 := fork (leaf 16) ct1109
private def ct1111 := fork ct1110 (leaf 6)
private def ct1112 := fork (leaf 34) ct993
private def ct1113 := fork (leaf 16) ct1112
private def ct1114 := fork ct854 (leaf 16)
private def ct1115 := fork ct1113 ct1114
private def ct1116 := fork ct854 ct1115
private def ct1117 := fork (leaf 16) ct1116
private def ct1118 := fork ct1111 ct1117
private def ct1119 := fork ct1107 ct1118
private def ct1120 := fork ct1119 (leaf 0)
private def ct1121 := fork ct1100 ct1120
private def ct1122 := fork ct941 ct1084
private def ct1123 := fork ct1122 (leaf 0)
private def ct1124 := fork ct1123 (leaf 0)
private def ct1125 := fork ct941 (leaf 0)
private def ct1126 := fork ct1125 (leaf 0)
private def ct1127 := fork ct1126 (leaf 0)
private def ct1128 := fork ct1127 (leaf 0)
private def row39 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1121 else (if k < 2
    then ct1124 else ct1128)) else (if k < 4 then ct1128 else (if k < 5 then ct1127 else ct1127)))
    else (if k < 9 then (if k < 7 then ct1126 else (if k < 8 then ct1126 else ct1125)) else (if k <
    11 then (if k < 10 then ct1125 else ct941) else (if k < 12 then ct941 else (leaf 16)))))
private def ct1130 := fork ct963 (leaf 10)
private def ct1131 := fork ct963 ct1130
private def ct1132 := fork ct962 ct951
private def ct1133 := fork ct1131 ct1132
private def ct1134 := fork ct943 (leaf 10)
private def ct1135 := fork ct944 ct1134
private def ct1136 := fork ct1135 ct1132
private def ct1137 := fork ct1134 ct950
private def ct1138 := fork ct944 (leaf 10)
private def ct1139 := fork ct944 ct1138
private def ct1140 := fork ct951 ct1139
private def ct1141 := fork ct1137 ct1140
private def ct1142 := fork ct1136 ct1141
private def ct1143 := fork ct1133 ct1142
private def ct1144 := fork (leaf 0) ct1143
private def row40 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1144 else (if k < 2
    then ct487 else ct487)) else (if k < 4 then ct487 else (if k < 5 then ct487 else ct487))) else
    (if k < 9 then (if k < 7 then ct487 else (if k < 8 then ct487 else ct487)) else (if k < 11 then
    (if k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct1146 := fork (leaf 0) ct1
private def ct1147 := fork (leaf 0) ct1146
private def ct1148 := fork (leaf 4) ct1147
private def ct1149 := fork ct1148 (leaf 0)
private def ct1150 := fork ct8 ct7
private def ct1151 := fork ct8 (leaf 4)
private def ct1152 := fork ct2 ct1151
private def ct1153 := fork ct1150 ct1152
private def ct1154 := fork ct16 ct1153
private def ct1155 := fork ct0 ct8
private def ct1156 := fork ct0 ct1155
private def ct1157 := fork ct1156 (leaf 0)
private def ct1158 := fork ct1041 (leaf 4)
private def ct1159 := fork ct1050 ct1158
private def ct1160 := fork ct2 ct1159
private def ct1161 := fork ct1160 ct66
private def ct1162 := fork ct1157 ct1161
private def ct1163 := fork ct1154 ct1162
private def ct1164 := fork ct1149 ct1163
private def ct1165 := fork (leaf 0) ct1164
private def row41 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1165 else (if k < 2
    then ct35 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if
    k < 9 then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k <
    10 then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct1167 := fork (leaf 12) (leaf 16)
private def ct1168 := fork (leaf 12) ct1167
private def ct1169 := fork (leaf 16) ct1168
private def ct1170 := fork (leaf 12) ct1168
private def ct1171 := fork ct1169 ct1170
private def ct1172 := fork ct1171 (leaf 12)
private def ct1173 := fork ct1172 (leaf 6)
private def ct1174 := fork ct1173 (leaf 0)
private def ct1175 := fork (leaf 0) ct1174
private def row42 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1175 else (if k < 2
    then (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else
    (leaf 0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf
    0))) else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0)
    else (leaf 0)))))
private def ct1177 := fork ct863 (leaf 10)
private def ct1178 := fork (leaf 0) ct1177
private def ct1179 := fork (leaf 10) ct1178
private def ct1180 := fork ct1179 (leaf 0)
private def ct1181 := fork ct863 (leaf 0)
private def ct1182 := fork ct1177 ct943
private def ct1183 := fork ct1181 ct1182
private def ct1184 := fork ct863 ct1183
private def ct1185 := fork (leaf 0) ct1184
private def ct1186 := fork ct1180 ct1185
private def ct1187 := fork ct1138 ct952
private def ct1188 := fork ct946 ct945
private def ct1189 := fork ct862 ct1188
private def ct1190 := fork ct962 ct1189
private def ct1191 := fork ct963 ct1135
private def ct1192 := fork ct951 ct1191
private def ct1193 := fork ct1190 ct1192
private def ct1194 := fork ct1187 ct1193
private def ct1195 := fork ct1186 ct1194
private def ct1196 := fork (leaf 0) ct1195
private def ct1197 := fork (leaf 6) (leaf 10)
private def ct1198 := fork (leaf 6) ct1197
private def ct1199 := fork (leaf 10) ct1198
private def ct1200 := fork ct1197 ct1197
private def ct1201 := fork (leaf 6) ct1200
private def ct1202 := fork (leaf 6) ct1201
private def ct1203 := fork (leaf 6) ct1202
private def ct1204 := fork ct1199 ct1203
private def ct1205 := fork ct1204 (leaf 6)
private def ct1206 := fork ct1205 (leaf 0)
private def ct1207 := fork (leaf 6) ct1198
private def ct1208 := fork ct114 ct1207
private def ct1209 := fork ct1208 (leaf 6)
private def ct1210 := fork ct1209 (leaf 6)
private def ct1211 := fork ct1210 (leaf 0)
private def ct1212 := fork ct114 (leaf 6)
private def ct1213 := fork ct1212 (leaf 6)
private def ct1214 := fork ct1213 (leaf 6)
private def ct1215 := fork ct1214 (leaf 0)
private def ct1216 := fork ct1213 (leaf 0)
private def ct1217 := fork ct1212 (leaf 0)
private def ct1218 := fork ct114 (leaf 0)
private def row43 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1196 else (if k < 2
    then ct1206 else ct1211)) else (if k < 4 then ct1215 else (if k < 5 then ct1216 else ct1216)))
    else (if k < 9 then (if k < 7 then ct1217 else (if k < 8 then ct1217 else ct1218)) else (if k <
    11 then (if k < 10 then ct1218 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
private def ct1220 := fork (leaf 4) ct14
private def ct1221 := fork ct1220 ct10
private def ct1222 := fork (leaf 4) ct3
private def ct1223 := fork ct1222 ct1147
private def ct1224 := fork (leaf 4) (leaf 20)
private def ct1225 := fork ct1224 ct1
private def ct1226 := fork ct0 ct1225
private def ct1227 := fork (leaf 4) ct1226
private def ct1228 := fork ct1227 ct1153
private def ct1229 := fork ct1223 ct1228
private def ct1230 := fork ct1221 ct1229
private def ct1231 := fork (leaf 20) (leaf 22)
private def ct1232 := fork ct1231 (leaf 12)
private def ct1233 := fork ct1232 (leaf 12)
private def ct1234 := fork (leaf 12) (leaf 20)
private def ct1235 := fork (leaf 12) ct1234
private def ct1236 := fork (leaf 12) ct1235
private def ct1237 := fork (leaf 12) ct1236
private def ct1238 := fork (leaf 12) ct1237
private def ct1239 := fork (leaf 12) ct1238
private def ct1240 := fork ct1233 ct1239
private def ct1241 := fork ct1240 (leaf 6)
private def ct1242 := fork ct1241 (leaf 0)
private def ct1243 := fork ct1230 ct1242
private def ct1244 := fork ct2 ct7
private def ct1245 := fork ct6 (leaf 4)
private def ct1246 := fork (leaf 0) ct1245
private def ct1247 := fork ct6 ct1246
private def ct1248 := fork (leaf 0) ct1247
private def ct1249 := fork (leaf 0) ct1248
private def ct1250 := fork (leaf 0) ct1249
private def ct1251 := fork ct1244 ct1250
private def ct1252 := fork ct1251 (leaf 0)
private def ct1253 := fork ct0 ct973
private def ct1254 := fork ct1253 (leaf 0)
private def ct1255 := fork ct1254 (leaf 0)
private def row44 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1243 else (if k < 2
    then ct1252 else ct1255)) else (if k < 4 then ct178 else (if k < 5 then ct177 else ct177))) else
    (if k < 9 then (if k < 7 then ct176 else (if k < 8 then ct176 else ct175)) else (if k < 11 then
    (if k < 10 then ct175 else ct0) else (if k < 12 then ct0 else (leaf 4)))))
private def ct1257 := fork ct416 ct930
private def ct1258 := fork ct1257 (leaf 6)
private def ct1259 := fork ct1258 (leaf 6)
private def ct1260 := fork ct1259 ct100
private def ct1261 := fork ct1260 (leaf 0)
private def ct1262 := fork ct416 (leaf 6)
private def ct1263 := fork ct1262 (leaf 6)
private def ct1264 := fork ct1263 (leaf 6)
private def ct1265 := fork ct1264 (leaf 0)
private def ct1266 := fork ct1263 (leaf 0)
private def ct1267 := fork ct1262 (leaf 0)
private def row45 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 0) else (if k < 2
    then ct1261 else ct1265)) else (if k < 4 then ct1265 else (if k < 5 then ct1266 else ct1266)))
    else (if k < 9 then (if k < 7 then ct1267 else (if k < 8 then ct1267 else ct451)) else (if k <
    11 then (if k < 10 then ct451 else ct82) else (if k < 12 then ct82 else (leaf 14)))))
private def ct1269 := fork ct332 (leaf 10)
private def ct1270 := fork ct1269 (leaf 0)
private def ct1271 := fork ct1270 (leaf 0)
private def ct1272 := fork (leaf 8) (leaf 10)
private def ct1273 := fork ct1272 (leaf 0)
private def ct1274 := fork (leaf 26) (leaf 44)
private def ct1275 := fork (leaf 26) ct1274
private def ct1276 := fork ct1272 ct1275
private def ct1277 := fork ct1276 ct463
private def ct1278 := fork ct1273 ct1277
private def ct1279 := fork (leaf 0) ct1278
private def ct1280 := fork (leaf 0) ct1279
private def ct1281 := fork ct1271 ct1280
private def ct1282 := fork ct379 (leaf 12)
private def ct1283 := fork (leaf 14) (leaf 10)
private def ct1284 := fork ct1283 ct417
private def ct1285 := fork ct1284 (leaf 6)
private def ct1286 := fork (leaf 26) (leaf 20)
private def ct1287 := fork (leaf 26) ct1286
private def ct1288 := fork (leaf 20) ct1287
private def ct1289 := fork (leaf 20) ct1288
private def ct1290 := fork (leaf 14) ct1289
private def ct1291 := fork (leaf 16) ct220
private def ct1292 := fork ct854 ct1291
private def ct1293 := fork ct1290 ct1292
private def ct1294 := fork ct1285 ct1293
private def ct1295 := fork ct1282 ct1294
private def ct1296 := fork ct1295 (leaf 0)
private def ct1297 := fork ct1281 ct1296
private def ct1298 := fork ct332 (leaf 0)
private def ct1299 := fork ct1298 ct945
private def ct1300 := fork ct1299 (leaf 0)
private def ct1301 := fork ct1300 (leaf 0)
private def ct1302 := fork ct1301 (leaf 0)
private def ct1303 := fork ct1298 (leaf 0)
private def ct1304 := fork ct1303 (leaf 0)
private def ct1305 := fork ct1304 (leaf 0)
private def row46 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1297 else (if k < 2
    then ct1302 else ct1305)) else (if k < 4 then ct1305 else (if k < 5 then ct1304 else ct1304)))
    else (if k < 9 then (if k < 7 then ct1303 else (if k < 8 then ct1303 else ct1298)) else (if k <
    11 then (if k < 10 then ct1298 else ct332) else (if k < 12 then ct332 else (leaf 8)))))
private def ct1307 := fork ct159 (leaf 6)
private def ct1308 := fork ct1307 (leaf 0)
private def row47 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 0) else (if k < 2
    then ct1308 else ct411)) else (if k < 4 then ct411 else (if k < 5 then ct412 else ct412))) else
    (if k < 9 then (if k < 7 then ct413 else (if k < 8 then ct413 else ct414)) else (if k < 11 then
    (if k < 10 then ct414 else ct240) else (if k < 12 then ct240 else (leaf 20)))))
private def ct1310 := fork (leaf 24) (leaf 32)
private def ct1311 := fork (leaf 32) ct1310
private def ct1312 := fork ct1311 (leaf 18)
private def ct1313 := fork (leaf 32) (leaf 16)
private def ct1314 := fork ct1313 (leaf 12)
private def ct1315 := fork ct1313 (leaf 16)
private def ct1316 := fork ct302 (leaf 16)
private def ct1317 := fork ct1315 ct1316
private def ct1318 := fork ct1314 ct1317
private def ct1319 := fork ct1312 ct1318
private def ct1320 := fork ct1319 (leaf 6)
private def ct1321 := fork ct1320 (leaf 0)
private def ct1322 := fork ct454 ct1321
private def ct1323 := fork ct454 (leaf 0)
private def row48 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1322 else (if k < 2
    then ct1323 else ct200)) else (if k < 4 then ct200 else (if k < 5 then ct199 else ct199))) else
    (if k < 9 then (if k < 7 then ct181 else (if k < 8 then ct181 else ct180)) else (if k < 11 then
    (if k < 10 then ct180 else ct82) else (if k < 12 then ct82 else (leaf 14)))))
private def ct1325 := fork ct464 (leaf 0)
private def ct1326 := fork ct332 ct350
private def ct1327 := fork ct344 ct1326
private def ct1328 := fork ct1325 ct1327
private def ct1329 := fork (leaf 0) ct1328
private def ct1330 := fork (leaf 0) ct1329
private def ct1331 := fork (leaf 0) ct1330
private def ct1332 := fork (leaf 26) (leaf 18)
private def ct1333 := fork (leaf 18) (leaf 26)
private def ct1334 := fork (leaf 18) ct1333
private def ct1335 := fork ct1332 ct1334
private def ct1336 := fork ct1333 ct1334
private def ct1337 := fork (leaf 18) ct1336
private def ct1338 := fork ct1335 ct1337
private def ct1339 := fork ct1338 (leaf 12)
private def ct1340 := fork (leaf 26) (leaf 10)
private def ct1341 := fork ct1340 ct115
private def ct1342 := fork ct1341 (leaf 6)
private def ct1343 := fork ct1340 (leaf 10)
private def ct1344 := fork ct1343 ct525
private def ct1345 := fork ct1342 ct1344
private def ct1346 := fork ct1339 ct1345
private def ct1347 := fork ct1346 (leaf 0)
private def ct1348 := fork ct1332 (leaf 18)
private def ct1349 := fork ct1348 (leaf 12)
private def ct1350 := fork ct1349 (leaf 6)
private def ct1351 := fork ct1350 (leaf 0)
private def ct1352 := fork ct1332 (leaf 12)
private def ct1353 := fork ct1352 (leaf 6)
private def ct1354 := fork ct1353 (leaf 0)
private def row49 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1331 else (if k < 2
    then ct1347 else ct1351)) else (if k < 4 then ct1351 else (if k < 5 then ct1354 else ct1354)))
    else (if k < 9 then (if k < 7 then ct385 else (if k < 8 then ct385 else ct386)) else (if k < 11
    then (if k < 10 then ct386 else ct203) else (if k < 12 then ct203 else (leaf 26)))))
private def ct1356 := fork (leaf 0) ct489
private def ct1357 := fork ct1356 (leaf 0)
private def ct1358 := fork ct1357 (leaf 0)
private def ct1359 := fork (leaf 0) ct1358
private def ct1360 := fork (leaf 0) ct1359
private def ct1361 := fork (leaf 0) ct1360
private def ct1362 := fork (leaf 0) ct1361
private def ct1363 := fork (leaf 20) (leaf 12)
private def ct1364 := fork ct1363 ct1237
private def ct1365 := fork ct1236 ct1237
private def ct1366 := fork (leaf 12) ct1365
private def ct1367 := fork ct1364 ct1366
private def ct1368 := fork ct1367 (leaf 6)
private def ct1369 := fork ct1368 (leaf 0)
private def ct1370 := fork ct1363 (leaf 12)
private def ct1371 := fork ct1370 (leaf 12)
private def ct1372 := fork ct1371 (leaf 6)
private def ct1373 := fork ct1372 (leaf 0)
private def ct1374 := fork ct1370 (leaf 6)
private def ct1375 := fork ct1374 (leaf 0)
private def ct1376 := fork ct1363 (leaf 6)
private def ct1377 := fork ct1376 (leaf 0)
private def row50 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1362 else (if k < 2
    then ct1369 else ct1373)) else (if k < 4 then ct1373 else (if k < 5 then ct1375 else ct1375)))
    else (if k < 9 then (if k < 7 then ct1377 else (if k < 8 then ct1377 else ct414)) else (if k <
    11 then (if k < 10 then ct414 else ct240) else (if k < 12 then ct240 else (leaf 20)))))
private def ct1379 := fork (leaf 14) (leaf 32)
private def ct1380 := fork ct1379 (leaf 0)
private def ct1381 := fork ct419 ct420
private def ct1382 := fork (leaf 0) ct1381
private def ct1383 := fork (leaf 0) ct1382
private def ct1384 := fork (leaf 0) ct1383
private def ct1385 := fork ct1380 ct1384
private def ct1386 := fork ct1385 (leaf 0)
private def ct1387 := fork ct1379 ct420
private def ct1388 := fork ct1387 ct446
private def ct1389 := fork ct1388 (leaf 0)
private def ct1390 := fork ct1389 (leaf 0)
private def ct1391 := fork ct1386 ct1390
private def ct1392 := fork (leaf 0) ct1391
private def ct1393 := fork ct441 (leaf 6)
private def ct1394 := fork ct1393 ct98
private def ct1395 := fork ct97 ct98
private def ct1396 := fork (leaf 6) ct1395
private def ct1397 := fork ct1394 ct1396
private def ct1398 := fork ct1397 (leaf 0)
private def row51 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1392 else (if k < 2
    then ct1398 else ct1265)) else (if k < 4 then ct1265 else (if k < 5 then ct1266 else ct1266)))
    else (if k < 9 then (if k < 7 then ct1267 else (if k < 8 then ct1267 else ct451)) else (if k <
    11 then (if k < 10 then ct451 else ct82) else (if k < 12 then ct82 else (leaf 14)))))
private def ct1400 := fork ct105 ct333
private def ct1401 := fork (leaf 0) ct1400
private def ct1402 := fork (leaf 8) ct1401
private def ct1403 := fork (leaf 0) ct463
private def ct1404 := fork ct1400 ct106
private def ct1405 := fork ct1403 ct1404
private def ct1406 := fork ct1402 ct1405
private def ct1407 := fork ct107 ct110
private def ct1408 := fork (leaf 0) ct1407
private def ct1409 := fork ct1406 ct1408
private def ct1410 := fork ct223 (leaf 26)
private def ct1411 := fork ct221 ct1410
private def ct1412 := fork ct123 ct124
private def ct1413 := fork (leaf 26) ct1412
private def ct1414 := fork ct1413 (leaf 6)
private def ct1415 := fork ct123 (leaf 26)
private def ct1416 := fork ct123 ct1415
private def ct1417 := fork (leaf 26) ct1416
private def ct1418 := fork ct219 ct1417
private def ct1419 := fork (leaf 26) ct1418
private def ct1420 := fork ct1414 ct1419
private def ct1421 := fork ct1411 ct1420
private def ct1422 := fork ct1421 (leaf 0)
private def ct1423 := fork ct1409 ct1422
private def row52 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1423 else (if k < 2
    then ct1304 else ct1305)) else (if k < 4 then ct1305 else (if k < 5 then ct1304 else ct1304)))
    else (if k < 9 then (if k < 7 then ct1303 else (if k < 8 then ct1303 else ct1298)) else (if k <
    11 then (if k < 10 then ct1298 else ct332) else (if k < 12 then ct332 else (leaf 8)))))
private def ct1425 := fork (leaf 2) ct148
private def ct1426 := fork (leaf 20) ct1425
private def ct1427 := fork ct240 ct1426
private def ct1428 := fork ct240 ct1427
private def ct1429 := fork ct1428 ct251
private def ct1430 := fork ct244 ct1429
private def ct1431 := fork ct136 (leaf 20)
private def ct1432 := fork ct136 ct1431
private def ct1433 := fork ct1426 ct1432
private def ct1434 := fork ct1433 (leaf 0)
private def ct1435 := fork ct1426 (leaf 20)
private def ct1436 := fork ct242 ct1435
private def ct1437 := fork ct241 (leaf 0)
private def ct1438 := fork ct1437 ct244
private def ct1439 := fork ct1436 ct1438
private def ct1440 := fork ct1434 ct1439
private def ct1441 := fork ct1430 ct1440
private def ct1442 := fork (leaf 36) (leaf 20)
private def ct1443 := fork ct1442 (leaf 20)
private def ct1444 := fork ct1443 ct73
private def ct1445 := fork ct72 ct73
private def ct1446 := fork ct1445 (leaf 20)
private def ct1447 := fork ct1444 ct1446
private def ct1448 := fork ct72 ct404
private def ct1449 := fork (leaf 20) ct1448
private def ct1450 := fork ct405 ct1449
private def ct1451 := fork ct1447 ct1450
private def ct1452 := fork ct1451 (leaf 0)
private def ct1453 := fork ct1441 ct1452
private def ct1454 := fork ct148 ct241
private def ct1455 := fork ct136 ct1454
private def ct1456 := fork ct240 ct1455
private def ct1457 := fork ct1456 (leaf 0)
private def ct1458 := fork ct1457 (leaf 0)
private def row53 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1453 else (if k < 2
    then ct1458 else ct281)) else (if k < 4 then ct281 else (if k < 5 then ct280 else ct280))) else
    (if k < 9 then (if k < 7 then ct279 else (if k < 8 then ct279 else ct278)) else (if k < 11 then
    (if k < 10 then ct278 else ct240) else (if k < 12 then ct240 else (leaf 20)))))
private def ct1460 := fork (leaf 30) (leaf 14)
private def ct1461 := fork ct1460 (leaf 14)
private def ct1462 := fork ct1461 ct87
private def ct1463 := fork ct1462 ct432
private def ct1464 := fork ct421 ct420
private def ct1465 := fork ct1464 (leaf 0)
private def ct1466 := fork ct84 ct422
private def ct1467 := fork ct1466 ct288
private def ct1468 := fork ct1465 ct1467
private def ct1469 := fork ct1463 ct1468
private def ct1470 := fork (leaf 48) (leaf 14)
private def ct1471 := fork ct1470 (leaf 14)
private def ct1472 := fork (leaf 14) (leaf 12)
private def ct1473 := fork ct1472 (leaf 14)
private def ct1474 := fork ct1471 ct1473
private def ct1475 := fork ct303 ct1473
private def ct1476 := fork (leaf 32) (leaf 14)
private def ct1477 := fork ct1476 (leaf 14)
private def ct1478 := fork ct1477 (leaf 14)
private def ct1479 := fork ct1475 ct1478
private def ct1480 := fork ct1474 ct1479
private def ct1481 := fork (leaf 30) (leaf 16)
private def ct1482 := fork ct416 ct1379
private def ct1483 := fork ct1481 ct1482
private def ct1484 := fork ct1483 (leaf 6)
private def ct1485 := fork (leaf 48) ct304
private def ct1486 := fork ct1481 ct1485
private def ct1487 := fork ct1486 (leaf 32)
private def ct1488 := fork (leaf 16) ct1114
private def ct1489 := fork ct854 ct1488
private def ct1490 := fork ct1487 ct1489
private def ct1491 := fork ct1484 ct1490
private def ct1492 := fork ct1480 ct1491
private def ct1493 := fork ct1492 (leaf 0)
private def ct1494 := fork ct1469 ct1493
private def ct1495 := fork ct1461 (leaf 0)
private def ct1496 := fork ct419 ct83
private def ct1497 := fork (leaf 0) ct1496
private def ct1498 := fork ct1495 ct1497
private def ct1499 := fork ct1498 (leaf 0)
private def ct1500 := fork ct1499 (leaf 0)
private def ct1501 := fork (leaf 30) (leaf 0)
private def ct1502 := fork ct1501 (leaf 0)
private def ct1503 := fork ct1502 (leaf 0)
private def ct1504 := fork ct1503 (leaf 0)
private def ct1505 := fork ct1504 (leaf 0)
private def row54 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1494 else (if k < 2
    then ct1500 else ct1505)) else (if k < 4 then ct1505 else (if k < 5 then ct1504 else ct1504)))
    else (if k < 9 then (if k < 7 then ct1503 else (if k < 8 then ct1503 else ct1502)) else (if k <
    11 then (if k < 10 then ct1502 else ct1501) else (if k < 12 then ct1501 else (leaf 30)))))
private def ct1507 := fork ct342 (leaf 8)
private def ct1508 := fork ct334 ct1507
private def ct1509 := fork ct462 (leaf 0)
private def ct1510 := fork (leaf 8) ct463
private def ct1511 := fork ct1509 ct1510
private def ct1512 := fork ct1508 ct1511
private def ct1513 := fork ct1509 ct350
private def ct1514 := fork ct344 ct1513
private def ct1515 := fork ct332 ct1510
private def ct1516 := fork (leaf 8) ct1515
private def ct1517 := fork ct334 ct348
private def ct1518 := fork ct350 ct1517
private def ct1519 := fork ct1516 ct1518
private def ct1520 := fork ct1514 ct1519
private def ct1521 := fork ct1512 ct1520
private def ct1522 := fork (leaf 0) ct1521
private def ct1523 := fork (leaf 42) (leaf 12)
private def ct1524 := fork ct1523 ct118
private def ct1525 := fork ct1524 (leaf 6)
private def ct1526 := fork ct118 ct592
private def ct1527 := fork (leaf 6) ct1526
private def ct1528 := fork ct1525 ct1527
private def ct1529 := fork ct1528 (leaf 6)
private def ct1530 := fork ct1529 (leaf 0)
private def ct1531 := fork (leaf 42) (leaf 6)
private def ct1532 := fork ct1531 (leaf 6)
private def ct1533 := fork ct1532 (leaf 6)
private def ct1534 := fork ct1533 (leaf 6)
private def ct1535 := fork ct1534 (leaf 0)
private def ct1536 := fork ct1533 (leaf 0)
private def ct1537 := fork ct1532 (leaf 0)
private def ct1538 := fork ct1531 (leaf 0)
private def ct1539 := fork (leaf 42) (leaf 0)
private def row55 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1522 else (if k < 2
    then ct1530 else ct1535)) else (if k < 4 then ct1535 else (if k < 5 then ct1536 else ct1536)))
    else (if k < 9 then (if k < 7 then ct1537 else (if k < 8 then ct1537 else ct1538)) else (if k <
    11 then (if k < 10 then ct1538 else ct1539) else (if k < 12 then ct1539 else (leaf 42)))))
private def ct1541 := fork (leaf 54) (leaf 12)
private def ct1542 := fork (leaf 10) (leaf 20)
private def ct1543 := fork (leaf 18) ct1542
private def ct1544 := fork ct114 ct1543
private def ct1545 := fork ct1541 ct1544
private def ct1546 := fork ct1545 (leaf 2)
private def ct1547 := fork ct1546 ct535
private def ct1548 := fork (leaf 20) ct489
private def ct1549 := fork ct1548 (leaf 0)
private def ct1550 := fork ct490 ct489
private def ct1551 := fork ct136 ct1550
private def ct1552 := fork ct1549 ct1551
private def ct1553 := fork ct144 ct391
private def ct1554 := fork ct1553 ct538
private def ct1555 := fork ct1552 ct1554
private def ct1556 := fork ct1547 ct1555
private def ct1557 := fork (leaf 72) (leaf 30)
private def ct1558 := fork (leaf 36) (leaf 38)
private def ct1559 := fork (leaf 28) ct1558
private def ct1560 := fork ct1557 ct1559
private def ct1561 := fork ct1560 (leaf 18)
private def ct1562 := fork ct1561 (leaf 12)
private def ct1563 := fork ct1562 (leaf 6)
private def ct1564 := fork ct1563 (leaf 0)
private def ct1565 := fork ct1556 ct1564
private def ct1566 := fork (leaf 36) (leaf 12)
private def ct1567 := fork ct1566 (leaf 6)
private def ct1568 := fork ct488 (leaf 2)
private def ct1569 := fork (leaf 0) ct1568
private def ct1570 := fork ct1567 ct1569
private def ct1571 := fork ct1570 (leaf 0)
private def ct1572 := fork ct488 ct391
private def ct1573 := fork (leaf 0) ct1572
private def ct1574 := fork ct1571 ct1573
private def ct1575 := fork ct1574 (leaf 0)
private def ct1576 := fork ct734 (leaf 0)
private def ct1577 := fork ct1576 (leaf 0)
private def ct1578 := fork ct1577 (leaf 0)
private def ct1579 := fork ct1578 (leaf 0)
private def ct1580 := fork (leaf 36) (leaf 0)
private def ct1581 := fork ct1580 (leaf 0)
private def ct1582 := fork ct1581 (leaf 0)
private def ct1583 := fork ct1582 (leaf 0)
private def row56 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1565 else (if k < 2
    then ct1575 else ct1579)) else (if k < 4 then ct1579 else (if k < 5 then ct1583 else ct1583)))
    else (if k < 9 then (if k < 7 then ct1582 else (if k < 8 then ct1582 else ct1581)) else (if k <
    11 then (if k < 10 then ct1581 else ct1580) else (if k < 12 then ct1580 else (leaf 36)))))
private def ct1585 := fork (leaf 66) (leaf 48)
private def ct1586 := fork ct1585 (leaf 24)
private def ct1587 := fork (leaf 22) (leaf 30)
private def ct1588 := fork (leaf 22) (leaf 32)
private def ct1589 := fork (leaf 22) ct1588
private def ct1590 := fork ct1587 ct1589
private def ct1591 := fork ct256 ct1590
private def ct1592 := fork ct1586 ct1591
private def ct1593 := fork ct1592 (leaf 12)
private def ct1594 := fork ct1593 (leaf 6)
private def ct1595 := fork ct1594 (leaf 0)
private def ct1596 := fork (leaf 48) (leaf 24)
private def ct1597 := fork ct1596 (leaf 18)
private def ct1598 := fork ct1597 (leaf 12)
private def ct1599 := fork ct1598 (leaf 6)
private def ct1600 := fork ct1599 (leaf 0)
private def ct1601 := fork (leaf 48) (leaf 18)
private def ct1602 := fork ct1601 (leaf 12)
private def ct1603 := fork ct1602 (leaf 6)
private def ct1604 := fork ct1603 (leaf 0)
private def ct1605 := fork (leaf 48) (leaf 12)
private def ct1606 := fork ct1605 (leaf 6)
private def ct1607 := fork ct1606 (leaf 0)
private def ct1608 := fork (leaf 48) (leaf 6)
private def ct1609 := fork ct1608 (leaf 0)
private def ct1610 := fork (leaf 48) (leaf 0)
private def row57 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 0) else (if k < 2
    then ct1595 else ct1600)) else (if k < 4 then ct1600 else (if k < 5 then ct1604 else ct1604)))
    else (if k < 9 then (if k < 7 then ct1607 else (if k < 8 then ct1607 else ct1609)) else (if k <
    11 then (if k < 10 then ct1609 else ct1610) else (if k < 12 then ct1610 else (leaf 48)))))
private def ct1612 := fork (leaf 60) (leaf 18)
private def ct1613 := fork (leaf 24) (leaf 26)
private def ct1614 := fork (leaf 16) ct1613
private def ct1615 := fork ct1612 ct1614
private def ct1616 := fork ct1615 (leaf 6)
private def ct1617 := fork ct1616 (leaf 0)
private def ct1618 := fork ct332 ct332
private def ct1619 := fork ct332 ct1618
private def ct1620 := fork (leaf 8) ct332
private def ct1621 := fork (leaf 8) ct1620
private def ct1622 := fork ct1621 (leaf 8)
private def ct1623 := fork ct1619 ct1622
private def ct1624 := fork ct1510 ct1623
private def ct1625 := fork ct333 ct333
private def ct1626 := fork ct1298 ct1625
private def ct1627 := fork (leaf 0) ct1626
private def ct1628 := fork (leaf 0) ct1627
private def ct1629 := fork ct1624 ct1628
private def ct1630 := fork (leaf 0) ct457
private def ct1631 := fork (leaf 0) ct1630
private def ct1632 := fork ct462 ct1631
private def ct1633 := fork ct462 (leaf 8)
private def ct1634 := fork ct334 ct1633
private def ct1635 := fork ct462 ct1634
private def ct1636 := fork ct350 ct1635
private def ct1637 := fork ct1632 ct1636
private def ct1638 := fork ct1327 ct1637
private def ct1639 := fork ct1629 ct1638
private def ct1640 := fork ct1617 ct1639
private def ct1641 := fork (leaf 60) (leaf 42)
private def ct1642 := fork (leaf 28) (leaf 42)
private def ct1643 := fork (leaf 28) ct1642
private def ct1644 := fork ct1641 ct1643
private def ct1645 := fork ct1644 (leaf 18)
private def ct1646 := fork (leaf 16) (leaf 24)
private def ct1647 := fork (leaf 16) ct1646
private def ct1648 := fork (leaf 16) ct1647
private def ct1649 := fork (leaf 16) (leaf 26)
private def ct1650 := fork (leaf 16) ct1649
private def ct1651 := fork (leaf 16) ct1650
private def ct1652 := fork ct302 ct1651
private def ct1653 := fork ct1648 ct1652
private def ct1654 := fork ct302 ct1653
private def ct1655 := fork ct1645 ct1654
private def ct1656 := fork ct1655 (leaf 6)
private def ct1657 := fork ct1656 (leaf 0)
private def ct1658 := fork (leaf 42) (leaf 24)
private def ct1659 := fork ct1658 (leaf 18)
private def ct1660 := fork ct1659 (leaf 12)
private def ct1661 := fork ct1660 (leaf 6)
private def ct1662 := fork ct1661 (leaf 0)
private def ct1663 := fork (leaf 42) (leaf 18)
private def ct1664 := fork ct1663 (leaf 12)
private def ct1665 := fork ct1664 (leaf 6)
private def ct1666 := fork ct1665 (leaf 0)
private def ct1667 := fork ct1523 (leaf 6)
private def ct1668 := fork ct1667 (leaf 0)
private def row58 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1640 else (if k < 2
    then ct1657 else ct1662)) else (if k < 4 then ct1662 else (if k < 5 then ct1666 else ct1666)))
    else (if k < 9 then (if k < 7 then ct1668 else (if k < 8 then ct1668 else ct1538)) else (if k <
    11 then (if k < 10 then ct1538 else ct1539) else (if k < 12 then ct1539 else (leaf 42)))))
private def ct1670 := fork (leaf 18) (leaf 20)
private def ct1671 := fork (leaf 10) ct1670
private def ct1672 := fork ct1541 ct1671
private def ct1673 := fork ct1672 (leaf 0)
private def ct1674 := fork ct484 (leaf 2)
private def ct1675 := fork ct1674 (leaf 2)
private def ct1676 := fork ct488 (leaf 0)
private def ct1677 := fork ct1568 ct137
private def ct1678 := fork ct1676 ct1677
private def ct1679 := fork ct1675 ct1678
private def ct1680 := fork ct1679 (leaf 0)
private def ct1681 := fork (leaf 18) (leaf 2)
private def ct1682 := fork ct1681 (leaf 2)
private def ct1683 := fork ct1682 ct391
private def ct1684 := fork (leaf 2) ct1569
private def ct1685 := fork ct1684 ct397
private def ct1686 := fork ct1683 ct1685
private def ct1687 := fork ct139 ct494
private def ct1688 := fork ct1686 ct1687
private def ct1689 := fork ct1680 ct1688
private def ct1690 := fork ct1673 ct1689
private def ct1691 := fork (leaf 36) (leaf 54)
private def ct1692 := fork (leaf 26) (leaf 36)
private def ct1693 := fork (leaf 26) ct1692
private def ct1694 := fork ct1691 ct1693
private def ct1695 := fork (leaf 22) (leaf 36)
private def ct1696 := fork (leaf 22) ct1695
private def ct1697 := fork (leaf 22) ct1696
private def ct1698 := fork ct256 ct1697
private def ct1699 := fork ct1694 ct1698
private def ct1700 := fork ct1699 (leaf 12)
private def ct1701 := fork (leaf 10) (leaf 18)
private def ct1702 := fork (leaf 10) ct1701
private def ct1703 := fork (leaf 10) ct1702
private def ct1704 := fork (leaf 10) ct1703
private def ct1705 := fork (leaf 10) ct1704
private def ct1706 := fork (leaf 20) (leaf 18)
private def ct1707 := fork (leaf 20) ct1706
private def ct1708 := fork (leaf 10) ct1707
private def ct1709 := fork ct114 ct1708
private def ct1710 := fork (leaf 10) ct1709
private def ct1711 := fork ct114 ct1710
private def ct1712 := fork ct1705 ct1711
private def ct1713 := fork ct117 ct1712
private def ct1714 := fork ct1700 ct1713
private def ct1715 := fork ct1714 (leaf 0)
private def ct1716 := fork (leaf 36) (leaf 24)
private def ct1717 := fork ct1716 (leaf 18)
private def ct1718 := fork ct1717 (leaf 12)
private def ct1719 := fork ct1718 (leaf 6)
private def ct1720 := fork ct1719 (leaf 0)
private def ct1721 := fork ct722 (leaf 12)
private def ct1722 := fork ct1721 (leaf 6)
private def ct1723 := fork ct1722 (leaf 0)
private def ct1724 := fork ct1567 (leaf 0)
private def row59 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1690 else (if k < 2
    then ct1715 else ct1720)) else (if k < 4 then ct1720 else (if k < 5 then ct1723 else ct1723)))
    else (if k < 9 then (if k < 7 then ct1724 else (if k < 8 then ct1724 else ct1576)) else (if k <
    11 then (if k < 10 then ct1576 else ct1580) else (if k < 12 then ct1580 else (leaf 36)))))
private def ct1726 := fork (leaf 4) ct500
private def ct1727 := fork ct1608 ct1726
private def ct1728 := fork ct1727 (leaf 0)
private def ct1729 := fork (leaf 20) (leaf 30)
private def ct1730 := fork (leaf 20) ct1729
private def ct1731 := fork ct503 ct1730
private def ct1732 := fork (leaf 16) (leaf 30)
private def ct1733 := fork (leaf 16) ct1732
private def ct1734 := fork (leaf 16) ct1733
private def ct1735 := fork ct302 ct1734
private def ct1736 := fork (leaf 16) ct1735
private def ct1737 := fork ct302 ct1736
private def ct1738 := fork ct1731 ct1737
private def ct1739 := fork ct1738 (leaf 6)
private def ct1740 := fork ct1739 (leaf 0)
private def ct1741 := fork (leaf 30) (leaf 24)
private def ct1742 := fork ct1741 (leaf 18)
private def ct1743 := fork ct1742 (leaf 12)
private def ct1744 := fork ct1743 (leaf 6)
private def ct1745 := fork ct1744 (leaf 0)
private def ct1746 := fork (leaf 30) (leaf 18)
private def ct1747 := fork ct1746 (leaf 12)
private def ct1748 := fork ct1747 (leaf 6)
private def ct1749 := fork ct1748 (leaf 0)
private def ct1750 := fork (leaf 30) (leaf 12)
private def ct1751 := fork ct1750 (leaf 6)
private def ct1752 := fork ct1751 (leaf 0)
private def ct1753 := fork ct645 (leaf 0)
private def row60 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1728 else (if k < 2
    then ct1740 else ct1745)) else (if k < 4 then ct1745 else (if k < 5 then ct1749 else ct1749)))
    else (if k < 9 then (if k < 7 then ct1752 else (if k < 8 then ct1752 else ct1753)) else (if k <
    11 then (if k < 10 then ct1753 else ct1501) else (if k < 12 then ct1501 else (leaf 30)))))
private def ct1755 := fork ct123 ct123
private def ct1756 := fork ct521 ct1755
private def ct1757 := fork (leaf 24) (leaf 42)
private def ct1758 := fork ct1757 ct1755
private def ct1759 := fork ct1758 (leaf 6)
private def ct1760 := fork ct1756 ct1759
private def ct1761 := fork (leaf 6) ct1760
private def ct1762 := fork ct1761 (leaf 8)
private def ct1763 := fork ct816 ct1762
private def ct1764 := fork ct1539 ct1763
private def ct1765 := fork (leaf 42) (leaf 26)
private def ct1766 := fork ct1765 ct1643
private def ct1767 := fork ct1663 ct1766
private def ct1768 := fork (leaf 24) ct1767
private def ct1769 := fork ct1472 ct1473
private def ct1770 := fork (leaf 14) (leaf 24)
private def ct1771 := fork ct1769 ct1770
private def ct1772 := fork ct1768 ct1771
private def ct1773 := fork (leaf 10) (leaf 24)
private def ct1774 := fork (leaf 10) ct1773
private def ct1775 := fork (leaf 10) ct1774
private def ct1776 := fork ct114 ct1775
private def ct1777 := fork (leaf 10) ct1776
private def ct1778 := fork ct114 ct1777
private def ct1779 := fork (leaf 10) ct1778
private def ct1780 := fork ct117 ct1779
private def ct1781 := fork ct1772 ct1780
private def ct1782 := fork ct1781 (leaf 0)
private def ct1783 := fork (leaf 24) (leaf 12)
private def ct1784 := fork ct1783 (leaf 6)
private def ct1785 := fork ct1784 (leaf 0)
private def ct1786 := fork ct521 (leaf 0)
private def row61 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1764 else (if k < 2
    then ct1782 else ct439)) else (if k < 4 then ct439 else (if k < 5 then ct439 else ct439))) else
    (if k < 9 then (if k < 7 then ct1785 else (if k < 8 then ct1785 else ct1786)) else (if k < 11
    then (if k < 10 then ct1786 else ct665) else (if k < 12 then ct665 else (leaf 24)))))
private def ct1788 := fork (leaf 20) (leaf 36)
private def ct1789 := fork (leaf 20) ct1788
private def ct1790 := fork ct1789 (leaf 12)
private def ct1791 := fork ct1788 (leaf 20)
private def ct1792 := fork ct881 ct1695
private def ct1793 := fork ct1791 ct1792
private def ct1794 := fork ct1790 ct1793
private def ct1795 := fork (leaf 18) ct1794
private def ct1796 := fork ct1795 (leaf 6)
private def ct1797 := fork ct1796 (leaf 0)
private def row62 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1580 else (if k < 2
    then ct1797 else ct481)) else (if k < 4 then ct481 else (if k < 5 then ct481 else ct481))) else
    (if k < 9 then (if k < 7 then ct481 else (if k < 8 then ct481 else ct483)) else (if k < 11 then
    (if k < 10 then ct483 else ct484) else (if k < 12 then ct484 else (leaf 18)))))
private def ct1799 := fork (leaf 14) (leaf 30)
private def ct1800 := fork ct416 ct1799
private def ct1801 := fork ct1283 ct1800
private def ct1802 := fork ct1801 (leaf 6)
private def ct1803 := fork (leaf 14) ct1799
private def ct1804 := fork (leaf 14) ct1803
private def ct1805 := fork ct1804 (leaf 14)
private def ct1806 := fork (leaf 16) ct646
private def ct1807 := fork ct854 ct1806
private def ct1808 := fork ct1805 ct1807
private def ct1809 := fork ct1802 ct1808
private def ct1810 := fork (leaf 12) ct1809
private def ct1811 := fork ct1810 (leaf 0)
private def row63 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 30) else (if k < 2
    then ct1811 else ct487)) else (if k < 4 then ct487 else (if k < 5 then ct487 else ct487))) else
    (if k < 9 then (if k < 7 then ct487 else (if k < 8 then ct487 else ct487)) else (if k < 11 then
    (if k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def row64 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 24) else (if k < 2
    then ct35 else ct35)) else (if k < 4 then ct35 else (if k < 5 then ct35 else ct35))) else (if
    k < 9 then (if k < 7 then ct35 else (if k < 8 then ct35 else ct35)) else (if k < 11 then (if k <
    10 then ct35 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct1814 := fork (leaf 18) ct724
private def ct1815 := fork (leaf 18) ct1814
private def ct1816 := fork (leaf 18) ct1815
private def ct1817 := fork (leaf 18) ct1816
private def ct1818 := fork ct1817 (leaf 18)
private def ct1819 := fork ct1818 (leaf 18)
private def ct1820 := fork (leaf 18) ct1819
private def row65 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1820 else (if k < 2
    then (leaf 0) else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else
    (leaf 0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf
    0))) else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0)
    else (leaf 0)))))
private def ct1822 := fork ct1750 ct1750
private def ct1823 := fork (leaf 12) ct1822
private def ct1824 := fork (leaf 12) ct1823
private def ct1825 := fork (leaf 12) ct1824
private def ct1826 := fork (leaf 12) ct1825
private def ct1827 := fork (leaf 12) ct1826
private def ct1828 := fork ct1827 (leaf 12)
private def ct1829 := fork (leaf 12) (leaf 30)
private def ct1830 := fork (leaf 12) ct1829
private def ct1831 := fork (leaf 30) ct1830
private def ct1832 := fork (leaf 30) ct1831
private def ct1833 := fork (leaf 30) ct1832
private def ct1834 := fork (leaf 30) ct1829
private def ct1835 := fork ct1834 (leaf 12)
private def ct1836 := fork ct1750 (leaf 30)
private def ct1837 := fork (leaf 30) ct1836
private def ct1838 := fork ct1835 ct1837
private def ct1839 := fork ct1833 ct1838
private def ct1840 := fork ct1839 (leaf 12)
private def ct1841 := fork ct1840 (leaf 12)
private def ct1842 := fork ct1828 ct1841
private def ct1843 := fork ct498 ct631
private def ct1844 := fork ct498 ct1843
private def ct1845 := fork (leaf 0) ct1844
private def ct1846 := fork ct1501 ct1750
private def ct1847 := fork ct659 ct1846
private def ct1848 := fork ct659 ct1847
private def ct1849 := fork ct1845 ct1848
private def ct1850 := fork (leaf 0) ct1849
private def ct1851 := fork ct661 ct1850
private def ct1852 := fork ct1851 (leaf 0)
private def row66 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1842 else (if k < 2
    then ct1852 else ct662)) else (if k < 4 then ct662 else (if k < 5 then ct661 else ct661))) else
    (if k < 9 then (if k < 7 then ct660 else (if k < 8 then ct660 else ct659)) else (if k < 11 then
    (if k < 10 then ct659 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct1854 := fork ct683 ct692
private def ct1855 := fork ct682 ct1854
private def ct1856 := fork ct692 (leaf 6)
private def ct1857 := fork (leaf 24) ct686
private def ct1858 := fork ct1856 ct1857
private def ct1859 := fork ct1855 ct1858
private def ct1860 := fork ct1859 (leaf 0)
private def ct1861 := fork ct585 ct522
private def ct1862 := fork (leaf 6) ct1861
private def ct1863 := fork ct521 ct1862
private def ct1864 := fork ct1863 (leaf 6)
private def ct1865 := fork ct1864 (leaf 0)
private def ct1866 := fork ct521 (leaf 6)
private def ct1867 := fork ct1866 (leaf 6)
private def ct1868 := fork ct1867 (leaf 6)
private def ct1869 := fork ct1868 (leaf 0)
private def ct1870 := fork ct1867 (leaf 0)
private def ct1871 := fork ct1866 (leaf 0)
private def row67 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then (leaf 6) else (if k < 2
    then ct1860 else ct1865)) else (if k < 4 then ct1869 else (if k < 5 then ct1870 else ct1870)))
    else (if k < 9 then (if k < 7 then ct1871 else (if k < 8 then ct1871 else ct1786)) else (if k <
    11 then (if k < 10 then ct1786 else ct665) else (if k < 12 then ct665 else (leaf 24)))))
private def ct1873 := fork ct484 ct745
private def ct1874 := fork ct1873 ct712
private def ct1875 := fork ct709 ct1874
private def ct1876 := fork ct743 ct602
private def ct1877 := fork ct1876 (leaf 0)
private def ct1878 := fork ct743 (leaf 18)
private def ct1879 := fork ct707 ct1878
private def ct1880 := fork ct1879 ct718
private def ct1881 := fork ct1877 ct1880
private def ct1882 := fork ct1875 ct1881
private def ct1883 := fork ct482 (leaf 18)
private def ct1884 := fork (leaf 18) ct1883
private def ct1885 := fork ct482 ct1883
private def ct1886 := fork (leaf 18) ct618
private def ct1887 := fork ct1885 ct1886
private def ct1888 := fork ct1884 ct1887
private def ct1889 := fork ct1886 (leaf 6)
private def ct1890 := fork (leaf 18) (leaf 34)
private def ct1891 := fork (leaf 18) ct1890
private def ct1892 := fork (leaf 18) ct1891
private def ct1893 := fork ct482 ct1892
private def ct1894 := fork (leaf 18) ct1893
private def ct1895 := fork ct482 ct1894
private def ct1896 := fork (leaf 18) ct1895
private def ct1897 := fork ct1889 ct1896
private def ct1898 := fork ct1888 ct1897
private def ct1899 := fork ct1898 (leaf 0)
private def ct1900 := fork ct1882 ct1899
private def ct1901 := fork ct601 (leaf 18)
private def ct1902 := fork (leaf 0) ct1901
private def ct1903 := fork ct601 ct1902
private def ct1904 := fork (leaf 0) ct1903
private def ct1905 := fork ct484 ct1904
private def ct1906 := fork ct1905 (leaf 0)
private def ct1907 := fork ct1906 (leaf 0)
private def row68 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1900 else (if k < 2
    then ct1907 else ct752)) else (if k < 4 then ct752 else (if k < 5 then ct751 else ct751))) else
    (if k < 9 then (if k < 7 then ct750 else (if k < 8 then ct750 else ct749)) else (if k < 11 then
    (if k < 10 then ct749 else ct484) else (if k < 12 then ct484 else (leaf 18)))))
private def ct1909 := fork ct634 ct561
private def ct1910 := fork ct558 ct1909
private def ct1911 := fork ct823 (leaf 0)
private def ct1912 := fork ct553 (leaf 0)
private def ct1913 := fork ct498 ct955
private def ct1914 := fork (leaf 12) ct1913
private def ct1915 := fork ct498 ct1914
private def ct1916 := fork (leaf 12) ct1915
private def ct1917 := fork ct1912 ct1916
private def ct1918 := fork ct763 ct1917
private def ct1919 := fork ct1911 ct1918
private def ct1920 := fork ct1910 ct1919
private def ct1921 := fork (leaf 46) (leaf 18)
private def ct1922 := fork (leaf 46) (leaf 30)
private def ct1923 := fork (leaf 18) (leaf 28)
private def ct1924 := fork (leaf 18) ct1923
private def ct1925 := fork ct1922 ct1924
private def ct1926 := fork ct1921 ct1925
private def ct1927 := fork (leaf 30) ct1926
private def ct1928 := fork ct1769 (leaf 14)
private def ct1929 := fork ct1927 ct1928
private def ct1930 := fork ct486 ct1829
private def ct1931 := fork (leaf 12) ct1930
private def ct1932 := fork ct1931 (leaf 6)
private def ct1933 := fork (leaf 12) ct1830
private def ct1934 := fork ct1933 (leaf 12)
private def ct1935 := fork (leaf 12) ct869
private def ct1936 := fork ct486 ct1935
private def ct1937 := fork (leaf 12) ct1936
private def ct1938 := fork ct486 ct1937
private def ct1939 := fork ct1934 ct1938
private def ct1940 := fork ct1932 ct1939
private def ct1941 := fork ct1929 ct1940
private def ct1942 := fork ct1941 (leaf 0)
private def ct1943 := fork ct1920 ct1942
private def ct1944 := fork ct630 (leaf 12)
private def ct1945 := fork (leaf 0) ct1944
private def ct1946 := fork ct630 ct1945
private def ct1947 := fork (leaf 0) ct1946
private def ct1948 := fork ct498 ct1947
private def ct1949 := fork ct1948 (leaf 0)
private def ct1950 := fork ct1949 (leaf 0)
private def ct1951 := fork ct487 (leaf 0)
private def ct1952 := fork ct1951 (leaf 0)
private def ct1953 := fork ct1952 (leaf 0)
private def row69 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1943 else (if k < 2
    then ct1950 else ct1953)) else (if k < 4 then ct1953 else (if k < 5 then ct661 else ct661)))
    else (if k < 9 then (if k < 7 then ct660 else (if k < 8 then ct660 else ct659)) else (if k < 11
    then (if k < 10 then ct659 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct1955 := fork ct805 ct783
private def ct1956 := fork ct782 ct1955
private def ct1957 := fork ct804 ct794
private def ct1958 := fork ct1956 ct1957
private def ct1959 := fork ct798 ct1957
private def ct1960 := fork (leaf 6) ct783
private def ct1961 := fork (leaf 6) ct1960
private def ct1962 := fork ct1961 ct792
private def ct1963 := fork ct782 (leaf 6)
private def ct1964 := fork ct782 ct1963
private def ct1965 := fork ct794 ct1964
private def ct1966 := fork ct1962 ct1965
private def ct1967 := fork ct1959 ct1966
private def ct1968 := fork ct1958 ct1967
private def ct1969 := fork (leaf 0) ct1968
private def ct1970 := fork ct436 (leaf 18)
private def ct1971 := fork ct1970 (leaf 12)
private def ct1972 := fork ct1971 (leaf 6)
private def ct1973 := fork ct1972 (leaf 0)
private def row70 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1969 else (if k < 2
    then ct439 else ct1973)) else (if k < 4 then ct1973 else (if k < 5 then ct439 else ct439))) else
    (if k < 9 then (if k < 7 then ct1785 else (if k < 8 then ct1785 else ct1786)) else (if k < 11
    then (if k < 10 then ct1786 else ct665) else (if k < 12 then ct665 else (leaf 24)))))
private def ct1975 := fork (leaf 34) (leaf 6)
private def ct1976 := fork (leaf 34) (leaf 18)
private def ct1977 := fork ct1976 ct930
private def ct1978 := fork ct1975 ct1977
private def ct1979 := fork (leaf 18) ct1978
private def ct1980 := fork ct1979 ct388
private def ct1981 := fork ct603 (leaf 0)
private def ct1982 := fork (leaf 16) (leaf 18)
private def ct1983 := fork (leaf 34) (leaf 52)
private def ct1984 := fork (leaf 34) ct1983
private def ct1985 := fork ct1982 ct1984
private def ct1986 := fork (leaf 16) ct1985
private def ct1987 := fork (leaf 0) ct1986
private def ct1988 := fork (leaf 0) ct1987
private def ct1989 := fork (leaf 0) ct1988
private def ct1990 := fork (leaf 0) ct1989
private def ct1991 := fork ct1981 ct1990
private def ct1992 := fork ct1981 ct1991
private def ct1993 := fork ct1980 ct1992
private def ct1994 := fork (leaf 18) ct727
private def ct1995 := fork ct1994 (leaf 12)
private def ct1996 := fork ct1995 (leaf 6)
private def ct1997 := fork ct1996 (leaf 0)
private def ct1998 := fork ct479 (leaf 12)
private def ct1999 := fork ct1998 (leaf 12)
private def ct2000 := fork ct1999 (leaf 6)
private def ct2001 := fork ct2000 (leaf 0)
private def ct2002 := fork ct1998 (leaf 6)
private def ct2003 := fork ct2002 (leaf 0)
private def row71 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct1993 else (if k < 2
    then ct1997 else ct2001)) else (if k < 4 then ct2001 else (if k < 5 then ct2003 else ct2003)))
    else (if k < 9 then (if k < 7 then ct481 else (if k < 8 then ct481 else ct483)) else (if k < 11
    then (if k < 10 then ct483 else ct484) else (if k < 12 then ct484 else (leaf 18)))))
private def ct2005 := fork (leaf 28) (leaf 0)
private def ct2006 := fork (leaf 28) (leaf 12)
private def ct2007 := fork ct2006 ct945
private def ct2008 := fork ct2005 ct2007
private def ct2009 := fork (leaf 12) ct2008
private def ct2010 := fork ct2009 (leaf 0)
private def ct2011 := fork ct486 (leaf 12)
private def ct2012 := fork (leaf 12) ct567
private def ct2013 := fork ct2012 (leaf 12)
private def ct2014 := fork ct2011 ct2013
private def ct2015 := fork ct2012 (leaf 6)
private def ct2016 := fork (leaf 12) ct2011
private def ct2017 := fork ct2015 ct2016
private def ct2018 := fork ct2014 ct2017
private def ct2019 := fork ct2018 (leaf 6)
private def ct2020 := fork ct2019 (leaf 0)
private def row72 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2010 else (if k < 2
    then ct2020 else ct777)) else (if k < 4 then ct777 else (if k < 5 then ct778 else ct778))) else
    (if k < 9 then (if k < 7 then ct779 else (if k < 8 then ct779 else ct487)) else (if k < 11 then
    (if k < 10 then ct487 else ct498) else (if k < 12 then ct498 else (leaf 12)))))
private def ct2022 := fork ct925 ct7
private def ct2023 := fork ct925 ct2022
private def ct2024 := fork (leaf 6) ct2023
private def ct2025 := fork ct35 ct578
private def ct2026 := fork ct2025 ct784
private def ct2027 := fork ct805 ct2026
private def ct2028 := fork ct2025 (leaf 0)
private def ct2029 := fork ct783 ct781
private def ct2030 := fork ct35 ct2029
private def ct2031 := fork ct797 ct2030
private def ct2032 := fork ct2028 ct2031
private def ct2033 := fork ct2027 ct2032
private def ct2034 := fork ct2033 (leaf 0)
private def row73 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2024 else (if k < 2
    then ct2034 else ct816)) else (if k < 4 then ct816 else (if k < 5 then ct815 else ct815))) else
    (if k < 9 then (if k < 7 then ct814 else (if k < 8 then ct814 else ct813)) else (if k < 11 then
    (if k < 10 then ct813 else ct35) else (if k < 12 then ct35 else (leaf 6)))))
private def ct2036 := fork ct941 ct859
private def ct2037 := fork (leaf 0) ct988
private def ct2038 := fork (leaf 0) ct2037
private def ct2039 := fork (leaf 0) ct2038
private def ct2040 := fork (leaf 0) ct2039
private def ct2041 := fork (leaf 0) ct2040
private def ct2042 := fork (leaf 0) ct2041
private def ct2043 := fork (leaf 0) ct2042
private def ct2044 := fork ct2043 (leaf 0)
private def row74 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2036 else (if k < 2
    then ct2044 else (leaf 0))) else (if k < 4 then (leaf 0) else (if k < 5 then (leaf 0) else (leaf
    0)))) else (if k < 9 then (if k < 7 then (leaf 0) else (if k < 8 then (leaf 0) else (leaf 0)))
    else (if k < 11 then (if k < 10 then (leaf 0) else (leaf 0)) else (if k < 12 then (leaf 0) else
    (leaf 0)))))
private def ct2046 := fork (leaf 28) (leaf 10)
private def ct2047 := fork (leaf 10) ct1025
private def ct2048 := fork ct2046 ct2047
private def ct2049 := fork ct2048 (leaf 6)
private def ct2050 := fork (leaf 6) ct1207
private def ct2051 := fork (leaf 6) ct2050
private def ct2052 := fork (leaf 6) ct2051
private def ct2053 := fork ct2049 ct2052
private def ct2054 := fork ct2053 (leaf 6)
private def ct2055 := fork ct2054 (leaf 0)
private def ct2056 := fork ct895 ct2055
private def row75 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2056 else (if k < 2
    then ct896 else ct895)) else (if k < 4 then ct895 else (if k < 5 then ct894 else ct894))) else
    (if k < 9 then (if k < 7 then ct893 else (if k < 8 then ct893 else ct892)) else (if k < 11 then
    (if k < 10 then ct892 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
private def ct2058 := fork (leaf 22) (leaf 4)
private def ct2059 := fork (leaf 40) (leaf 0)
private def ct2060 := fork (leaf 40) (leaf 22)
private def ct2061 := fork ct2059 ct2060
private def ct2062 := fork ct2058 ct2061
private def ct2063 := fork ct2062 (leaf 4)
private def ct2064 := fork ct2063 ct66
private def ct2065 := fork ct794 ct1965
private def ct2066 := fork ct2064 ct2065
private def ct2067 := fork ct925 (leaf 6)
private def ct2068 := fork ct2067 (leaf 6)
private def ct2069 := fork ct2068 (leaf 6)
private def ct2070 := fork ct2069 (leaf 6)
private def ct2071 := fork ct2070 (leaf 0)
private def ct2072 := fork ct2066 ct2071
private def ct2073 := fork ct925 (leaf 4)
private def ct2074 := fork ct0 ct1041
private def ct2075 := fork ct2073 ct2074
private def ct2076 := fork ct2075 (leaf 0)
private def ct2077 := fork (leaf 0) ct974
private def ct2078 := fork (leaf 0) ct2077
private def ct2079 := fork (leaf 0) ct2078
private def ct2080 := fork ct2076 ct2079
private def ct2081 := fork ct2080 (leaf 0)
private def ct2082 := fork ct926 (leaf 0)
private def ct2083 := fork ct2082 (leaf 0)
private def ct2084 := fork ct2083 (leaf 0)
private def row76 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2072 else (if k < 2
    then ct2081 else ct2084)) else (if k < 4 then ct1080 else (if k < 5 then ct1079 else ct1079)))
    else (if k < 9 then (if k < 7 then ct1078 else (if k < 8 then ct1078 else ct1077)) else (if k <
    11 then (if k < 10 then ct1077 else ct927) else (if k < 12 then ct927 else (leaf 22)))))
private def ct2086 := fork ct1083 (leaf 0)
private def ct2087 := fork ct2086 (leaf 0)
private def ct2088 := fork ct2087 (leaf 0)
private def ct2089 := fork ct1975 (leaf 34)
private def ct2090 := fork (leaf 34) ct2089
private def ct2091 := fork ct1975 ct2090
private def ct2092 := fork (leaf 34) ct2091
private def ct2093 := fork ct2092 (leaf 6)
private def ct2094 := fork ct2093 (leaf 0)
private def ct2095 := fork ct2088 ct2094
private def row77 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2095 else (if k < 2
    then ct1128 else ct1128)) else (if k < 4 then ct1128 else (if k < 5 then ct1127 else ct1127)))
    else (if k < 9 then (if k < 7 then ct1126 else (if k < 8 then ct1126 else ct1125)) else (if k <
    11 then (if k < 10 then ct1125 else ct941) else (if k < 12 then ct941 else (leaf 16)))))
private def ct2097 := fork ct2005 (leaf 28)
private def ct2098 := fork (leaf 28) ct2097
private def ct2099 := fork ct2098 (leaf 28)
private def ct2100 := fork ct2005 ct2098
private def ct2101 := fork (leaf 28) ct2100
private def ct2102 := fork ct2005 ct2101
private def ct2103 := fork ct2099 ct2102
private def ct2104 := fork ct2098 ct2099
private def ct2105 := fork ct2101 ct2104
private def ct2106 := fork ct2101 ct2105
private def ct2107 := fork ct2103 ct2106
private def ct2108 := fork ct1031 (leaf 6)
private def ct2109 := fork ct2108 (leaf 0)
private def ct2110 := fork ct2107 ct2109
private def ct2111 := fork ct2098 (leaf 0)
private def ct2112 := fork ct2111 ct2101
private def ct2113 := fork ct2104 ct2112
private def ct2114 := fork ct2113 (leaf 0)
private def ct2115 := fork ct2101 (leaf 0)
private def ct2116 := fork ct2115 (leaf 0)
private def ct2117 := fork ct2005 (leaf 0)
private def ct2118 := fork ct2117 (leaf 0)
private def ct2119 := fork ct2118 (leaf 0)
private def row78 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2110 else (if k < 2
    then ct2114 else ct2116)) else (if k < 4 then ct2118 else (if k < 5 then ct2119 else ct2119)))
    else (if k < 9 then (if k < 7 then ct2118 else (if k < 8 then ct2118 else ct2117)) else (if k <
    11 then (if k < 10 then ct2117 else ct2005) else (if k < 12 then ct2005 else (leaf 28)))))
private def ct2121 := fork ct1038 (leaf 22)
private def ct2122 := fork ct927 ct1040
private def ct2123 := fork ct2121 ct2122
private def ct2124 := fork ct1038 ct2121
private def ct2125 := fork ct1040 ct2124
private def ct2126 := fork ct1040 ct2125
private def ct2127 := fork ct2123 ct2126
private def ct2128 := fork (leaf 22) (leaf 40)
private def ct2129 := fork (leaf 22) ct2128
private def ct2130 := fork (leaf 22) ct2129
private def ct2131 := fork ct2130 ct898
private def ct2132 := fork ct881 ct2131
private def ct2133 := fork (leaf 22) ct2132
private def ct2134 := fork ct2133 (leaf 6)
private def ct2135 := fork ct2134 (leaf 0)
private def ct2136 := fork ct2127 ct2135
private def ct2137 := fork ct1038 (leaf 0)
private def ct2138 := fork ct2137 ct1040
private def ct2139 := fork ct2124 ct2138
private def ct2140 := fork ct2139 (leaf 0)
private def ct2141 := fork ct1040 (leaf 0)
private def ct2142 := fork ct2141 (leaf 0)
private def row79 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2136 else (if k < 2
    then ct2140 else ct2142)) else (if k < 4 then ct1078 else (if k < 5 then ct1079 else ct1079)))
    else (if k < 9 then (if k < 7 then ct1078 else (if k < 8 then ct1078 else ct1077)) else (if k <
    11 then (if k < 10 then ct1077 else ct927) else (if k < 12 then ct927 else (leaf 22)))))
private def ct2144 := fork ct1085 (leaf 0)
private def ct2145 := fork ct1083 (leaf 16)
private def ct2146 := fork ct1083 ct2145
private def ct2147 := fork ct1085 ct2146
private def ct2148 := fork ct941 ct1085
private def ct2149 := fork ct2145 ct2148
private def ct2150 := fork ct2086 ct2149
private def ct2151 := fork ct2147 ct2150
private def ct2152 := fork ct2144 ct2151
private def ct2153 := fork (leaf 0) ct2152
private def ct2154 := fork ct1488 (leaf 16)
private def ct2155 := fork ct1488 ct2154
private def ct2156 := fork ct1488 (leaf 6)
private def ct2157 := fork (leaf 16) ct1113
private def ct2158 := fork (leaf 16) ct2157
private def ct2159 := fork ct2158 ct1489
private def ct2160 := fork ct2156 ct2159
private def ct2161 := fork ct2155 ct2160
private def ct2162 := fork ct2161 (leaf 0)
private def ct2163 := fork (leaf 16) ct1489
private def ct2164 := fork ct2163 (leaf 6)
private def ct2165 := fork ct2164 (leaf 0)
private def row80 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2153 else (if k < 2
    then ct2162 else ct2165)) else (if k < 4 then ct939 else (if k < 5 then ct938 else ct938))) else
    (if k < 9 then (if k < 7 then ct939 else (if k < 8 then ct939 else ct940)) else (if k < 11 then
    (if k < 10 then ct940 else ct941) else (if k < 12 then ct941 else (leaf 16)))))
private def ct2167 := fork ct944 (leaf 0)
private def ct2168 := fork (leaf 28) ct2046
private def ct2169 := fork (leaf 10) ct2168
private def ct2170 := fork (leaf 10) ct2169
private def ct2171 := fork ct944 ct2170
private def ct2172 := fork ct862 ct951
private def ct2173 := fork ct2171 ct2172
private def ct2174 := fork ct2167 ct2173
private def ct2175 := fork ct1140 ct2174
private def ct2176 := fork (leaf 28) (leaf 44)
private def ct2177 := fork (leaf 28) ct2176
private def ct2178 := fork (leaf 28) ct2177
private def ct2179 := fork ct880 (leaf 28)
private def ct2180 := fork ct2178 ct2179
private def ct2181 := fork ct2180 (leaf 12)
private def ct2182 := fork ct2046 ct1021
private def ct2183 := fork ct2182 (leaf 6)
private def ct2184 := fork (leaf 28) ct2047
private def ct2185 := fork ct2184 ct1021
private def ct2186 := fork ct1020 ct2185
private def ct2187 := fork (leaf 28) ct2186
private def ct2188 := fork ct2183 ct2187
private def ct2189 := fork ct2181 ct2188
private def ct2190 := fork ct2189 (leaf 0)
private def ct2191 := fork ct2175 ct2190
private def ct2192 := fork ct951 (leaf 0)
private def ct2193 := fork ct2192 (leaf 0)
private def ct2194 := fork ct2167 (leaf 0)
private def ct2195 := fork ct2194 (leaf 0)
private def row81 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2191 else (if k < 2
    then ct2193 else ct2195)) else (if k < 4 then ct894 else (if k < 5 then ct894 else ct894))) else
    (if k < 9 then (if k < 7 then ct893 else (if k < 8 then ct893 else ct892)) else (if k < 11 then
    (if k < 10 then ct892 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
private def ct2197 := fork ct65 ct16
private def ct2198 := fork ct23 ct2197
private def ct2199 := fork ct16 ct24
private def ct2200 := fork ct67 ct2199
private def ct2201 := fork ct2198 ct2200
private def ct2202 := fork (leaf 0) ct2201
private def ct2203 := fork (leaf 22) (leaf 38)
private def ct2204 := fork (leaf 22) ct2203
private def ct2205 := fork (leaf 22) ct2204
private def ct2206 := fork (leaf 22) ct2205
private def ct2207 := fork (leaf 22) ct2206
private def ct2208 := fork (leaf 22) ct910
private def ct2209 := fork ct2208 (leaf 12)
private def ct2210 := fork ct912 ct898
private def ct2211 := fork ct2209 ct2210
private def ct2212 := fork ct2207 ct2211
private def ct2213 := fork ct2212 (leaf 6)
private def ct2214 := fork ct2213 (leaf 0)
private def ct2215 := fork ct881 ct910
private def ct2216 := fork ct2215 (leaf 12)
private def ct2217 := fork ct2216 (leaf 6)
private def ct2218 := fork ct2217 (leaf 0)
private def row82 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2202 else (if k < 2
    then ct2214 else ct2218)) else (if k < 4 then ct920 else (if k < 5 then ct922 else ct922))) else
    (if k < 9 then (if k < 7 then ct924 else (if k < 8 then ct924 else ct926)) else (if k < 11 then
    (if k < 10 then ct926 else ct927) else (if k < 12 then ct927 else (leaf 22)))))
private def ct2220 := fork ct37 (leaf 16)
private def ct2221 := fork (leaf 0) ct2220
private def ct2222 := fork ct37 ct2221
private def ct2223 := fork (leaf 0) ct2222
private def ct2224 := fork ct941 ct2223
private def ct2225 := fork ct2224 (leaf 0)
private def ct2226 := fork ct1086 ct988
private def ct2227 := fork ct2226 (leaf 0)
private def ct2228 := fork ct2227 ct1098
private def ct2229 := fork ct1092 ct2228
private def ct2230 := fork ct2225 ct2229
private def ct2231 := fork (leaf 0) ct2230
private def ct2232 := fork ct854 ct1114
private def ct2233 := fork (leaf 16) (leaf 32)
private def ct2234 := fork (leaf 16) ct2233
private def ct2235 := fork (leaf 16) ct2234
private def ct2236 := fork (leaf 16) ct2235
private def ct2237 := fork (leaf 16) ct2236
private def ct2238 := fork ct2232 ct2237
private def ct2239 := fork ct1488 ct2238
private def ct2240 := fork ct931 ct1489
private def ct2241 := fork ct932 ct2240
private def ct2242 := fork ct2239 ct2241
private def ct2243 := fork ct2242 (leaf 0)
private def ct2244 := fork ct929 ct1114
private def ct2245 := fork (leaf 6) ct2244
private def ct2246 := fork ct854 ct2245
private def ct2247 := fork ct2246 (leaf 6)
private def ct2248 := fork ct2247 (leaf 0)
private def row83 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2231 else (if k < 2
    then ct2243 else ct2248)) else (if k < 4 then ct937 else (if k < 5 then ct938 else ct938))) else
    (if k < 9 then (if k < 7 then ct939 else (if k < 8 then ct939 else ct940)) else (if k < 11 then
    (if k < 10 then ct940 else ct941) else (if k < 12 then ct941 else (leaf 16)))))
private def ct2250 := fork ct862 ct946
private def ct2251 := fork ct862 ct2250
private def ct2252 := fork (leaf 10) (leaf 26)
private def ct2253 := fork (leaf 10) ct2252
private def ct2254 := fork (leaf 10) ct2253
private def ct2255 := fork ct943 ct2254
private def ct2256 := fork ct944 ct2255
private def ct2257 := fork ct2251 ct2256
private def ct2258 := fork ct951 ct2257
private def ct2259 := fork ct1188 (leaf 0)
private def ct2260 := fork ct2259 ct953
private def ct2261 := fork ct2258 ct2260
private def ct2262 := fork ct958 (leaf 12)
private def ct2263 := fork ct2262 (leaf 6)
private def ct2264 := fork ct2263 (leaf 0)
private def ct2265 := fork ct2261 ct2264
private def ct2266 := fork ct863 ct1178
private def ct2267 := fork (leaf 0) ct2266
private def ct2268 := fork ct862 ct2267
private def ct2269 := fork ct2268 (leaf 0)
private def ct2270 := fork ct2269 (leaf 0)
private def row84 (k : Nat) : Tree := (if k < 6 then (if k < 3 then (if k < 1 then ct2265 else (if k < 2
    then ct2270 else ct895)) else (if k < 4 then ct895 else (if k < 5 then ct894 else ct894))) else
    (if k < 9 then (if k < 7 then ct893 else (if k < 8 then ct893 else ct892)) else (if k < 11 then
    (if k < 10 then ct892 else ct862) else (if k < 12 then ct862 else (leaf 10)))))
def leftBook : Book := fun j => (if j.val < 42 then (if j.val < 21 then (if j.val < 10 then (if
                                  j.val < 5 then (if j.val < 2 then (if j.val < 1 then row0 else
                                  row1) else (if j.val < 3 then row2 else (if j.val < 4 then row3
                                  else row4))) else (if j.val < 7 then (if j.val < 6 then row5 else
                                  row6) else (if j.val < 8 then row7 else (if j.val < 9 then row8
                                  else row9)))) else (if j.val < 15 then (if j.val < 12 then (if
                                  j.val < 11 then row10 else row11) else (if j.val < 13 then row12
                                  else (if j.val < 14 then row13 else row14))) else (if j.val < 18
                                  then (if j.val < 16 then row15 else (if j.val < 17 then row16 else
                                  row17)) else (if j.val < 19 then row18 else (if j.val < 20 then
                                  row19 else row20))))) else (if j.val < 31 then (if j.val < 26 then
                                  (if j.val < 23 then (if j.val < 22 then row21 else row22) else (if
                                  j.val < 24 then row23 else (if j.val < 25 then row24 else row25)))
                                  else (if j.val < 28 then (if j.val < 27 then row26 else row27)
                                  else (if j.val < 29 then row28 else (if j.val < 30 then row29 else
                                  row30)))) else (if j.val < 36 then (if j.val < 33 then (if j.val <
                                  32 then row31 else row32) else (if j.val < 34 then row33 else (if
                                  j.val < 35 then row34 else row35))) else (if j.val < 39 then (if
                                  j.val < 37 then row36 else (if j.val < 38 then row37 else row38))
                                  else (if j.val < 40 then row39 else (if j.val < 41 then row40 else
                                  row41)))))) else (if j.val < 63 then (if j.val < 52 then (if
                                  j.val < 47 then (if j.val < 44 then (if j.val < 43 then row42 else
                                  row43) else (if j.val < 45 then row44 else (if j.val < 46 then
                                  row45 else row46))) else (if j.val < 49 then (if j.val < 48 then
                                  row47 else row48) else (if j.val < 50 then row49 else (if j.val <
                                  51 then row50 else row51)))) else (if j.val < 57 then (if j.val <
                                  54 then (if j.val < 53 then row52 else row53) else (if j.val < 55
                                  then row54 else (if j.val < 56 then row55 else row56))) else (if
                                  j.val < 60 then (if j.val < 58 then row57 else (if j.val < 59 then
                                  row58 else row59)) else (if j.val < 61 then row60 else (if j.val <
                                  62 then row61 else row62))))) else (if j.val < 74 then (if j.val <
                                  68 then (if j.val < 65 then (if j.val < 64 then row63 else row64)
                                  else (if j.val < 66 then row65 else (if j.val < 67 then row66 else
                                  row67))) else (if j.val < 71 then (if j.val < 69 then row68 else
                                  (if j.val < 70 then row69 else row70)) else (if j.val < 72 then
                                  row71 else (if j.val < 73 then row72 else row73)))) else (if
                                  j.val < 79 then (if j.val < 76 then (if j.val < 75 then row74 else
                                  row75) else (if j.val < 77 then row76 else (if j.val < 78 then
                                  row77 else row78))) else (if j.val < 82 then (if j.val < 80 then
                                  row79 else (if j.val < 81 then row80 else row81)) else (if j.val <
                                  83 then row82 else (if j.val < 84 then row83 else row84)))))))

private theorem cut0 : borders leftBook 0 = true := by decide +kernel
private def m0a22 := Plan.absorb
private theorem vm0a22 : probe leftBook 0 m0a22 [false,false] = true := by decide +kernel
private def m0a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.check 8)) (Plan.split
    (Plan.check 7) (Plan.check 7))))
private theorem vm0a32222 : probe leftBook 0 m0a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m0a322322 := (Plan.check 4)
private theorem vm0a322322 : probe leftBook 0 m0a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m0a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm0a3223322 : probe leftBook 0 m0a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m0a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm0a322333 : probe leftBook 0 m0a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m0a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm0a332222 : probe leftBook 0 m0a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m0a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm0a3322322 : probe leftBook 0 m0a3322322 [true,true,false,false,true,false,false] = true :=
    by decide +kernel
private def m0a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm0a332233 : probe leftBook 0 m0a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m0a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm0a33322 : probe leftBook 0 m0a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m0a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm0a333322 : probe leftBook 0 m0a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m0a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm0a33333 : probe leftBook 0 m0a33333 [true,true,true,true,true] = true := by decide +kernel
private theorem cost0 : ∃ pl, probe leftBook 0 pl [] = true :=
  ⟨(Plan.split m0a22 (Plan.split (Plan.split m0a32222 (Plan.split m0a322322 (Plan.split m0a3223322
      m0a322333))) (Plan.split (Plan.split m0a332222 (Plan.split m0a3322322 m0a332233)) (Plan.split
      m0a33322 (Plan.split m0a333322 m0a33333))))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a32222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a3223322⟩,vm0a322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm0a332222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a3322322⟩,
      vm0a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a33322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm0a333322⟩,vm0a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit0 : Covers (portion leftBook) 0 1 := coversOne ⟨cut0,cost0⟩
private theorem cut1 : borders leftBook 1 = true := by decide +kernel
private def m1a2222 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split (Plan.split Plan.free
    (Plan.check 8)) Plan.free)))
private theorem vm1a2222 : probe leftBook 1 m1a2222 [false,false,false,false] = true := by decide +kernel
private def m1a22322 := Plan.free
private theorem vm1a22322 : probe leftBook 1 m1a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m1a223322 := Plan.free
private theorem vm1a223322 : probe leftBook 1 m1a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m1a2233322 := Plan.free
private theorem vm1a2233322 : probe leftBook 1 m1a2233322 [false,false,true,true,true,false,false] = true :=
    by decide +kernel
private def m1a22333322 := Plan.free
private theorem vm1a22333322 : probe leftBook 1 m1a22333322 [false,false,true,true,true,true,false,false] =
    true := by decide +kernel
private def m1a223333322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))
private theorem vm1a223333322 : probe leftBook 1 m1a223333322 [false,false,true,true,true,true,true,false,
    false] = true := by decide +kernel
private def m1a22333333 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check
    9) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm1a22333333 : probe leftBook 1 m1a22333333 [false,false,true,true,true,true,true,true] =
    true := by decide +kernel
private def m1a32222 := (Plan.check 3)
private theorem vm1a32222 : probe leftBook 1 m1a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m1a32232222 := (Plan.check 6)
private theorem vm1a32232222 : probe leftBook 1 m1a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m1a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm1a3223223 : probe leftBook 1 m1a3223223 [true,false,false,true,false,false,true] = true :=
    by decide +kernel
private def m1a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm1a32233 : probe leftBook 1 m1a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m1a33 := Plan.absorb
private theorem vm1a33 : probe leftBook 1 m1a33 [true,true] = true := by decide +kernel
private theorem cost1 : ∃ pl, probe leftBook 1 pl [] = true :=
  ⟨(Plan.split (Plan.split m1a2222 (Plan.split m1a22322 (Plan.split m1a223322 (Plan.split m1a2233322
      (Plan.split m1a22333322 (Plan.split m1a223333322 m1a22333333)))))) (Plan.split (Plan.split
      m1a32222 (Plan.split (Plan.split m1a32232222 m1a3223223) m1a32233)) m1a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm1a2222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm1a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm1a223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm1a2233322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm1a22333322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm1a223333322⟩,
      vm1a22333333⟩)⟩)⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm1a32222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm1a32232222⟩,vm1a3223223⟩)⟩,vm1a32233⟩)⟩)⟩,vm1a33⟩)⟩)⟩
private theorem unit1 : Covers (portion leftBook) 1 1 := coversOne ⟨cut1,cost1⟩
private theorem cut2 : borders leftBook 2 = true := by decide +kernel
private def m2a22 := Plan.free
private theorem vm2a22 : probe leftBook 2 m2a22 [false,false] = true := by decide +kernel
private def m2a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm2a3222222 : probe leftBook 2 m2a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m2a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm2a322223 : probe leftBook 2 m2a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m2a3223 := (Plan.check 3)
private theorem vm2a3223 : probe leftBook 2 m2a3223 [true,false,false,true] = true := by decide +kernel
private def m2a33 := Plan.absorb
private theorem vm2a33 : probe leftBook 2 m2a33 [true,true] = true := by decide +kernel
private theorem cost2 : ∃ pl, probe leftBook 2 pl [] = true :=
  ⟨(Plan.split m2a22 (Plan.split (Plan.split (Plan.split m2a3222222 m2a322223) m2a3223) m2a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm2a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm2a3222222⟩,vm2a322223⟩)⟩,
      vm2a3223⟩)⟩,vm2a33⟩)⟩)⟩
private theorem unit2 : Covers (portion leftBook) 2 1 := coversOne ⟨cut2,cost2⟩
private theorem cut3 : borders leftBook 3 = true := by decide +kernel
private def m3a22 := Plan.absorb
private theorem vm3a22 : probe leftBook 3 m3a22 [false,false] = true := by decide +kernel
private def m3a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm3a3222222 : probe leftBook 3 m3a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m3a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm3a322223 : probe leftBook 3 m3a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m3a3223 := Plan.free
private theorem vm3a3223 : probe leftBook 3 m3a3223 [true,false,false,true] = true := by decide +kernel
private def m3a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm3a332222 : probe leftBook 3 m3a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m3a33223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm3a33223 : probe leftBook 3 m3a33223 [true,true,false,false,true] = true := by
      decide +kernel
private def m3a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm3a33322 : probe leftBook 3 m3a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m3a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm3a333322 : probe leftBook 3 m3a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m3a3333322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm3a3333322 : probe leftBook 3 m3a3333322 [true,true,true,true,true,false,false] = true :=
    by decide +kernel
private def m3a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm3a333333 : probe leftBook 3 m3a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost3 : ∃ pl, probe leftBook 3 pl [] = true :=
  ⟨(Plan.split m3a22 (Plan.split (Plan.split (Plan.split m3a3222222 m3a322223) m3a3223) (Plan.split
      (Plan.split m3a332222 m3a33223) (Plan.split m3a33322 (Plan.split m3a333322 (Plan.split
      m3a3333322 m3a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm3a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm3a3222222⟩,vm3a322223⟩)⟩,vm3a3223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm3a332222⟩,vm3a33223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm3a33322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm3a333322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm3a3333322⟩,vm3a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit3 : Covers (portion leftBook) 3 1 := coversOne ⟨cut3,cost3⟩
private theorem cut4 : borders leftBook 4 = true := by decide +kernel
private def m4a2222 := Plan.free
private theorem vm4a2222 : probe leftBook 4 m4a2222 [false,false,false,false] = true := by decide +kernel
private def m4a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm4a22322 : probe leftBook 4 m4a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m4a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm4a223322 : probe leftBook 4 m4a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m4a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm4a2233322 : probe leftBook 4 m4a2233322 [false,false,true,true,true,false,false] = true :=
    by decide +kernel
private def m4a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm4a223333 : probe leftBook 4 m4a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m4a32222 := (Plan.check 3)
private theorem vm4a32222 : probe leftBook 4 m4a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m4a32232222 := (Plan.check 6)
private theorem vm4a32232222 : probe leftBook 4 m4a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m4a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm4a3223223 : probe leftBook 4 m4a3223223 [true,false,false,true,false,false,true] = true :=
    by decide +kernel
private def m4a3223322 := (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10) (Plan.check
    10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
private theorem vm4a3223322 : probe leftBook 4 m4a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m4a322333 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm4a322333 : probe leftBook 4 m4a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m4a33 := Plan.absorb
private theorem vm4a33 : probe leftBook 4 m4a33 [true,true] = true := by decide +kernel
private theorem cost4 : ∃ pl, probe leftBook 4 pl [] = true :=
  ⟨(Plan.split (Plan.split m4a2222 (Plan.split m4a22322 (Plan.split m4a223322 (Plan.split m4a2233322
      m4a223333)))) (Plan.split (Plan.split m4a32222 (Plan.split (Plan.split m4a32232222 m4a3223223)
      (Plan.split m4a3223322 m4a322333))) m4a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm4a2222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm4a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm4a223322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm4a2233322⟩,vm4a223333⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm4a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm4a32232222⟩,vm4a3223223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm4a3223322⟩,vm4a322333⟩)⟩)⟩)⟩,vm4a33⟩)⟩)⟩
private theorem unit4 : Covers (portion leftBook) 4 1 := coversOne ⟨cut4,cost4⟩
private theorem cut5 : borders leftBook 5 = true := by decide +kernel
private def m5a22 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 10))))))))))
private theorem vm5a22 : probe leftBook 5 m5a22 [false,false] = true := by decide +kernel
private def m5a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm5a32222 : probe leftBook 5 m5a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m5a322322 := (Plan.check 4)
private theorem vm5a322322 : probe leftBook 5 m5a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m5a3223322 := (Plan.check 5)
private theorem vm5a3223322 : probe leftBook 5 m5a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m5a32233322 := (Plan.check 6)
private theorem vm5a32233322 : probe leftBook 5 m5a32233322 [true,false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m5a3223333 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11))))))
private theorem vm5a3223333 : probe leftBook 5 m5a3223333 [true,false,false,true,true,true,true] = true :=
    by decide +kernel
private def m5a33 := Plan.absorb
private theorem vm5a33 : probe leftBook 5 m5a33 [true,true] = true := by decide +kernel
private theorem cost5 : ∃ pl, probe leftBook 5 pl [] = true :=
  ⟨(Plan.split m5a22 (Plan.split (Plan.split m5a32222 (Plan.split m5a322322 (Plan.split m5a3223322
      (Plan.split m5a32233322 m5a3223333)))) m5a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm5a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm5a32222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm5a322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm5a3223322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm5a32233322⟩,vm5a3223333⟩)⟩)⟩)⟩)⟩,vm5a33⟩)⟩)⟩
private theorem unit5 : Covers (portion leftBook) 5 1 := coversOne ⟨cut5,cost5⟩
private theorem cut6 : borders leftBook 6 = true := by decide +kernel
private def m6a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm6a222222 : probe leftBook 6 m6a222222 [false,false,false,false,false,false] = true := by
      decide +kernel
private def m6a22223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm6a22223 : probe leftBook 6 m6a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m6a223 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split (Plan.split (Plan.split
    (Plan.split (Plan.check 11) Plan.free) Plan.free) Plan.free) (Plan.split (Plan.split (Plan.split
    (Plan.check 10) Plan.free) Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 11)
    (Plan.check 11)) Plan.free) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split
    Plan.free (Plan.split Plan.free (Plan.check 10)))))))))
private theorem vm6a223 : probe leftBook 6 m6a223 [false,false,true] = true := by decide +kernel
private def m6a32222 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9)) (Plan.check 7)) (Plan.check 5))
private theorem vm6a32222 : probe leftBook 6 m6a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m6a322322 := (Plan.check 4)
private theorem vm6a322322 : probe leftBook 6 m6a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m6a3223322 := (Plan.check 5)
private theorem vm6a3223322 : probe leftBook 6 m6a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m6a322333 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm6a322333 : probe leftBook 6 m6a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m6a33 := Plan.absorb
private theorem vm6a33 : probe leftBook 6 m6a33 [true,true] = true := by decide +kernel
private theorem cost6 : ∃ pl, probe leftBook 6 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m6a222222 m6a22223) m6a223) (Plan.split (Plan.split m6a32222
      (Plan.split m6a322322 (Plan.split m6a3223322 m6a322333))) m6a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm6a222222⟩,vm6a22223⟩)⟩,vm6a223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm6a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm6a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm6a3223322⟩,
      vm6a322333⟩)⟩)⟩)⟩,vm6a33⟩)⟩)⟩
private theorem unit6 : Covers (portion leftBook) 6 1 := coversOne ⟨cut6,cost6⟩
private theorem cut7 : borders leftBook 7 = true := by decide +kernel
private def m7a22 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check
    10)) Plan.free) Plan.free) Plan.free) (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    Plan.free (Plan.split Plan.free (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split
    (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))))))))
private theorem vm7a22 : probe leftBook 7 m7a22 [false,false] = true := by decide +kernel
private def m7a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm7a3222222 : probe leftBook 7 m7a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m7a322223 := (Plan.check 5)
private theorem vm7a322223 : probe leftBook 7 m7a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m7a322322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm7a322322 : probe leftBook 7 m7a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m7a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm7a3223322 : probe leftBook 7 m7a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m7a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm7a32233322 : probe leftBook 7 m7a32233322 [true,false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m7a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm7a3223333 : probe leftBook 7 m7a3223333 [true,false,false,true,true,true,true] = true :=
    by decide +kernel
private def m7a33 := Plan.absorb
private theorem vm7a33 : probe leftBook 7 m7a33 [true,true] = true := by decide +kernel
private theorem cost7 : ∃ pl, probe leftBook 7 pl [] = true :=
  ⟨(Plan.split m7a22 (Plan.split (Plan.split (Plan.split m7a3222222 m7a322223) (Plan.split m7a322322
      (Plan.split m7a3223322 (Plan.split m7a32233322 m7a3223333)))) m7a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm7a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm7a3222222⟩,vm7a322223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm7a322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm7a3223322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm7a32233322⟩,vm7a3223333⟩)⟩)⟩)⟩)⟩,vm7a33⟩)⟩)⟩
private theorem unit7 : Covers (portion leftBook) 7 1 := coversOne ⟨cut7,cost7⟩
private theorem cut8 : borders leftBook 8 = true := by decide +kernel
private def m8a22222222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm8a22222222 : probe leftBook 8 m8a22222222 [false,false,false,false,false,false,false,
    false] = true := by decide +kernel
private def m8a2222223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm8a2222223 : probe leftBook 8 m8a2222223 [false,false,false,false,false,false,true] =
    true := by decide +kernel
private def m8a2222322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9))))
private theorem vm8a2222322 : probe leftBook 8 m8a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m8a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm8a22223322 : probe leftBook 8 m8a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m8a2222333 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm8a2222333 : probe leftBook 8 m8a2222333 [false,false,false,false,true,true,true] = true :=
    by decide +kernel
private def m8a22322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    Plan.free) (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.check 9)))) Plan.free)
private theorem vm8a22322 : probe leftBook 8 m8a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m8a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm8a22332222 : probe leftBook 8 m8a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m8a223322322 := (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.split (Plan.check 10)
    (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm8a223322322 : probe leftBook 8 m8a223322322 [false,false,true,true,false,false,true,false,
    false] = true := by decide +kernel
private def m8a22332233 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm8a22332233 : probe leftBook 8 m8a22332233 [false,false,true,true,false,false,true,true] =
    true := by decide +kernel
private def m8a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm8a2233322 : probe leftBook 8 m8a2233322 [false,false,true,true,true,false,false] = true :=
    by decide +kernel
private def m8a22333322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm8a22333322 : probe leftBook 8 m8a22333322 [false,false,true,true,true,true,false,false] =
    true := by decide +kernel
private def m8a2233333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm8a2233333 : probe leftBook 8 m8a2233333 [false,false,true,true,true,true,true] = true :=
    by decide +kernel
private def m8a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm8a32222 : probe leftBook 8 m8a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m8a322322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm8a322322 : probe leftBook 8 m8a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m8a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm8a3223322 : probe leftBook 8 m8a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m8a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm8a322333 : probe leftBook 8 m8a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m8a33 := Plan.absorb
private theorem vm8a33 : probe leftBook 8 m8a33 [true,true] = true := by decide +kernel
private theorem cost8 : ∃ pl, probe leftBook 8 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split (Plan.split m8a22222222 m8a2222223) (Plan.split m8a2222322
      (Plan.split m8a22223322 m8a2222333))) (Plan.split m8a22322 (Plan.split (Plan.split m8a22332222
      (Plan.split m8a223322322 m8a22332233)) (Plan.split m8a2233322 (Plan.split m8a22333322
      m8a2233333))))) (Plan.split (Plan.split m8a32222 (Plan.split m8a322322 (Plan.split m8a3223322
      m8a322333))) m8a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm8a22222222⟩,vm8a2222223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm8a2222322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a22223322⟩,
      vm8a2222333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a22332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a223322322⟩,vm8a22332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a2233322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a22333322⟩,vm8a2233333⟩)⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm8a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm8a3223322⟩,vm8a322333⟩)⟩)⟩)⟩,
      vm8a33⟩)⟩)⟩
private theorem unit8 : Covers (portion leftBook) 8 1 := coversOne ⟨cut8,cost8⟩
private theorem cut9 : borders leftBook 9 = true := by decide +kernel
private def m9a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm9a222222 : probe leftBook 9 m9a222222 [false,false,false,false,false,false] = true := by
      decide +kernel
private def m9a22223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm9a22223 : probe leftBook 9 m9a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m9a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.check 7))
    Plan.free)
private theorem vm9a22322 : probe leftBook 9 m9a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m9a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm9a22332222 : probe leftBook 9 m9a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m9a2233223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.check 8)))
private theorem vm9a2233223 : probe leftBook 9 m9a2233223 [false,false,true,true,false,false,true] = true :=
    by decide +kernel
private def m9a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm9a2233322 : probe leftBook 9 m9a2233322 [false,false,true,true,true,false,false] = true :=
    by decide +kernel
private def m9a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm9a223333 : probe leftBook 9 m9a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m9a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11))))))
private theorem vm9a3222222 : probe leftBook 9 m9a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m9a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm9a322223 : probe leftBook 9 m9a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m9a322322 := (Plan.check 4)
private theorem vm9a322322 : probe leftBook 9 m9a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m9a3223322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm9a3223322 : probe leftBook 9 m9a3223322 [true,false,false,true,true,false,false] = true :=
    by decide +kernel
private def m9a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm9a322333 : probe leftBook 9 m9a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m9a33 := Plan.absorb
private theorem vm9a33 : probe leftBook 9 m9a33 [true,true] = true := by decide +kernel
private theorem cost9 : ∃ pl, probe leftBook 9 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m9a222222 m9a22223) (Plan.split m9a22322 (Plan.split
      (Plan.split m9a22332222 m9a2233223) (Plan.split m9a2233322 m9a223333)))) (Plan.split
      (Plan.split (Plan.split m9a3222222 m9a322223) (Plan.split m9a322322 (Plan.split m9a3223322
      m9a322333))) m9a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm9a222222⟩,vm9a22223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm9a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm9a22332222⟩,vm9a2233223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm9a2233322⟩,vm9a223333⟩)⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm9a3222222⟩,vm9a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm9a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm9a3223322⟩,
      vm9a322333⟩)⟩)⟩)⟩,vm9a33⟩)⟩)⟩
private theorem unit9 : Covers (portion leftBook) 9 1 := coversOne ⟨cut9,cost9⟩
private theorem cut10 : borders leftBook 10 = true := by decide +kernel
private def m10a22 := Plan.absorb
private theorem vm10a22 : probe leftBook 10 m10a22 [false,false] = true := by decide +kernel
private def m10a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm10a32222 : probe leftBook 10 m10a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m10a322322 := (Plan.check 4)
private theorem vm10a322322 : probe leftBook 10 m10a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m10a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm10a3223322 : probe leftBook 10 m10a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m10a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm10a322333 : probe leftBook 10 m10a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m10a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm10a332222 : probe leftBook 10 m10a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m10a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm10a3322322 : probe leftBook 10 m10a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m10a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm10a332233 : probe leftBook 10 m10a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m10a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
    (Plan.check 5))
private theorem vm10a33322 : probe leftBook 10 m10a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m10a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm10a333322 : probe leftBook 10 m10a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m10a3333322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.check 7))
private theorem vm10a3333322 : probe leftBook 10 m10a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m10a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm10a333333 : probe leftBook 10 m10a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost10 : ∃ pl, probe leftBook 10 pl [] = true :=
  ⟨(Plan.split m10a22 (Plan.split (Plan.split m10a32222 (Plan.split m10a322322 (Plan.split
      m10a3223322 m10a322333))) (Plan.split (Plan.split m10a332222 (Plan.split m10a3322322
      m10a332233)) (Plan.split m10a33322 (Plan.split m10a333322 (Plan.split m10a3333322
      m10a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm10a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a3223322⟩,
      vm10a322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a3322322⟩,vm10a332233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a33322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a333322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm10a3333322⟩,vm10a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit10 : Covers (portion leftBook) 10 1 := coversOne ⟨cut10,cost10⟩
private theorem cut11 : borders leftBook 11 = true := by decide +kernel
private def m11a22 := Plan.absorb
private theorem vm11a22 : probe leftBook 11 m11a22 [false,false] = true := by decide +kernel
private def m11a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))) Plan.free)
private theorem vm11a322 : probe leftBook 11 m11a322 [true,false,false] = true := by decide +kernel
private def m11a33222222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm11a33222222 : probe leftBook 11 m11a33222222 [true,true,false,false,false,false,false,
    false] = true := by decide +kernel
private def m11a3322223 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.check 8)))
private theorem vm11a3322223 : probe leftBook 11 m11a3322223 [true,true,false,false,false,false,true] =
    true := by decide +kernel
private def m11a3322322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split
    (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9))))
private theorem vm11a3322322 : probe leftBook 11 m11a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m11a33223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm11a33223322 : probe leftBook 11 m11a33223322 [true,true,false,false,true,true,false,
    false] = true := by decide +kernel
private def m11a3322333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm11a3322333 : probe leftBook 11 m11a3322333 [true,true,false,false,true,true,true] =
    true := by decide +kernel
private def m11a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm11a33322 : probe leftBook 11 m11a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m11a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm11a333322 : probe leftBook 11 m11a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m11a3333322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm11a3333322 : probe leftBook 11 m11a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m11a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm11a333333 : probe leftBook 11 m11a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost11 : ∃ pl, probe leftBook 11 pl [] = true :=
  ⟨(Plan.split m11a22 (Plan.split m11a322 (Plan.split (Plan.split (Plan.split m11a33222222
      m11a3322223) (Plan.split m11a3322322 (Plan.split m11a33223322 m11a3322333))) (Plan.split
      m11a33322 (Plan.split m11a333322 (Plan.split m11a3333322 m11a333333)))))),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a33222222⟩,vm11a3322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a3322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a33223322⟩,vm11a3322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm11a333322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm11a3333322⟩,
      vm11a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit11 : Covers (portion leftBook) 11 1 := coversOne ⟨cut11,cost11⟩
private theorem cut12 : borders leftBook 12 = true := by decide +kernel
private def m12a := Plan.free
private theorem vm12a : probe leftBook 12 m12a [] = true := by decide +kernel
private theorem cost12 : ∃ pl, probe leftBook 12 pl [] = true :=
  ⟨m12a,vm12a⟩
private theorem unit12 : Covers (portion leftBook) 12 1 := coversOne ⟨cut12,cost12⟩
private theorem cut13 : borders leftBook 13 = true := by decide +kernel
private def m13a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm13a222222 : probe leftBook 13 m13a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m13a2222322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm13a2222322 : probe leftBook 13 m13a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m13a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm13a222233 : probe leftBook 13 m13a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m13a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
    (Plan.split Plan.free (Plan.split (Plan.check 7) (Plan.split Plan.free (Plan.split (Plan.split
    Plan.free (Plan.check 11)) (Plan.check 9))))))
private theorem vm13a22322 : probe leftBook 13 m13a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m13a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm13a223322 : probe leftBook 13 m13a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m13a2233322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm13a2233322 : probe leftBook 13 m13a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m13a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm13a223333 : probe leftBook 13 m13a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m13a3 := (Plan.split Plan.absorb Plan.absorb)
private theorem vm13a3 : probe leftBook 13 m13a3 [true] = true := by decide +kernel
private theorem cost13 : ∃ pl, probe leftBook 13 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m13a222222 (Plan.split m13a2222322 m13a222233)) (Plan.split
      m13a22322 (Plan.split m13a223322 (Plan.split m13a2233322 m13a223333)))) m13a3),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm13a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm13a2222322⟩,
      vm13a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm13a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm13a223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm13a2233322⟩,vm13a223333⟩)⟩)⟩)⟩)⟩,
      vm13a3⟩)⟩
private theorem unit13 : Covers (portion leftBook) 13 1 := coversOne ⟨cut13,cost13⟩
private theorem cut14 : borders leftBook 14 = true := by decide +kernel
private def m14a22 := Plan.absorb
private theorem vm14a22 : probe leftBook 14 m14a22 [false,false] = true := by decide +kernel
private def m14a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    Plan.free) (Plan.split Plan.free (Plan.split (Plan.split Plan.free (Plan.check 9)) (Plan.split
    Plan.free (Plan.split (Plan.split Plan.free (Plan.check 11)) (Plan.check 9)))))) Plan.free)
private theorem vm14a322 : probe leftBook 14 m14a322 [true,false,false] = true := by decide +kernel
private def m14a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm14a332222 : probe leftBook 14 m14a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m14a3322322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm14a3322322 : probe leftBook 14 m14a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m14a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm14a332233 : probe leftBook 14 m14a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m14a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm14a33322 : probe leftBook 14 m14a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m14a33332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm14a33332222 : probe leftBook 14 m14a33332222 [true,true,true,true,false,false,false,
    false] = true := by decide +kernel
private def m14a3333223 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9)
    (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm14a3333223 : probe leftBook 14 m14a3333223 [true,true,true,true,false,false,true] =
    true := by decide +kernel
private def m14a3333322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm14a3333322 : probe leftBook 14 m14a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m14a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm14a333333 : probe leftBook 14 m14a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost14 : ∃ pl, probe leftBook 14 pl [] = true :=
  ⟨(Plan.split m14a22 (Plan.split m14a322 (Plan.split (Plan.split m14a332222 (Plan.split m14a3322322
      m14a332233)) (Plan.split m14a33322 (Plan.split (Plan.split m14a33332222 m14a3333223)
      (Plan.split m14a3333322 m14a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm14a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm14a322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm14a332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm14a3322322⟩,vm14a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm14a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm14a33332222⟩,vm14a3333223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm14a3333322⟩,
      vm14a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit14 : Covers (portion leftBook) 14 1 := coversOne ⟨cut14,cost14⟩
private theorem cut15 : borders leftBook 15 = true := by decide +kernel
private def m15a := (Plan.split Plan.absorb Plan.free)
private theorem vm15a : probe leftBook 15 m15a [] = true := by decide +kernel
private theorem cost15 : ∃ pl, probe leftBook 15 pl [] = true :=
  ⟨m15a,vm15a⟩
private theorem unit15 : Covers (portion leftBook) 15 1 := coversOne ⟨cut15,cost15⟩
private theorem cut16 : borders leftBook 16 = true := by decide +kernel
private def m16a22 := Plan.absorb
private theorem vm16a22 : probe leftBook 16 m16a22 [false,false] = true := by decide +kernel
private def m16a322 := Plan.free
private theorem vm16a322 : probe leftBook 16 m16a322 [true,false,false] = true := by decide +kernel
private def m16a3322 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split (Plan.check 10) (Plan.check
    10)) (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.check 10))))))))
private theorem vm16a3322 : probe leftBook 16 m16a3322 [true,true,false,false] = true := by decide +kernel
private def m16a333 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) Plan.free) Plan.free)
    Plan.free) (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    Plan.free) Plan.free) Plan.free))
private theorem vm16a333 : probe leftBook 16 m16a333 [true,true,true] = true := by decide +kernel
private theorem cost16 : ∃ pl, probe leftBook 16 pl [] = true :=
  ⟨(Plan.split m16a22 (Plan.split m16a322 (Plan.split m16a3322 m16a333))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm16a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm16a322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm16a3322⟩,
      vm16a333⟩)⟩)⟩)⟩
private theorem unit16 : Covers (portion leftBook) 16 1 := coversOne ⟨cut16,cost16⟩
private theorem cut17 : borders leftBook 17 = true := by decide +kernel
private def m17a22 := Plan.free
private theorem vm17a22 : probe leftBook 17 m17a22 [false,false] = true := by decide +kernel
private def m17a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm17a3222222 : probe leftBook 17 m17a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m17a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm17a322223 : probe leftBook 17 m17a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m17a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm17a32232222 : probe leftBook 17 m17a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m17a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm17a3223223 : probe leftBook 17 m17a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m17a322332222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm17a322332222 : probe leftBook 17 m17a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m17a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm17a32233223 : probe leftBook 17 m17a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m17a322333 := (Plan.check 5)
private theorem vm17a322333 : probe leftBook 17 m17a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m17a33 := Plan.absorb
private theorem vm17a33 : probe leftBook 17 m17a33 [true,true] = true := by decide +kernel
private theorem cost17 : ∃ pl, probe leftBook 17 pl [] = true :=
  ⟨(Plan.split m17a22 (Plan.split (Plan.split (Plan.split m17a3222222 m17a322223) (Plan.split
      (Plan.split m17a32232222 m17a3223223) (Plan.split (Plan.split m17a322332222 m17a32233223)
      m17a322333))) m17a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm17a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm17a3222222⟩,vm17a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm17a32232222⟩,vm17a3223223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm17a322332222⟩,vm17a32233223⟩)⟩,vm17a322333⟩)⟩)⟩)⟩,
      vm17a33⟩)⟩)⟩
private theorem unit17 : Covers (portion leftBook) 17 1 := coversOne ⟨cut17,cost17⟩
private theorem cut18 : borders leftBook 18 = true := by decide +kernel
private def m18a := Plan.free
private theorem vm18a : probe leftBook 18 m18a [] = true := by decide +kernel
private theorem cost18 : ∃ pl, probe leftBook 18 pl [] = true :=
  ⟨m18a,vm18a⟩
private theorem unit18 : Covers (portion leftBook) 18 1 := coversOne ⟨cut18,cost18⟩
private theorem cut19 : borders leftBook 19 = true := by decide +kernel
private def m19a22 := Plan.absorb
private theorem vm19a22 : probe leftBook 19 m19a22 [false,false] = true := by decide +kernel
private def m19a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))) Plan.free)
private theorem vm19a322 : probe leftBook 19 m19a322 [true,false,false] = true := by decide +kernel
private def m19a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm19a332222 : probe leftBook 19 m19a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m19a3322322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split
    (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9))))
private theorem vm19a3322322 : probe leftBook 19 m19a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m19a33223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm19a33223322 : probe leftBook 19 m19a33223322 [true,true,false,false,true,true,false,
    false] = true := by decide +kernel
private def m19a3322333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm19a3322333 : probe leftBook 19 m19a3322333 [true,true,false,false,true,true,true] =
    true := by decide +kernel
private def m19a333 := Plan.free
private theorem vm19a333 : probe leftBook 19 m19a333 [true,true,true] = true := by decide +kernel
private theorem cost19 : ∃ pl, probe leftBook 19 pl [] = true :=
  ⟨(Plan.split m19a22 (Plan.split m19a322 (Plan.split (Plan.split m19a332222 (Plan.split m19a3322322
      (Plan.split m19a33223322 m19a3322333))) m19a333))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm19a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm19a322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm19a332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm19a3322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm19a33223322⟩,vm19a3322333⟩)⟩)⟩)⟩,
      vm19a333⟩)⟩)⟩)⟩
private theorem unit19 : Covers (portion leftBook) 19 1 := coversOne ⟨cut19,cost19⟩
private theorem cut20 : borders leftBook 20 = true := by decide +kernel
private def m20a22 := (Plan.split (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.check 10)))))))) Plan.free)
private theorem vm20a22 : probe leftBook 20 m20a22 [false,false] = true := by decide +kernel
private def m20a3222222 := (Plan.check 5)
private theorem vm20a3222222 : probe leftBook 20 m20a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m20a32222322 := (Plan.check 6)
private theorem vm20a32222322 : probe leftBook 20 m20a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m20a322223322 := (Plan.check 7)
private theorem vm20a322223322 : probe leftBook 20 m20a322223322 [true,false,false,false,false,true,true,
    false,false] = true := by decide +kernel
private def m20a32222333 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm20a32222333 : probe leftBook 20 m20a32222333 [true,false,false,false,false,true,true,
    true] = true := by decide +kernel
private def m20a32232222 := (Plan.check 6)
private theorem vm20a32232222 : probe leftBook 20 m20a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m20a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm20a3223223 : probe leftBook 20 m20a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m20a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm20a32233 : probe leftBook 20 m20a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m20a33 := Plan.absorb
private theorem vm20a33 : probe leftBook 20 m20a33 [true,true] = true := by decide +kernel
private theorem cost20 : ∃ pl, probe leftBook 20 pl [] = true :=
  ⟨(Plan.split m20a22 (Plan.split (Plan.split (Plan.split m20a3222222 (Plan.split m20a32222322
      (Plan.split m20a322223322 m20a32222333))) (Plan.split (Plan.split m20a32232222 m20a3223223)
      m20a32233)) m20a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm20a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm20a3222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm20a32222322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm20a322223322⟩,vm20a32222333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm20a32232222⟩,vm20a3223223⟩)⟩,vm20a32233⟩)⟩)⟩,vm20a33⟩)⟩)⟩
private theorem unit20 : Covers (portion leftBook) 20 1 := coversOne ⟨cut20,cost20⟩
private theorem cut21 : borders leftBook 21 = true := by decide +kernel
private def m21a222222 := Plan.free
private theorem vm21a222222 : probe leftBook 21 m21a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m21a2222322 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm21a2222322 : probe leftBook 21 m21a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m21a22223322 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    10))))
private theorem vm21a22223322 : probe leftBook 21 m21a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m21a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 10)))))
private theorem vm21a2222333 : probe leftBook 21 m21a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m21a223 := Plan.free
private theorem vm21a223 : probe leftBook 21 m21a223 [false,false,true] = true := by decide +kernel
private def m21a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm21a3222222 : probe leftBook 21 m21a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m21a322223 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm21a322223 : probe leftBook 21 m21a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m21a322322 := (Plan.check 4)
private theorem vm21a322322 : probe leftBook 21 m21a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m21a3223322 := (Plan.check 5)
private theorem vm21a3223322 : probe leftBook 21 m21a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m21a322333 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm21a322333 : probe leftBook 21 m21a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m21a33 := Plan.absorb
private theorem vm21a33 : probe leftBook 21 m21a33 [true,true] = true := by decide +kernel
private theorem cost21 : ∃ pl, probe leftBook 21 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m21a222222 (Plan.split m21a2222322 (Plan.split m21a22223322
      m21a2222333))) m21a223) (Plan.split (Plan.split (Plan.split m21a3222222 m21a322223)
      (Plan.split m21a322322 (Plan.split m21a3223322 m21a322333))) m21a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm21a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm21a2222322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm21a22223322⟩,vm21a2222333⟩)⟩)⟩)⟩,
      vm21a223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm21a3222222⟩,vm21a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm21a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm21a3223322⟩,
      vm21a322333⟩)⟩)⟩)⟩,vm21a33⟩)⟩)⟩
private theorem unit21 : Covers (portion leftBook) 21 1 := coversOne ⟨cut21,cost21⟩
private theorem cut22 : borders leftBook 22 = true := by decide +kernel
private def m22a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 10))))))
private theorem vm22a222222 : probe leftBook 22 m22a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m22a22223 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split (Plan.check 8) (Plan.check 8)))))
private theorem vm22a22223 : probe leftBook 22 m22a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m22a223 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.check 8)))))))
private theorem vm22a223 : probe leftBook 22 m22a223 [false,false,true] = true := by decide +kernel
private def m22a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm22a3222222 : probe leftBook 22 m22a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m22a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm22a322223 : probe leftBook 22 m22a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m22a322322 := (Plan.check 4)
private theorem vm22a322322 : probe leftBook 22 m22a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m22a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm22a3223322 : probe leftBook 22 m22a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m22a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm22a32233322 : probe leftBook 22 m22a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m22a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm22a3223333 : probe leftBook 22 m22a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m22a33 := Plan.absorb
private theorem vm22a33 : probe leftBook 22 m22a33 [true,true] = true := by decide +kernel
private theorem cost22 : ∃ pl, probe leftBook 22 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m22a222222 m22a22223) m22a223) (Plan.split (Plan.split
      (Plan.split m22a3222222 m22a322223) (Plan.split m22a322322 (Plan.split m22a3223322 (Plan.split
      m22a32233322 m22a3223333)))) m22a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm22a222222⟩,vm22a22223⟩)⟩,vm22a223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm22a3222222⟩,vm22a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm22a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm22a3223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm22a32233322⟩,vm22a3223333⟩)⟩)⟩)⟩)⟩,
      vm22a33⟩)⟩)⟩
private theorem unit22 : Covers (portion leftBook) 22 1 := coversOne ⟨cut22,cost22⟩
private theorem cut23 : borders leftBook 23 = true := by decide +kernel
private def m23a22222222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm23a22222222 : probe leftBook 23 m23a22222222 [false,false,false,false,false,false,false,
    false] = true := by decide +kernel
private def m23a2222223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm23a2222223 : probe leftBook 23 m23a2222223 [false,false,false,false,false,false,true] =
    true := by decide +kernel
private def m23a2222322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11)
    (Plan.check 11)) (Plan.check 9))))
private theorem vm23a2222322 : probe leftBook 23 m23a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m23a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm23a22223322 : probe leftBook 23 m23a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m23a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm23a2222333 : probe leftBook 23 m23a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m23a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split
    (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9)))) Plan.free)
private theorem vm23a22322 : probe leftBook 23 m23a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m23a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm23a22332222 : probe leftBook 23 m23a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m23a223322322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm23a223322322 : probe leftBook 23 m23a223322322 [false,false,true,true,false,false,true,
    false,false] = true := by decide +kernel
private def m23a22332233 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm23a22332233 : probe leftBook 23 m23a22332233 [false,false,true,true,false,false,true,
    true] = true := by decide +kernel
private def m23a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm23a2233322 : probe leftBook 23 m23a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m23a22333322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm23a22333322 : probe leftBook 23 m23a22333322 [false,false,true,true,true,true,false,
    false] = true := by decide +kernel
private def m23a2233333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm23a2233333 : probe leftBook 23 m23a2233333 [false,false,true,true,true,true,true] =
    true := by decide +kernel
private def m23a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm23a3222222 : probe leftBook 23 m23a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m23a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm23a322223 : probe leftBook 23 m23a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m23a322322 := (Plan.check 4)
private theorem vm23a322322 : probe leftBook 23 m23a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m23a32233 := (Plan.split (Plan.check 5) (Plan.split (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    (Plan.check 7))))
private theorem vm23a32233 : probe leftBook 23 m23a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m23a33 := Plan.absorb
private theorem vm23a33 : probe leftBook 23 m23a33 [true,true] = true := by decide +kernel
private theorem cost23 : ∃ pl, probe leftBook 23 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split (Plan.split m23a22222222 m23a2222223) (Plan.split m23a2222322
      (Plan.split m23a22223322 m23a2222333))) (Plan.split m23a22322 (Plan.split (Plan.split
      m23a22332222 (Plan.split m23a223322322 m23a22332233)) (Plan.split m23a2233322 (Plan.split
      m23a22333322 m23a2233333))))) (Plan.split (Plan.split (Plan.split m23a3222222 m23a322223)
      (Plan.split m23a322322 m23a32233)) m23a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a22222222⟩,vm23a2222223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a2222322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a22223322⟩,vm23a2222333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a22332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a223322322⟩,vm23a22332233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a2233322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a22333322⟩,
      vm23a2233333⟩)⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a3222222⟩,vm23a322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm23a322322⟩,vm23a32233⟩)⟩)⟩,vm23a33⟩)⟩)⟩
private theorem unit23 : Covers (portion leftBook) 23 1 := coversOne ⟨cut23,cost23⟩
private theorem cut24 : borders leftBook 24 = true := by decide +kernel
private def m24a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm24a222222 : probe leftBook 24 m24a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m24a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.check 7))
private theorem vm24a2222322 : probe leftBook 24 m24a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m24a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm24a222233 : probe leftBook 24 m24a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m24a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm24a22322 : probe leftBook 24 m24a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m24a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm24a22332222 : probe leftBook 24 m24a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m24a2233223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm24a2233223 : probe leftBook 24 m24a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m24a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm24a2233322 : probe leftBook 24 m24a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m24a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm24a223333 : probe leftBook 24 m24a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m24a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11))))))
private theorem vm24a3222222 : probe leftBook 24 m24a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m24a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm24a322223 : probe leftBook 24 m24a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m24a322322 := (Plan.check 4)
private theorem vm24a322322 : probe leftBook 24 m24a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m24a3223322 := (Plan.check 5)
private theorem vm24a3223322 : probe leftBook 24 m24a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m24a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm24a32233322 : probe leftBook 24 m24a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m24a322333322 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm24a322333322 : probe leftBook 24 m24a322333322 [true,false,false,true,true,true,true,
    false,false] = true := by decide +kernel
private def m24a32233333 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check
    9) (Plan.check 9)))
private theorem vm24a32233333 : probe leftBook 24 m24a32233333 [true,false,false,true,true,true,true,true] =
    true := by decide +kernel
private def m24a33 := Plan.absorb
private theorem vm24a33 : probe leftBook 24 m24a33 [true,true] = true := by decide +kernel
private theorem cost24 : ∃ pl, probe leftBook 24 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m24a222222 (Plan.split m24a2222322 m24a222233)) (Plan.split
      m24a22322 (Plan.split (Plan.split m24a22332222 m24a2233223) (Plan.split m24a2233322
      m24a223333)))) (Plan.split (Plan.split (Plan.split m24a3222222 m24a322223) (Plan.split
      m24a322322 (Plan.split m24a3223322 (Plan.split m24a32233322 (Plan.split m24a322333322
      m24a32233333))))) m24a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a2222322⟩,vm24a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a22332222⟩,vm24a2233223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a2233322⟩,vm24a223333⟩)⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm24a3222222⟩,vm24a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm24a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a3223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a32233322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm24a322333322⟩,
      vm24a32233333⟩)⟩)⟩)⟩)⟩)⟩,vm24a33⟩)⟩)⟩
private theorem unit24 : Covers (portion leftBook) 24 1 := coversOne ⟨cut24,cost24⟩
private theorem cut25 : borders leftBook 25 = true := by decide +kernel
private def m25a22 := Plan.absorb
private theorem vm25a22 : probe leftBook 25 m25a22 [false,false] = true := by decide +kernel
private def m25a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.check 8)) (Plan.split
    (Plan.check 7) (Plan.check 7))))
private theorem vm25a32222 : probe leftBook 25 m25a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m25a3223 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) Plan.free) (Plan.split (Plan.split (Plan.check 9) (Plan.check
    9)) (Plan.check 7)))))
private theorem vm25a3223 : probe leftBook 25 m25a3223 [true,false,false,true] = true := by decide +kernel
private def m25a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm25a332222 : probe leftBook 25 m25a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m25a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm25a3322322 : probe leftBook 25 m25a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m25a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm25a332233 : probe leftBook 25 m25a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m25a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split Plan.free (Plan.split Plan.free (Plan.check 7))))
private theorem vm25a33322 : probe leftBook 25 m25a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m25a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm25a333322 : probe leftBook 25 m25a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m25a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm25a33333 : probe leftBook 25 m25a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost25 : ∃ pl, probe leftBook 25 pl [] = true :=
  ⟨(Plan.split m25a22 (Plan.split (Plan.split m25a32222 m25a3223) (Plan.split (Plan.split m25a332222
      (Plan.split m25a3322322 m25a332233)) (Plan.split m25a33322 (Plan.split m25a333322
      m25a33333))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm25a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm25a32222⟩,vm25a3223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm25a332222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm25a3322322⟩,
      vm25a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm25a33322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm25a333322⟩,vm25a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit25 : Covers (portion leftBook) 25 1 := coversOne ⟨cut25,cost25⟩
private theorem cut26 : borders leftBook 26 = true := by decide +kernel
private def m26a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm26a222222 : probe leftBook 26 m26a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m26a2222322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm26a2222322 : probe leftBook 26 m26a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m26a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm26a22223322 : probe leftBook 26 m26a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m26a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)))
private theorem vm26a2222333 : probe leftBook 26 m26a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m26a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
    (Plan.check 5))
private theorem vm26a22322 : probe leftBook 26 m26a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m26a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm26a223322 : probe leftBook 26 m26a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m26a2233322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm26a2233322 : probe leftBook 26 m26a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m26a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm26a223333 : probe leftBook 26 m26a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m26a32222 := (Plan.check 3)
private theorem vm26a32222 : probe leftBook 26 m26a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m26a32232222 := (Plan.check 6)
private theorem vm26a32232222 : probe leftBook 26 m26a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m26a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm26a3223223 : probe leftBook 26 m26a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m26a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm26a32233 : probe leftBook 26 m26a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m26a33 := Plan.absorb
private theorem vm26a33 : probe leftBook 26 m26a33 [true,true] = true := by decide +kernel
private theorem cost26 : ∃ pl, probe leftBook 26 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m26a222222 (Plan.split m26a2222322 (Plan.split m26a22223322
      m26a2222333))) (Plan.split m26a22322 (Plan.split m26a223322 (Plan.split m26a2233322
      m26a223333)))) (Plan.split (Plan.split m26a32222 (Plan.split (Plan.split m26a32232222
      m26a3223223) m26a32233)) m26a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm26a222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm26a2222322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm26a22223322⟩,vm26a2222333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm26a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm26a223322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm26a2233322⟩,
      vm26a223333⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm26a32222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm26a32232222⟩,vm26a3223223⟩)⟩,vm26a32233⟩)⟩)⟩,vm26a33⟩)⟩)⟩
private theorem unit26 : Covers (portion leftBook) 26 1 := coversOne ⟨cut26,cost26⟩
private theorem cut27 : borders leftBook 27 = true := by decide +kernel
private def m27a := (Plan.split Plan.free (Plan.split Plan.absorb Plan.absorb))
private theorem vm27a : probe leftBook 27 m27a [] = true := by decide +kernel
private theorem cost27 : ∃ pl, probe leftBook 27 pl [] = true :=
  ⟨m27a,vm27a⟩
private theorem unit27 : Covers (portion leftBook) 27 1 := coversOne ⟨cut27,cost27⟩
private theorem cut28 : borders leftBook 28 = true := by decide +kernel
private def m28a22 := Plan.absorb
private theorem vm28a22 : probe leftBook 28 m28a22 [false,false] = true := by decide +kernel
private def m28a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.check 9)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 7))))
    Plan.free)
private theorem vm28a322 : probe leftBook 28 m28a322 [true,false,false] = true := by decide +kernel
private def m28a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm28a332222 : probe leftBook 28 m28a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m28a33223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.check 7)) (Plan.split (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check 6)))
private theorem vm28a33223 : probe leftBook 28 m28a33223 [true,true,false,false,true] = true := by
      decide +kernel
private def m28a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split
    (Plan.check 8) (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free
    (Plan.check 11)))))) Plan.free)
private theorem vm28a33322 : probe leftBook 28 m28a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m28a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm28a333322 : probe leftBook 28 m28a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m28a3333322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm28a3333322 : probe leftBook 28 m28a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m28a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm28a333333 : probe leftBook 28 m28a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost28 : ∃ pl, probe leftBook 28 pl [] = true :=
  ⟨(Plan.split m28a22 (Plan.split m28a322 (Plan.split (Plan.split m28a332222 m28a33223) (Plan.split
      m28a33322 (Plan.split m28a333322 (Plan.split m28a3333322 m28a333333)))))),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm28a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm28a322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm28a332222⟩,vm28a33223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm28a33322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm28a333322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm28a3333322⟩,vm28a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit28 : Covers (portion leftBook) 28 1 := coversOne ⟨cut28,cost28⟩
private theorem cut29 : borders leftBook 29 = true := by decide +kernel
private def m29a22 := Plan.absorb
private theorem vm29a22 : probe leftBook 29 m29a22 [false,false] = true := by decide +kernel
private def m29a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm29a32222 : probe leftBook 29 m29a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m29a3223 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free)
    Plan.free) Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split
    (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) Plan.free)
    (Plan.check 9)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 7)))))
private theorem vm29a3223 : probe leftBook 29 m29a3223 [true,false,false,true] = true := by decide +kernel
private def m29a332222 := (Plan.split (Plan.split (Plan.check 8) (Plan.check 8)) (Plan.check 6))
private theorem vm29a332222 : probe leftBook 29 m29a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m29a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm29a3322322 : probe leftBook 29 m29a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m29a33223322 := (Plan.split (Plan.check 8) (Plan.split (Plan.split (Plan.check 11) (Plan.check
    11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm29a33223322 : probe leftBook 29 m29a33223322 [true,true,false,false,true,true,false,
    false] = true := by decide +kernel
private def m29a3322333 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.check 8)))
private theorem vm29a3322333 : probe leftBook 29 m29a3322333 [true,true,false,false,true,true,true] =
    true := by decide +kernel
private def m29a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
    (Plan.split Plan.free (Plan.split (Plan.check 7) (Plan.split Plan.free (Plan.split (Plan.split
    Plan.free (Plan.check 11)) (Plan.check 9))))))
private theorem vm29a33322 : probe leftBook 29 m29a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m29a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split
    (Plan.check 9) (Plan.split (Plan.check 10) (Plan.check 10)))) (Plan.check 6))
private theorem vm29a333322 : probe leftBook 29 m29a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m29a3333322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm29a3333322 : probe leftBook 29 m29a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m29a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm29a333333 : probe leftBook 29 m29a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost29 : ∃ pl, probe leftBook 29 pl [] = true :=
  ⟨(Plan.split m29a22 (Plan.split (Plan.split m29a32222 m29a3223) (Plan.split (Plan.split m29a332222
      (Plan.split m29a3322322 (Plan.split m29a33223322 m29a3322333))) (Plan.split m29a33322
      (Plan.split m29a333322 (Plan.split m29a3333322 m29a333333)))))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a32222⟩,vm29a3223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a3322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a33223322⟩,vm29a3322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm29a333322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm29a3333322⟩,
      vm29a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit29 : Covers (portion leftBook) 29 1 := coversOne ⟨cut29,cost29⟩
private theorem cut30 : borders leftBook 30 = true := by decide +kernel
private def m30a22 := Plan.free
private theorem vm30a22 : probe leftBook 30 m30a22 [false,false] = true := by decide +kernel
private def m30a32222 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9)) (Plan.check 7)) (Plan.check 5))
private theorem vm30a32222 : probe leftBook 30 m30a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m30a32232222 := (Plan.check 6)
private theorem vm30a32232222 : probe leftBook 30 m30a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m30a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm30a3223223 : probe leftBook 30 m30a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m30a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm30a32233 : probe leftBook 30 m30a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m30a33 := Plan.absorb
private theorem vm30a33 : probe leftBook 30 m30a33 [true,true] = true := by decide +kernel
private theorem cost30 : ∃ pl, probe leftBook 30 pl [] = true :=
  ⟨(Plan.split m30a22 (Plan.split (Plan.split m30a32222 (Plan.split (Plan.split m30a32232222
      m30a3223223) m30a32233)) m30a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm30a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm30a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm30a32232222⟩,vm30a3223223⟩)⟩,
      vm30a32233⟩)⟩)⟩,vm30a33⟩)⟩)⟩
private theorem unit30 : Covers (portion leftBook) 30 1 := coversOne ⟨cut30,cost30⟩
private theorem cut31 : borders leftBook 31 = true := by decide +kernel
private def m31a22222222 := (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.check 8))
private theorem vm31a22222222 : probe leftBook 31 m31a22222222 [false,false,false,false,false,false,false,
    false] = true := by decide +kernel
private def m31a2222223 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.split (Plan.check 10)
    (Plan.check 10)))))
private theorem vm31a2222223 : probe leftBook 31 m31a2222223 [false,false,false,false,false,false,true] =
    true := by decide +kernel
private def m31a22223 := Plan.free
private theorem vm31a22223 : probe leftBook 31 m31a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m31a223 := (Plan.split (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.split Plan.free (Plan.split Plan.free (Plan.check 9)))))) (Plan.split (Plan.split
    Plan.free (Plan.split Plan.free (Plan.split Plan.free (Plan.check 8)))) Plan.free))
private theorem vm31a223 : probe leftBook 31 m31a223 [false,false,true] = true := by decide +kernel
private def m31a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm31a3222222 : probe leftBook 31 m31a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m31a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm31a32222322 : probe leftBook 31 m31a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m31a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11))))))
private theorem vm31a3222233 : probe leftBook 31 m31a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m31a3223 := (Plan.check 3)
private theorem vm31a3223 : probe leftBook 31 m31a3223 [true,false,false,true] = true := by decide +kernel
private def m31a33 := Plan.absorb
private theorem vm31a33 : probe leftBook 31 m31a33 [true,true] = true := by decide +kernel
private theorem cost31 : ∃ pl, probe leftBook 31 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split (Plan.split m31a22222222 m31a2222223) m31a22223) m31a223)
      (Plan.split (Plan.split (Plan.split m31a3222222 (Plan.split m31a32222322 m31a3222233))
      m31a3223) m31a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm31a22222222⟩,vm31a2222223⟩)⟩,vm31a22223⟩)⟩,vm31a223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm31a3222222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm31a32222322⟩,vm31a3222233⟩)⟩)⟩,
      vm31a3223⟩)⟩,vm31a33⟩)⟩)⟩
private theorem unit31 : Covers (portion leftBook) 31 1 := coversOne ⟨cut31,cost31⟩
private theorem cut32 : borders leftBook 32 = true := by decide +kernel
private def m32a := Plan.free
private theorem vm32a : probe leftBook 32 m32a [] = true := by decide +kernel
private theorem cost32 : ∃ pl, probe leftBook 32 pl [] = true :=
  ⟨m32a,vm32a⟩
private theorem unit32 : Covers (portion leftBook) 32 1 := coversOne ⟨cut32,cost32⟩
private theorem cut33 : borders leftBook 33 = true := by decide +kernel
private def m33a := Plan.free
private theorem vm33a : probe leftBook 33 m33a [] = true := by decide +kernel
private theorem cost33 : ∃ pl, probe leftBook 33 pl [] = true :=
  ⟨m33a,vm33a⟩
private theorem unit33 : Covers (portion leftBook) 33 1 := coversOne ⟨cut33,cost33⟩
private theorem cut34 : borders leftBook 34 = true := by decide +kernel
private def m34a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm34a222222 : probe leftBook 34 m34a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m34a2222322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm34a2222322 : probe leftBook 34 m34a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m34a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm34a222233 : probe leftBook 34 m34a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m34a223 := Plan.free
private theorem vm34a223 : probe leftBook 34 m34a223 [false,false,true] = true := by decide +kernel
private def m34a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm34a3222222 : probe leftBook 34 m34a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m34a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm34a32222322 : probe leftBook 34 m34a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m34a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm34a3222233 : probe leftBook 34 m34a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m34a32232222 := (Plan.check 6)
private theorem vm34a32232222 : probe leftBook 34 m34a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m34a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm34a3223223 : probe leftBook 34 m34a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m34a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm34a32233 : probe leftBook 34 m34a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m34a33 := Plan.absorb
private theorem vm34a33 : probe leftBook 34 m34a33 [true,true] = true := by decide +kernel
private theorem cost34 : ∃ pl, probe leftBook 34 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m34a222222 (Plan.split m34a2222322 m34a222233)) m34a223)
      (Plan.split (Plan.split (Plan.split m34a3222222 (Plan.split m34a32222322 m34a3222233))
      (Plan.split (Plan.split m34a32232222 m34a3223223) m34a32233)) m34a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm34a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm34a2222322⟩,
      vm34a222233⟩)⟩)⟩,vm34a223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm34a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm34a32222322⟩,vm34a3222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm34a32232222⟩,vm34a3223223⟩)⟩,vm34a32233⟩)⟩)⟩,vm34a33⟩)⟩)⟩
private theorem unit34 : Covers (portion leftBook) 34 1 := coversOne ⟨cut34,cost34⟩
private theorem cut35 : borders leftBook 35 = true := by decide +kernel
private def m35a := (Plan.split Plan.absorb (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    Plan.free (Plan.split (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.split Plan.free (Plan.split Plan.free (Plan.check 10)))))) Plan.free)))))
private theorem vm35a : probe leftBook 35 m35a [] = true := by decide +kernel
private theorem cost35 : ∃ pl, probe leftBook 35 pl [] = true :=
  ⟨m35a,vm35a⟩
private theorem unit35 : Covers (portion leftBook) 35 1 := coversOne ⟨cut35,cost35⟩
private theorem cut36 : borders leftBook 36 = true := by decide +kernel
private def m36a2222 := Plan.free
private theorem vm36a2222 : probe leftBook 36 m36a2222 [false,false,false,false] = true := by decide +kernel
private def m36a22322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free)
    (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11)))) Plan.free) Plan.free)
private theorem vm36a22322 : probe leftBook 36 m36a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m36a2233 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    Plan.free) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    10)))))) Plan.free)
private theorem vm36a2233 : probe leftBook 36 m36a2233 [false,false,true,true] = true := by decide +kernel
private def m36a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm36a3222222 : probe leftBook 36 m36a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m36a322223 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm36a322223 : probe leftBook 36 m36a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m36a32232222 := (Plan.check 6)
private theorem vm36a32232222 : probe leftBook 36 m36a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m36a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm36a3223223 : probe leftBook 36 m36a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m36a322332222 := (Plan.check 7)
private theorem vm36a322332222 : probe leftBook 36 m36a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m36a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm36a32233223 : probe leftBook 36 m36a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m36a322333 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm36a322333 : probe leftBook 36 m36a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m36a33 := Plan.absorb
private theorem vm36a33 : probe leftBook 36 m36a33 [true,true] = true := by decide +kernel
private theorem cost36 : ∃ pl, probe leftBook 36 pl [] = true :=
  ⟨(Plan.split (Plan.split m36a2222 (Plan.split m36a22322 m36a2233)) (Plan.split (Plan.split
      (Plan.split m36a3222222 m36a322223) (Plan.split (Plan.split m36a32232222 m36a3223223)
      (Plan.split (Plan.split m36a322332222 m36a32233223) m36a322333))) m36a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm36a2222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm36a22322⟩,vm36a2233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm36a3222222⟩,vm36a322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm36a32232222⟩,vm36a3223223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm36a322332222⟩,vm36a32233223⟩)⟩,
      vm36a322333⟩)⟩)⟩)⟩,vm36a33⟩)⟩)⟩
private theorem unit36 : Covers (portion leftBook) 36 1 := coversOne ⟨cut36,cost36⟩
private theorem cut37 : borders leftBook 37 = true := by decide +kernel
private def m37a2222 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free)
    Plan.free) Plan.free) (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 8))))))
private theorem vm37a2222 : probe leftBook 37 m37a2222 [false,false,false,false] = true := by decide +kernel
private def m37a22322 := Plan.free
private theorem vm37a22322 : probe leftBook 37 m37a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m37a223322 := (Plan.split Plan.free (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check
    10)) (Plan.check 8))))
private theorem vm37a223322 : probe leftBook 37 m37a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m37a22333 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free)
    (Plan.check 9)) Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.split Plan.free (Plan.split Plan.free (Plan.check 10)))) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 8)))))
private theorem vm37a22333 : probe leftBook 37 m37a22333 [false,false,true,true,true] = true := by
      decide +kernel
private def m37a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm37a3222222 : probe leftBook 37 m37a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m37a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm37a322223 : probe leftBook 37 m37a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m37a322322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split
    (Plan.check 9) (Plan.split (Plan.check 10) (Plan.check 10)))) (Plan.check 6))
private theorem vm37a322322 : probe leftBook 37 m37a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m37a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm37a3223322 : probe leftBook 37 m37a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m37a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm37a32233322 : probe leftBook 37 m37a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m37a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm37a3223333 : probe leftBook 37 m37a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m37a33 := Plan.absorb
private theorem vm37a33 : probe leftBook 37 m37a33 [true,true] = true := by decide +kernel
private theorem cost37 : ∃ pl, probe leftBook 37 pl [] = true :=
  ⟨(Plan.split (Plan.split m37a2222 (Plan.split m37a22322 (Plan.split m37a223322 m37a22333)))
      (Plan.split (Plan.split (Plan.split m37a3222222 m37a322223) (Plan.split m37a322322 (Plan.split
      m37a3223322 (Plan.split m37a32233322 m37a3223333)))) m37a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm37a2222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm37a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm37a223322⟩,vm37a22333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm37a3222222⟩,vm37a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm37a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm37a3223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm37a32233322⟩,vm37a3223333⟩)⟩)⟩)⟩)⟩,
      vm37a33⟩)⟩)⟩
private theorem unit37 : Covers (portion leftBook) 37 1 := coversOne ⟨cut37,cost37⟩
private theorem cut38 : borders leftBook 38 = true := by decide +kernel
private def m38a22222222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm38a22222222 : probe leftBook 38 m38a22222222 [false,false,false,false,false,false,false,
    false] = true := by decide +kernel
private def m38a2222223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm38a2222223 : probe leftBook 38 m38a2222223 [false,false,false,false,false,false,true] =
    true := by decide +kernel
private def m38a222232222 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
private theorem vm38a222232222 : probe leftBook 38 m38a222232222 [false,false,false,false,true,false,false,
    false,false] = true := by decide +kernel
private def m38a22223223 := (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm38a22223223 : probe leftBook 38 m38a22223223 [false,false,false,false,true,false,false,
    true] = true := by decide +kernel
private def m38a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm38a22223322 : probe leftBook 38 m38a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m38a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm38a2222333 : probe leftBook 38 m38a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m38a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.split (Plan.check 9) (Plan.check 9)))) Plan.free)
private theorem vm38a22322 : probe leftBook 38 m38a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m38a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm38a22332222 : probe leftBook 38 m38a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m38a223322322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm38a223322322 : probe leftBook 38 m38a223322322 [false,false,true,true,false,false,true,
    false,false] = true := by decide +kernel
private def m38a22332233 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm38a22332233 : probe leftBook 38 m38a22332233 [false,false,true,true,false,false,true,
    true] = true := by decide +kernel
private def m38a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm38a2233322 : probe leftBook 38 m38a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m38a22333322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm38a22333322 : probe leftBook 38 m38a22333322 [false,false,true,true,true,true,false,
    false] = true := by decide +kernel
private def m38a2233333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm38a2233333 : probe leftBook 38 m38a2233333 [false,false,true,true,true,true,true] =
    true := by decide +kernel
private def m38a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm38a3222222 : probe leftBook 38 m38a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m38a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm38a322223 : probe leftBook 38 m38a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m38a322322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm38a322322 : probe leftBook 38 m38a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m38a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm38a3223322 : probe leftBook 38 m38a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m38a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm38a322333 : probe leftBook 38 m38a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m38a33 := Plan.absorb
private theorem vm38a33 : probe leftBook 38 m38a33 [true,true] = true := by decide +kernel
private theorem cost38 : ∃ pl, probe leftBook 38 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split (Plan.split m38a22222222 m38a2222223) (Plan.split (Plan.split
      m38a222232222 m38a22223223) (Plan.split m38a22223322 m38a2222333))) (Plan.split m38a22322
      (Plan.split (Plan.split m38a22332222 (Plan.split m38a223322322 m38a22332233)) (Plan.split
      m38a2233322 (Plan.split m38a22333322 m38a2233333))))) (Plan.split (Plan.split (Plan.split
      m38a3222222 m38a322223) (Plan.split m38a322322 (Plan.split m38a3223322 m38a322333))) m38a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a22222222⟩,vm38a2222223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a222232222⟩,vm38a22223223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a22223322⟩,vm38a2222333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a22332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a223322322⟩,vm38a22332233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a2233322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a22333322⟩,
      vm38a2233333⟩)⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a3222222⟩,vm38a322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm38a3223322⟩,vm38a322333⟩)⟩)⟩)⟩,vm38a33⟩)⟩)⟩
private theorem unit38 : Covers (portion leftBook) 38 1 := coversOne ⟨cut38,cost38⟩
private theorem cut39 : borders leftBook 39 = true := by decide +kernel
private def m39a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm39a222222 : probe leftBook 39 m39a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m39a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm39a2222322 : probe leftBook 39 m39a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m39a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm39a222233 : probe leftBook 39 m39a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m39a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split
    Plan.free (Plan.split Plan.free (Plan.check 9)))) Plan.free)
private theorem vm39a22322 : probe leftBook 39 m39a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m39a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm39a22332222 : probe leftBook 39 m39a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m39a2233223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm39a2233223 : probe leftBook 39 m39a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m39a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm39a2233322 : probe leftBook 39 m39a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m39a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm39a223333 : probe leftBook 39 m39a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m39a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm39a3222222 : probe leftBook 39 m39a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m39a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))
    (Plan.check 7)))
private theorem vm39a322223 : probe leftBook 39 m39a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m39a322322 := (Plan.check 4)
private theorem vm39a322322 : probe leftBook 39 m39a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m39a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm39a3223322 : probe leftBook 39 m39a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m39a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm39a32233322 : probe leftBook 39 m39a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m39a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm39a3223333 : probe leftBook 39 m39a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m39a33 := Plan.absorb
private theorem vm39a33 : probe leftBook 39 m39a33 [true,true] = true := by decide +kernel
private theorem cost39 : ∃ pl, probe leftBook 39 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m39a222222 (Plan.split m39a2222322 m39a222233)) (Plan.split
      m39a22322 (Plan.split (Plan.split m39a22332222 m39a2233223) (Plan.split m39a2233322
      m39a223333)))) (Plan.split (Plan.split (Plan.split m39a3222222 m39a322223) (Plan.split
      m39a322322 (Plan.split m39a3223322 (Plan.split m39a32233322 m39a3223333)))) m39a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm39a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a2222322⟩,
      vm39a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a22332222⟩,vm39a2233223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a2233322⟩,vm39a223333⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a3222222⟩,vm39a322223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a3223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm39a32233322⟩,vm39a3223333⟩)⟩)⟩)⟩)⟩,
      vm39a33⟩)⟩)⟩
private theorem unit39 : Covers (portion leftBook) 39 1 := coversOne ⟨cut39,cost39⟩
private theorem cut40 : borders leftBook 40 = true := by decide +kernel
private def m40a22 := Plan.absorb
private theorem vm40a22 : probe leftBook 40 m40a22 [false,false] = true := by decide +kernel
private def m40a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.check 8)) (Plan.split
    (Plan.check 7) (Plan.check 7))))
private theorem vm40a32222 : probe leftBook 40 m40a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m40a322322 := (Plan.check 4)
private theorem vm40a322322 : probe leftBook 40 m40a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m40a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm40a3223322 : probe leftBook 40 m40a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m40a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm40a322333 : probe leftBook 40 m40a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m40a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm40a332222 : probe leftBook 40 m40a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m40a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm40a3322322 : probe leftBook 40 m40a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m40a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm40a332233 : probe leftBook 40 m40a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m40a33322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free)
    (Plan.check 9)) (Plan.check 7)) (Plan.check 5))
private theorem vm40a33322 : probe leftBook 40 m40a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m40a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm40a333322 : probe leftBook 40 m40a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m40a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm40a33333 : probe leftBook 40 m40a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost40 : ∃ pl, probe leftBook 40 pl [] = true :=
  ⟨(Plan.split m40a22 (Plan.split (Plan.split m40a32222 (Plan.split m40a322322 (Plan.split
      m40a3223322 m40a322333))) (Plan.split (Plan.split m40a332222 (Plan.split m40a3322322
      m40a332233)) (Plan.split m40a33322 (Plan.split m40a333322 m40a33333))))),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm40a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm40a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm40a322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm40a3223322⟩,vm40a322333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm40a332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm40a3322322⟩,vm40a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm40a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm40a333322⟩,vm40a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit40 : Covers (portion leftBook) 40 1 := coversOne ⟨cut40,cost40⟩
private theorem cut41 : borders leftBook 41 = true := by decide +kernel
private def m41a22 := Plan.absorb
private theorem vm41a22 : probe leftBook 41 m41a22 [false,false] = true := by decide +kernel
private def m41a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    (Plan.check 7)) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 7)))) Plan.free)
private theorem vm41a322 : probe leftBook 41 m41a322 [true,false,false] = true := by decide +kernel
private def m41a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm41a332222 : probe leftBook 41 m41a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m41a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 9))))
private theorem vm41a3322322 : probe leftBook 41 m41a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m41a332233 := (Plan.split (Plan.split (Plan.check 8) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))) (Plan.check 6))
private theorem vm41a332233 : probe leftBook 41 m41a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m41a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split
    (Plan.check 8) (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free
    (Plan.check 11)))))) Plan.free)
private theorem vm41a33322 : probe leftBook 41 m41a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m41a33332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm41a33332222 : probe leftBook 41 m41a33332222 [true,true,true,true,false,false,false,
    false] = true := by decide +kernel
private def m41a3333223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.check 8)))
private theorem vm41a3333223 : probe leftBook 41 m41a3333223 [true,true,true,true,false,false,true] =
    true := by decide +kernel
private def m41a3333322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm41a3333322 : probe leftBook 41 m41a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m41a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm41a333333 : probe leftBook 41 m41a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost41 : ∃ pl, probe leftBook 41 pl [] = true :=
  ⟨(Plan.split m41a22 (Plan.split m41a322 (Plan.split (Plan.split m41a332222 (Plan.split m41a3322322
      m41a332233)) (Plan.split m41a33322 (Plan.split (Plan.split m41a33332222 m41a3333223)
      (Plan.split m41a3333322 m41a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm41a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm41a322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm41a332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm41a3322322⟩,vm41a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm41a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm41a33332222⟩,vm41a3333223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm41a3333322⟩,
      vm41a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit41 : Covers (portion leftBook) 41 1 := coversOne ⟨cut41,cost41⟩
private theorem cut42 : borders leftBook 42 = true := by decide +kernel
private def m42a := (Plan.split Plan.free (Plan.split Plan.absorb Plan.absorb))
private theorem vm42a : probe leftBook 42 m42a [] = true := by decide +kernel
private theorem cost42 : ∃ pl, probe leftBook 42 pl [] = true :=
  ⟨m42a,vm42a⟩
private theorem unit42 : Covers (portion leftBook) 42 1 := coversOne ⟨cut42,cost42⟩
private theorem cut43 : borders leftBook 43 = true := by decide +kernel
private def m43a22 := Plan.absorb
private theorem vm43a22 : probe leftBook 43 m43a22 [false,false] = true := by decide +kernel
private def m43a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split
    Plan.free (Plan.split (Plan.split Plan.free (Plan.check 11)) (Plan.check 9)))) Plan.free)
private theorem vm43a32222 : probe leftBook 43 m43a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m43a3223 := (Plan.split Plan.free (Plan.split (Plan.split Plan.free (Plan.check 7)) (Plan.split
    (Plan.split (Plan.split Plan.free (Plan.check 10)) Plan.free) (Plan.split (Plan.split
    (Plan.split Plan.free (Plan.check 11)) (Plan.check 9)) (Plan.check 7)))))
private theorem vm43a3223 : probe leftBook 43 m43a3223 [true,false,false,true] = true := by decide +kernel
private def m43a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm43a332222 : probe leftBook 43 m43a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m43a3322322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm43a3322322 : probe leftBook 43 m43a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m43a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm43a332233 : probe leftBook 43 m43a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m43a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) Plan.free) (Plan.split (Plan.check 6) (Plan.split
    (Plan.check 7) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 9))))))
private theorem vm43a33322 : probe leftBook 43 m43a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m43a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm43a333322 : probe leftBook 43 m43a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m43a3333322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.check 7))
private theorem vm43a3333322 : probe leftBook 43 m43a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m43a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm43a333333 : probe leftBook 43 m43a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost43 : ∃ pl, probe leftBook 43 pl [] = true :=
  ⟨(Plan.split m43a22 (Plan.split (Plan.split m43a32222 m43a3223) (Plan.split (Plan.split m43a332222
      (Plan.split m43a3322322 m43a332233)) (Plan.split m43a33322 (Plan.split m43a333322 (Plan.split
      m43a3333322 m43a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm43a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm43a32222⟩,vm43a3223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm43a332222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm43a3322322⟩,
      vm43a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm43a33322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm43a333322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm43a3333322⟩,
      vm43a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit43 : Covers (portion leftBook) 43 1 := coversOne ⟨cut43,cost43⟩
private theorem cut44 : borders leftBook 44 = true := by decide +kernel
private def m44a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm44a222222 : probe leftBook 44 m44a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m44a2222322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm44a2222322 : probe leftBook 44 m44a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m44a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm44a222233 : probe leftBook 44 m44a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m44a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split
    (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) Plan.free)
    (Plan.check 9)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 7))))
private theorem vm44a22322 : probe leftBook 44 m44a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m44a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm44a223322 : probe leftBook 44 m44a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m44a22333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.check 7)) (Plan.split (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check 6)))
private theorem vm44a22333 : probe leftBook 44 m44a22333 [false,false,true,true,true] = true := by
      decide +kernel
private def m44a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm44a3222222 : probe leftBook 44 m44a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m44a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm44a32222322 : probe leftBook 44 m44a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m44a3222233 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9)
    (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))))
private theorem vm44a3222233 : probe leftBook 44 m44a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m44a32232222 := (Plan.check 6)
private theorem vm44a32232222 : probe leftBook 44 m44a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m44a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm44a3223223 : probe leftBook 44 m44a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m44a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm44a32233 : probe leftBook 44 m44a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m44a33 := Plan.absorb
private theorem vm44a33 : probe leftBook 44 m44a33 [true,true] = true := by decide +kernel
private theorem cost44 : ∃ pl, probe leftBook 44 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m44a222222 (Plan.split m44a2222322 m44a222233)) (Plan.split
      m44a22322 (Plan.split m44a223322 m44a22333))) (Plan.split (Plan.split (Plan.split m44a3222222
      (Plan.split m44a32222322 m44a3222233)) (Plan.split (Plan.split m44a32232222 m44a3223223)
      m44a32233)) m44a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm44a222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm44a2222322⟩,vm44a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm44a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm44a223322⟩,vm44a22333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm44a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm44a32222322⟩,vm44a3222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm44a32232222⟩,vm44a3223223⟩)⟩,vm44a32233⟩)⟩)⟩,vm44a33⟩)⟩)⟩
private theorem unit44 : Covers (portion leftBook) 44 1 := coversOne ⟨cut44,cost44⟩
private theorem cut45 : borders leftBook 45 = true := by decide +kernel
private def m45a := Plan.free
private theorem vm45a : probe leftBook 45 m45a [] = true := by decide +kernel
private theorem cost45 : ∃ pl, probe leftBook 45 pl [] = true :=
  ⟨m45a,vm45a⟩
private theorem unit45 : Covers (portion leftBook) 45 1 := coversOne ⟨cut45,cost45⟩
private theorem cut46 : borders leftBook 46 = true := by decide +kernel
private def m46a2222 := (Plan.check 2)
private theorem vm46a2222 : probe leftBook 46 m46a2222 [false,false,false,false] = true := by decide +kernel
private def m46a22322 := Plan.free
private theorem vm46a22322 : probe leftBook 46 m46a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m46a223322 := Plan.free
private theorem vm46a223322 : probe leftBook 46 m46a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m46a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm46a2233322 : probe leftBook 46 m46a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m46a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split
    (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
    (Plan.check 6))
private theorem vm46a223333 : probe leftBook 46 m46a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m46a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm46a3222222 : probe leftBook 46 m46a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m46a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm46a322223 : probe leftBook 46 m46a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m46a32232222 := (Plan.check 6)
private theorem vm46a32232222 : probe leftBook 46 m46a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m46a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm46a3223223 : probe leftBook 46 m46a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m46a322332222 := (Plan.check 7)
private theorem vm46a322332222 : probe leftBook 46 m46a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m46a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm46a32233223 : probe leftBook 46 m46a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m46a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm46a322333 : probe leftBook 46 m46a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m46a33 := Plan.absorb
private theorem vm46a33 : probe leftBook 46 m46a33 [true,true] = true := by decide +kernel
private theorem cost46 : ∃ pl, probe leftBook 46 pl [] = true :=
  ⟨(Plan.split (Plan.split m46a2222 (Plan.split m46a22322 (Plan.split m46a223322 (Plan.split
      m46a2233322 m46a223333)))) (Plan.split (Plan.split (Plan.split m46a3222222 m46a322223)
      (Plan.split (Plan.split m46a32232222 m46a3223223) (Plan.split (Plan.split m46a322332222
      m46a32233223) m46a322333))) m46a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm46a2222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm46a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm46a223322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm46a2233322⟩,
      vm46a223333⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm46a3222222⟩,vm46a322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm46a32232222⟩,vm46a3223223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm46a322332222⟩,vm46a32233223⟩)⟩,
      vm46a322333⟩)⟩)⟩)⟩,vm46a33⟩)⟩)⟩
private theorem unit46 : Covers (portion leftBook) 46 1 := coversOne ⟨cut46,cost46⟩
private theorem cut47 : borders leftBook 47 = true := by decide +kernel
private def m47a := Plan.free
private theorem vm47a : probe leftBook 47 m47a [] = true := by decide +kernel
private theorem cost47 : ∃ pl, probe leftBook 47 pl [] = true :=
  ⟨m47a,vm47a⟩
private theorem unit47 : Covers (portion leftBook) 47 1 := coversOne ⟨cut47,cost47⟩
private theorem cut48 : borders leftBook 48 = true := by decide +kernel
private def m48a22 := (Plan.check 0)
private theorem vm48a22 : probe leftBook 48 m48a22 [false,false] = true := by decide +kernel
private def m48a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm48a3222222 : probe leftBook 48 m48a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m48a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))
    (Plan.check 7)))
private theorem vm48a322223 : probe leftBook 48 m48a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m48a32232222 := (Plan.check 6)
private theorem vm48a32232222 : probe leftBook 48 m48a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m48a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm48a3223223 : probe leftBook 48 m48a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m48a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm48a32233 : probe leftBook 48 m48a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m48a33 := Plan.absorb
private theorem vm48a33 : probe leftBook 48 m48a33 [true,true] = true := by decide +kernel
private theorem cost48 : ∃ pl, probe leftBook 48 pl [] = true :=
  ⟨(Plan.split m48a22 (Plan.split (Plan.split (Plan.split m48a3222222 m48a322223) (Plan.split
      (Plan.split m48a32232222 m48a3223223) m48a32233)) m48a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm48a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm48a3222222⟩,vm48a322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm48a32232222⟩,vm48a3223223⟩)⟩,vm48a32233⟩)⟩)⟩,vm48a33⟩)⟩)⟩
private theorem unit48 : Covers (portion leftBook) 48 1 := coversOne ⟨cut48,cost48⟩
private theorem cut49 : borders leftBook 49 = true := by decide +kernel
private def m49a := (Plan.split Plan.absorb (Plan.split Plan.free (Plan.check 0)))
private theorem vm49a : probe leftBook 49 m49a [] = true := by decide +kernel
private theorem cost49 : ∃ pl, probe leftBook 49 pl [] = true :=
  ⟨m49a,vm49a⟩
private theorem unit49 : Covers (portion leftBook) 49 1 := coversOne ⟨cut49,cost49⟩
private theorem cut50 : borders leftBook 50 = true := by decide +kernel
private def m50a := Plan.free
private theorem vm50a : probe leftBook 50 m50a [] = true := by decide +kernel
private theorem cost50 : ∃ pl, probe leftBook 50 pl [] = true :=
  ⟨m50a,vm50a⟩
private theorem unit50 : Covers (portion leftBook) 50 1 := coversOne ⟨cut50,cost50⟩
private theorem cut51 : borders leftBook 51 = true := by decide +kernel
private def m51a22 := Plan.absorb
private theorem vm51a22 : probe leftBook 51 m51a22 [false,false] = true := by decide +kernel
private def m51a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11)))) Plan.free) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.split Plan.free (Plan.split (Plan.split Plan.free (Plan.check 11))
    (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11)))))))) Plan.free)
private theorem vm51a322 : probe leftBook 51 m51a322 [true,false,false] = true := by decide +kernel
private def m51a33 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8)) (Plan.check 6)) Plan.free) Plan.free)
private theorem vm51a33 : probe leftBook 51 m51a33 [true,true] = true := by decide +kernel
private theorem cost51 : ∃ pl, probe leftBook 51 pl [] = true :=
  ⟨(Plan.split m51a22 (Plan.split m51a322 m51a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm51a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm51a322⟩,vm51a33⟩)⟩)⟩
private theorem unit51 : Covers (portion leftBook) 51 1 := coversOne ⟨cut51,cost51⟩
private theorem cut52 : borders leftBook 52 = true := by decide +kernel
private def m52a22 := (Plan.check 0)
private theorem vm52a22 : probe leftBook 52 m52a22 [false,false] = true := by decide +kernel
private def m52a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm52a3222222 : probe leftBook 52 m52a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m52a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm52a32222322 : probe leftBook 52 m52a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m52a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm52a3222233 : probe leftBook 52 m52a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m52a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check
    9) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm52a32232222 : probe leftBook 52 m52a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m52a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm52a3223223 : probe leftBook 52 m52a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m52a322332222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm52a322332222 : probe leftBook 52 m52a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m52a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm52a32233223 : probe leftBook 52 m52a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m52a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm52a32233322 : probe leftBook 52 m52a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m52a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9)
    (Plan.check 9))))
private theorem vm52a3223333 : probe leftBook 52 m52a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m52a33 := Plan.absorb
private theorem vm52a33 : probe leftBook 52 m52a33 [true,true] = true := by decide +kernel
private theorem cost52 : ∃ pl, probe leftBook 52 pl [] = true :=
  ⟨(Plan.split m52a22 (Plan.split (Plan.split (Plan.split m52a3222222 (Plan.split m52a32222322
      m52a3222233)) (Plan.split (Plan.split m52a32232222 m52a3223223) (Plan.split (Plan.split
      m52a322332222 m52a32233223) (Plan.split m52a32233322 m52a3223333)))) m52a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm52a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm52a3222222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm52a32222322⟩,vm52a3222233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm52a32232222⟩,vm52a3223223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm52a322332222⟩,vm52a32233223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm52a32233322⟩,vm52a3223333⟩)⟩)⟩)⟩)⟩,vm52a33⟩)⟩)⟩
private theorem unit52 : Covers (portion leftBook) 52 1 := coversOne ⟨cut52,cost52⟩
private theorem cut53 : borders leftBook 53 = true := by decide +kernel
private def m53a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm53a222222 : probe leftBook 53 m53a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m53a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm53a2222322 : probe leftBook 53 m53a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m53a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm53a222233 : probe leftBook 53 m53a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m53a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm53a22322 : probe leftBook 53 m53a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m53a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm53a22332222 : probe leftBook 53 m53a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m53a2233223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm53a2233223 : probe leftBook 53 m53a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m53a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm53a2233322 : probe leftBook 53 m53a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m53a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm53a223333 : probe leftBook 53 m53a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m53a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm53a3222222 : probe leftBook 53 m53a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m53a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm53a322223 : probe leftBook 53 m53a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m53a322322 := (Plan.check 4)
private theorem vm53a322322 : probe leftBook 53 m53a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m53a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm53a3223322 : probe leftBook 53 m53a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m53a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm53a32233322 : probe leftBook 53 m53a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m53a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm53a3223333 : probe leftBook 53 m53a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m53a33 := Plan.absorb
private theorem vm53a33 : probe leftBook 53 m53a33 [true,true] = true := by decide +kernel
private theorem cost53 : ∃ pl, probe leftBook 53 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m53a222222 (Plan.split m53a2222322 m53a222233)) (Plan.split
      m53a22322 (Plan.split (Plan.split m53a22332222 m53a2233223) (Plan.split m53a2233322
      m53a223333)))) (Plan.split (Plan.split (Plan.split m53a3222222 m53a322223) (Plan.split
      m53a322322 (Plan.split m53a3223322 (Plan.split m53a32233322 m53a3223333)))) m53a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm53a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a2222322⟩,
      vm53a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a22332222⟩,vm53a2233223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a2233322⟩,vm53a223333⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a3222222⟩,vm53a322223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a3223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm53a32233322⟩,vm53a3223333⟩)⟩)⟩)⟩)⟩,
      vm53a33⟩)⟩)⟩
private theorem unit53 : Covers (portion leftBook) 53 1 := coversOne ⟨cut53,cost53⟩
private theorem cut54 : borders leftBook 54 = true := by decide +kernel
private def m54a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm54a222222 : probe leftBook 54 m54a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m54a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm54a2222322 : probe leftBook 54 m54a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m54a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm54a222233 : probe leftBook 54 m54a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m54a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm54a22322 : probe leftBook 54 m54a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m54a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm54a22332222 : probe leftBook 54 m54a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m54a2233223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm54a2233223 : probe leftBook 54 m54a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m54a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm54a2233322 : probe leftBook 54 m54a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m54a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm54a223333 : probe leftBook 54 m54a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m54a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9)) (Plan.check 7))
private theorem vm54a3222222 : probe leftBook 54 m54a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m54a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))
    (Plan.check 7)))
private theorem vm54a322223 : probe leftBook 54 m54a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m54a322322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm54a322322 : probe leftBook 54 m54a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m54a322332222 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm54a322332222 : probe leftBook 54 m54a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m54a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.check 9)))
private theorem vm54a32233223 : probe leftBook 54 m54a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m54a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm54a322333 : probe leftBook 54 m54a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m54a33 := Plan.absorb
private theorem vm54a33 : probe leftBook 54 m54a33 [true,true] = true := by decide +kernel
private theorem cost54 : ∃ pl, probe leftBook 54 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m54a222222 (Plan.split m54a2222322 m54a222233)) (Plan.split
      m54a22322 (Plan.split (Plan.split m54a22332222 m54a2233223) (Plan.split m54a2233322
      m54a223333)))) (Plan.split (Plan.split (Plan.split m54a3222222 m54a322223) (Plan.split
      m54a322322 (Plan.split (Plan.split m54a322332222 m54a32233223) m54a322333))) m54a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm54a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a2222322⟩,
      vm54a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a22332222⟩,vm54a2233223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a2233322⟩,vm54a223333⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a3222222⟩,vm54a322223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm54a322332222⟩,vm54a32233223⟩)⟩,vm54a322333⟩)⟩)⟩)⟩,
      vm54a33⟩)⟩)⟩
private theorem unit54 : Covers (portion leftBook) 54 1 := coversOne ⟨cut54,cost54⟩
private theorem cut55 : borders leftBook 55 = true := by decide +kernel
private def m55a22 := Plan.absorb
private theorem vm55a22 : probe leftBook 55 m55a22 [false,false] = true := by decide +kernel
private def m55a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.check 8)) (Plan.split
    (Plan.check 7) (Plan.check 7))))
private theorem vm55a32222 : probe leftBook 55 m55a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m55a322322 := (Plan.check 4)
private theorem vm55a322322 : probe leftBook 55 m55a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m55a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm55a3223322 : probe leftBook 55 m55a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m55a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 9)))))
private theorem vm55a322333 : probe leftBook 55 m55a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m55a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm55a332222 : probe leftBook 55 m55a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m55a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm55a3322322 : probe leftBook 55 m55a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m55a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm55a332233 : probe leftBook 55 m55a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m55a3332222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm55a3332222 : probe leftBook 55 m55a3332222 [true,true,true,false,false,false,false] =
    true := by decide +kernel
private def m55a333223 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11)))))))
private theorem vm55a333223 : probe leftBook 55 m55a333223 [true,true,true,false,false,true] = true := by
      decide +kernel
private def m55a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm55a333322 : probe leftBook 55 m55a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m55a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm55a33333 : probe leftBook 55 m55a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost55 : ∃ pl, probe leftBook 55 pl [] = true :=
  ⟨(Plan.split m55a22 (Plan.split (Plan.split m55a32222 (Plan.split m55a322322 (Plan.split
      m55a3223322 m55a322333))) (Plan.split (Plan.split m55a332222 (Plan.split m55a3322322
      m55a332233)) (Plan.split (Plan.split m55a3332222 m55a333223) (Plan.split m55a333322
      m55a33333))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm55a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a3223322⟩,
      vm55a322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a3322322⟩,vm55a332233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a3332222⟩,vm55a333223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm55a333322⟩,vm55a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit55 : Covers (portion leftBook) 55 1 := coversOne ⟨cut55,cost55⟩
private theorem cut56 : borders leftBook 56 = true := by decide +kernel
private def m56a := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.check 10))))
    Plan.free) Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 7) Plan.free) Plan.free)
    (Plan.split (Plan.split (Plan.split (Plan.check 8) Plan.free) Plan.free) Plan.free)))
    (Plan.split Plan.absorb Plan.absorb))
private theorem vm56a : probe leftBook 56 m56a [] = true := by decide +kernel
private theorem cost56 : ∃ pl, probe leftBook 56 pl [] = true :=
  ⟨m56a,vm56a⟩
private theorem unit56 : Covers (portion leftBook) 56 1 := coversOne ⟨cut56,cost56⟩
private theorem cut57 : borders leftBook 57 = true := by decide +kernel
private def m57a := Plan.free
private theorem vm57a : probe leftBook 57 m57a [] = true := by decide +kernel
private theorem cost57 : ∃ pl, probe leftBook 57 pl [] = true :=
  ⟨m57a,vm57a⟩
private theorem unit57 : Covers (portion leftBook) 57 1 := coversOne ⟨cut57,cost57⟩
private theorem cut58 : borders leftBook 58 = true := by decide +kernel
private def m58a22 := Plan.absorb
private theorem vm58a22 : probe leftBook 58 m58a22 [false,false] = true := by decide +kernel
private def m58a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm58a3222222 : probe leftBook 58 m58a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m58a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split
    (Plan.check 9) (Plan.split (Plan.check 10) Plan.free))) (Plan.split (Plan.split (Plan.check 9)
    (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) Plan.free))) (Plan.check 7)))
private theorem vm58a322223 : probe leftBook 58 m58a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m58a3223 := (Plan.split Plan.free (Plan.split Plan.free (Plan.split (Plan.split (Plan.split
    (Plan.check 10) Plan.free) Plan.free) (Plan.split (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.check 9)) (Plan.check 7)))))
private theorem vm58a3223 : probe leftBook 58 m58a3223 [true,false,false,true] = true := by decide +kernel
private def m58a332222 := (Plan.check 4)
private theorem vm58a332222 : probe leftBook 58 m58a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m58a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm58a3322322 : probe leftBook 58 m58a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m58a332233 := (Plan.split (Plan.split (Plan.check 8) (Plan.split (Plan.split (Plan.check 11)
    (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10)))) (Plan.check 6))
private theorem vm58a332233 : probe leftBook 58 m58a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m58a333 := (Plan.check 2)
private theorem vm58a333 : probe leftBook 58 m58a333 [true,true,true] = true := by decide +kernel
private theorem cost58 : ∃ pl, probe leftBook 58 pl [] = true :=
  ⟨(Plan.split m58a22 (Plan.split (Plan.split (Plan.split m58a3222222 m58a322223) m58a3223)
      (Plan.split (Plan.split m58a332222 (Plan.split m58a3322322 m58a332233)) m58a333))),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm58a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm58a3222222⟩,vm58a322223⟩)⟩,
      vm58a3223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm58a332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm58a3322322⟩,vm58a332233⟩)⟩)⟩,
      vm58a333⟩)⟩)⟩)⟩
private theorem unit58 : Covers (portion leftBook) 58 1 := coversOne ⟨cut58,cost58⟩
private theorem cut59 : borders leftBook 59 = true := by decide +kernel
private def m59a := (Plan.split Plan.absorb (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split
    (Plan.split (Plan.check 11) Plan.free) Plan.free) Plan.free) Plan.free) Plan.free) (Plan.split
    (Plan.split (Plan.check 4) Plan.free) Plan.free)))
private theorem vm59a : probe leftBook 59 m59a [] = true := by decide +kernel
private theorem cost59 : ∃ pl, probe leftBook 59 pl [] = true :=
  ⟨m59a,vm59a⟩
private theorem unit59 : Covers (portion leftBook) 59 1 := coversOne ⟨cut59,cost59⟩
private theorem cut60 : borders leftBook 60 = true := by decide +kernel
private def m60a := (Plan.split Plan.absorb Plan.free)
private theorem vm60a : probe leftBook 60 m60a [] = true := by decide +kernel
private theorem cost60 : ∃ pl, probe leftBook 60 pl [] = true :=
  ⟨m60a,vm60a⟩
private theorem unit60 : Covers (portion leftBook) 60 1 := coversOne ⟨cut60,cost60⟩
private theorem cut61 : borders leftBook 61 = true := by decide +kernel
private def m61a22 := Plan.absorb
private theorem vm61a22 : probe leftBook 61 m61a22 [false,false] = true := by decide +kernel
private def m61a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11)
    Plan.free) Plan.free) Plan.free) Plan.free) Plan.free)
private theorem vm61a322 : probe leftBook 61 m61a322 [true,false,false] = true := by decide +kernel
private def m61a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm61a332222 : probe leftBook 61 m61a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m61a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm61a3322322 : probe leftBook 61 m61a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m61a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split
    (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
    (Plan.check 6))
private theorem vm61a332233 : probe leftBook 61 m61a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m61a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm61a33322 : probe leftBook 61 m61a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m61a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm61a333322 : probe leftBook 61 m61a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m61a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm61a33333 : probe leftBook 61 m61a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost61 : ∃ pl, probe leftBook 61 pl [] = true :=
  ⟨(Plan.split m61a22 (Plan.split m61a322 (Plan.split (Plan.split m61a332222 (Plan.split m61a3322322
      m61a332233)) (Plan.split m61a33322 (Plan.split m61a333322 m61a33333))))),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm61a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm61a322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm61a332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm61a3322322⟩,vm61a332233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm61a33322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm61a333322⟩,vm61a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit61 : Covers (portion leftBook) 61 1 := coversOne ⟨cut61,cost61⟩
private theorem cut62 : borders leftBook 62 = true := by decide +kernel
private def m62a := (Plan.split Plan.absorb Plan.free)
private theorem vm62a : probe leftBook 62 m62a [] = true := by decide +kernel
private theorem cost62 : ∃ pl, probe leftBook 62 pl [] = true :=
  ⟨m62a,vm62a⟩
private theorem unit62 : Covers (portion leftBook) 62 1 := coversOne ⟨cut62,cost62⟩
private theorem cut63 : borders leftBook 63 = true := by decide +kernel
private def m63a22 := Plan.absorb
private theorem vm63a22 : probe leftBook 63 m63a22 [false,false] = true := by decide +kernel
private def m63a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm63a3222222 : probe leftBook 63 m63a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m63a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm63a32222322 : probe leftBook 63 m63a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m63a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm63a3222233 : probe leftBook 63 m63a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m63a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm63a32232222 : probe leftBook 63 m63a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m63a322322322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm63a322322322 : probe leftBook 63 m63a322322322 [true,false,false,true,false,false,true,
    false,false] = true := by decide +kernel
private def m63a32232233 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm63a32232233 : probe leftBook 63 m63a32232233 [true,false,false,true,false,false,true,
    true] = true := by decide +kernel
private def m63a322332222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm63a322332222 : probe leftBook 63 m63a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m63a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm63a32233223 : probe leftBook 63 m63a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m63a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm63a32233322 : probe leftBook 63 m63a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m63a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm63a3223333 : probe leftBook 63 m63a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m63a33222222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm63a33222222 : probe leftBook 63 m63a33222222 [true,true,false,false,false,false,false,
    false] = true := by decide +kernel
private def m63a3322223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm63a3322223 : probe leftBook 63 m63a3322223 [true,true,false,false,false,false,true] =
    true := by decide +kernel
private def m63a332232222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm63a332232222 : probe leftBook 63 m63a332232222 [true,true,false,false,true,false,false,
    false,false] = true := by decide +kernel
private def m63a33223223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm63a33223223 : probe leftBook 63 m63a33223223 [true,true,false,false,true,false,false,
    true] = true := by decide +kernel
private def m63a33223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm63a33223322 : probe leftBook 63 m63a33223322 [true,true,false,false,true,true,false,
    false] = true := by decide +kernel
private def m63a3322333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm63a3322333 : probe leftBook 63 m63a3322333 [true,true,false,false,true,true,true] =
    true := by decide +kernel
private def m63a3332222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm63a3332222 : probe leftBook 63 m63a3332222 [true,true,true,false,false,false,false] =
    true := by decide +kernel
private def m63a33322322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm63a33322322 : probe leftBook 63 m63a33322322 [true,true,true,false,false,true,false,
    false] = true := by decide +kernel
private def m63a3332233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm63a3332233 : probe leftBook 63 m63a3332233 [true,true,true,false,false,true,true] =
    true := by decide +kernel
private def m63a33332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm63a33332222 : probe leftBook 63 m63a33332222 [true,true,true,true,false,false,false,
    false] = true := by decide +kernel
private def m63a3333223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm63a3333223 : probe leftBook 63 m63a3333223 [true,true,true,true,false,false,true] =
    true := by decide +kernel
private def m63a3333322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm63a3333322 : probe leftBook 63 m63a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m63a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.check 8))))
private theorem vm63a333333 : probe leftBook 63 m63a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost63 : ∃ pl, probe leftBook 63 pl [] = true :=
  ⟨(Plan.split m63a22 (Plan.split (Plan.split (Plan.split m63a3222222 (Plan.split m63a32222322
      m63a3222233)) (Plan.split (Plan.split m63a32232222 (Plan.split m63a322322322 m63a32232233))
      (Plan.split (Plan.split m63a322332222 m63a32233223) (Plan.split m63a32233322 m63a3223333))))
      (Plan.split (Plan.split (Plan.split m63a33222222 m63a3322223) (Plan.split (Plan.split
      m63a332232222 m63a33223223) (Plan.split m63a33223322 m63a3322333))) (Plan.split (Plan.split
      m63a3332222 (Plan.split m63a33322322 m63a3332233)) (Plan.split (Plan.split m63a33332222
      m63a3333223) (Plan.split m63a3333322 m63a333333)))))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a32222322⟩,vm63a3222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm63a32232222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a322322322⟩,
      vm63a32232233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a322332222⟩,vm63a32233223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a32233322⟩,vm63a3223333⟩)⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm63a33222222⟩,vm63a3322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a332232222⟩,vm63a33223223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a33223322⟩,vm63a3322333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a3332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm63a33322322⟩,vm63a3332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm63a33332222⟩,vm63a3333223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm63a3333322⟩,vm63a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit63 : Covers (portion leftBook) 63 1 := coversOne ⟨cut63,cost63⟩
private theorem cut64 : borders leftBook 64 = true := by decide +kernel
private def m64a22 := Plan.absorb
private theorem vm64a22 : probe leftBook 64 m64a22 [false,false] = true := by decide +kernel
private def m64a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm64a3222222 : probe leftBook 64 m64a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m64a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm64a32222322 : probe leftBook 64 m64a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m64a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm64a3222233 : probe leftBook 64 m64a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m64a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm64a32232222 : probe leftBook 64 m64a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m64a322322322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm64a322322322 : probe leftBook 64 m64a322322322 [true,false,false,true,false,false,true,
    false,false] = true := by decide +kernel
private def m64a32232233 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm64a32232233 : probe leftBook 64 m64a32232233 [true,false,false,true,false,false,true,
    true] = true := by decide +kernel
private def m64a322332222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm64a322332222 : probe leftBook 64 m64a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m64a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm64a32233223 : probe leftBook 64 m64a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m64a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm64a32233322 : probe leftBook 64 m64a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m64a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm64a3223333 : probe leftBook 64 m64a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m64a33222222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm64a33222222 : probe leftBook 64 m64a33222222 [true,true,false,false,false,false,false,
    false] = true := by decide +kernel
private def m64a3322223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm64a3322223 : probe leftBook 64 m64a3322223 [true,true,false,false,false,false,true] =
    true := by decide +kernel
private def m64a332232222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm64a332232222 : probe leftBook 64 m64a332232222 [true,true,false,false,true,false,false,
    false,false] = true := by decide +kernel
private def m64a33223223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm64a33223223 : probe leftBook 64 m64a33223223 [true,true,false,false,true,false,false,
    true] = true := by decide +kernel
private def m64a33223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm64a33223322 : probe leftBook 64 m64a33223322 [true,true,false,false,true,true,false,
    false] = true := by decide +kernel
private def m64a3322333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm64a3322333 : probe leftBook 64 m64a3322333 [true,true,false,false,true,true,true] =
    true := by decide +kernel
private def m64a3332222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm64a3332222 : probe leftBook 64 m64a3332222 [true,true,true,false,false,false,false] =
    true := by decide +kernel
private def m64a33322322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm64a33322322 : probe leftBook 64 m64a33322322 [true,true,true,false,false,true,false,
    false] = true := by decide +kernel
private def m64a3332233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm64a3332233 : probe leftBook 64 m64a3332233 [true,true,true,false,false,true,true] =
    true := by decide +kernel
private def m64a33332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm64a33332222 : probe leftBook 64 m64a33332222 [true,true,true,true,false,false,false,
    false] = true := by decide +kernel
private def m64a3333223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm64a3333223 : probe leftBook 64 m64a3333223 [true,true,true,true,false,false,true] =
    true := by decide +kernel
private def m64a3333322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm64a3333322 : probe leftBook 64 m64a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m64a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.check 8))))
private theorem vm64a333333 : probe leftBook 64 m64a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost64 : ∃ pl, probe leftBook 64 pl [] = true :=
  ⟨(Plan.split m64a22 (Plan.split (Plan.split (Plan.split m64a3222222 (Plan.split m64a32222322
      m64a3222233)) (Plan.split (Plan.split m64a32232222 (Plan.split m64a322322322 m64a32232233))
      (Plan.split (Plan.split m64a322332222 m64a32233223) (Plan.split m64a32233322 m64a3223333))))
      (Plan.split (Plan.split (Plan.split m64a33222222 m64a3322223) (Plan.split (Plan.split
      m64a332232222 m64a33223223) (Plan.split m64a33223322 m64a3322333))) (Plan.split (Plan.split
      m64a3332222 (Plan.split m64a33322322 m64a3332233)) (Plan.split (Plan.split m64a33332222
      m64a3333223) (Plan.split m64a3333322 m64a333333)))))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a32222322⟩,vm64a3222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm64a32232222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a322322322⟩,
      vm64a32232233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a322332222⟩,vm64a32233223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a32233322⟩,vm64a3223333⟩)⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm64a33222222⟩,vm64a3322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a332232222⟩,vm64a33223223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a33223322⟩,vm64a3322333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a3332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm64a33322322⟩,vm64a3332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm64a33332222⟩,vm64a3333223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm64a3333322⟩,vm64a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit64 : Covers (portion leftBook) 64 1 := coversOne ⟨cut64,cost64⟩
private theorem cut65 : borders leftBook 65 = true := by decide +kernel
private def m65a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm65a222222 : probe leftBook 65 m65a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m65a22223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm65a22223 : probe leftBook 65 m65a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m65a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm65a22322 : probe leftBook 65 m65a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m65a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm65a223322 : probe leftBook 65 m65a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m65a22333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm65a22333 : probe leftBook 65 m65a22333 [false,false,true,true,true] = true := by
      decide +kernel
private def m65a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm65a3222222 : probe leftBook 65 m65a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m65a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm65a32222322 : probe leftBook 65 m65a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m65a3222233 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9)
    (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))))
private theorem vm65a3222233 : probe leftBook 65 m65a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m65a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm65a32232222 : probe leftBook 65 m65a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m65a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm65a3223223 : probe leftBook 65 m65a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m65a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm65a3223322 : probe leftBook 65 m65a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m65a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm65a322333 : probe leftBook 65 m65a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m65a33 := Plan.absorb
private theorem vm65a33 : probe leftBook 65 m65a33 [true,true] = true := by decide +kernel
private theorem cost65 : ∃ pl, probe leftBook 65 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m65a222222 m65a22223) (Plan.split m65a22322 (Plan.split
      m65a223322 m65a22333))) (Plan.split (Plan.split (Plan.split m65a3222222 (Plan.split
      m65a32222322 m65a3222233)) (Plan.split (Plan.split m65a32232222 m65a3223223) (Plan.split
      m65a3223322 m65a322333))) m65a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm65a222222⟩,vm65a22223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm65a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm65a223322⟩,vm65a22333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm65a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm65a32222322⟩,vm65a3222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm65a32232222⟩,vm65a3223223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm65a3223322⟩,vm65a322333⟩)⟩)⟩)⟩,vm65a33⟩)⟩)⟩
private theorem unit65 : Covers (portion leftBook) 65 1 := coversOne ⟨cut65,cost65⟩
private theorem cut66 : borders leftBook 66 = true := by decide +kernel
private def m66a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm66a222222 : probe leftBook 66 m66a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m66a2222322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm66a2222322 : probe leftBook 66 m66a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m66a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm66a22223322 : probe leftBook 66 m66a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m66a2222333 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9)
    (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm66a2222333 : probe leftBook 66 m66a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m66a2232222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm66a2232222 : probe leftBook 66 m66a2232222 [false,false,true,false,false,false,false] =
    true := by decide +kernel
private def m66a22322322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm66a22322322 : probe leftBook 66 m66a22322322 [false,false,true,false,false,true,false,
    false] = true := by decide +kernel
private def m66a2232233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm66a2232233 : probe leftBook 66 m66a2232233 [false,false,true,false,false,true,true] =
    true := by decide +kernel
private def m66a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm66a22332222 : probe leftBook 66 m66a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m66a2233223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm66a2233223 : probe leftBook 66 m66a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m66a22333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm66a22333 : probe leftBook 66 m66a22333 [false,false,true,true,true] = true := by
      decide +kernel
private def m66a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11))))))
private theorem vm66a3222222 : probe leftBook 66 m66a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m66a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm66a322223 : probe leftBook 66 m66a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m66a3223 := (Plan.check 3)
private theorem vm66a3223 : probe leftBook 66 m66a3223 [true,false,false,true] = true := by decide +kernel
private def m66a33 := Plan.absorb
private theorem vm66a33 : probe leftBook 66 m66a33 [true,true] = true := by decide +kernel
private theorem cost66 : ∃ pl, probe leftBook 66 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m66a222222 (Plan.split m66a2222322 (Plan.split m66a22223322
      m66a2222333))) (Plan.split (Plan.split m66a2232222 (Plan.split m66a22322322 m66a2232233))
      (Plan.split (Plan.split m66a22332222 m66a2233223) m66a22333))) (Plan.split (Plan.split
      (Plan.split m66a3222222 m66a322223) m66a3223) m66a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm66a222222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm66a2222322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm66a22223322⟩,vm66a2222333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm66a2232222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm66a22322322⟩,vm66a2232233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm66a22332222⟩,vm66a2233223⟩)⟩,vm66a22333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm66a3222222⟩,vm66a322223⟩)⟩,
      vm66a3223⟩)⟩,vm66a33⟩)⟩)⟩
private theorem unit66 : Covers (portion leftBook) 66 1 := coversOne ⟨cut66,cost66⟩
private theorem cut67 : borders leftBook 67 = true := by decide +kernel
private def m67a22 := Plan.absorb
private theorem vm67a22 : probe leftBook 67 m67a22 [false,false] = true := by decide +kernel
private def m67a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm67a3222222 : probe leftBook 67 m67a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m67a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm67a322223 : probe leftBook 67 m67a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m67a322322 := (Plan.check 4)
private theorem vm67a322322 : probe leftBook 67 m67a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m67a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm67a3223322 : probe leftBook 67 m67a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m67a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm67a322333 : probe leftBook 67 m67a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m67a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm67a332222 : probe leftBook 67 m67a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m67a33223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm67a33223 : probe leftBook 67 m67a33223 [true,true,false,false,true] = true := by
      decide +kernel
private def m67a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm67a33322 : probe leftBook 67 m67a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m67a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm67a333322 : probe leftBook 67 m67a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m67a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm67a33333 : probe leftBook 67 m67a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost67 : ∃ pl, probe leftBook 67 pl [] = true :=
  ⟨(Plan.split m67a22 (Plan.split (Plan.split (Plan.split m67a3222222 m67a322223) (Plan.split
      m67a322322 (Plan.split m67a3223322 m67a322333))) (Plan.split (Plan.split m67a332222 m67a33223)
      (Plan.split m67a33322 (Plan.split m67a333322 m67a33333))))),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm67a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm67a3222222⟩,vm67a322223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm67a322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm67a3223322⟩,vm67a322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm67a332222⟩,vm67a33223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm67a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm67a333322⟩,
      vm67a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit67 : Covers (portion leftBook) 67 1 := coversOne ⟨cut67,cost67⟩
private theorem cut68 : borders leftBook 68 = true := by decide +kernel
private def m68a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm68a222222 : probe leftBook 68 m68a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m68a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm68a2222322 : probe leftBook 68 m68a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m68a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm68a222233 : probe leftBook 68 m68a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m68a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm68a22322 : probe leftBook 68 m68a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m68a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm68a223322 : probe leftBook 68 m68a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m68a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm68a2233322 : probe leftBook 68 m68a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m68a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm68a223333 : probe leftBook 68 m68a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m68a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm68a3222222 : probe leftBook 68 m68a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m68a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9) (Plan.check
    9)))))
private theorem vm68a322223 : probe leftBook 68 m68a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m68a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check
    9) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm68a32232222 : probe leftBook 68 m68a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m68a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm68a3223223 : probe leftBook 68 m68a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m68a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm68a3223322 : probe leftBook 68 m68a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m68a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm68a32233322 : probe leftBook 68 m68a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m68a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11))))))
private theorem vm68a3223333 : probe leftBook 68 m68a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m68a33 := Plan.absorb
private theorem vm68a33 : probe leftBook 68 m68a33 [true,true] = true := by decide +kernel
private theorem cost68 : ∃ pl, probe leftBook 68 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m68a222222 (Plan.split m68a2222322 m68a222233)) (Plan.split
      m68a22322 (Plan.split m68a223322 (Plan.split m68a2233322 m68a223333)))) (Plan.split
      (Plan.split (Plan.split m68a3222222 m68a322223) (Plan.split (Plan.split m68a32232222
      m68a3223223) (Plan.split m68a3223322 (Plan.split m68a32233322 m68a3223333)))) m68a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm68a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a2222322⟩,
      vm68a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a22322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a2233322⟩,vm68a223333⟩)⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm68a3222222⟩,vm68a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a32232222⟩,vm68a3223223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a3223322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm68a32233322⟩,vm68a3223333⟩)⟩)⟩)⟩)⟩,
      vm68a33⟩)⟩)⟩
private theorem unit68 : Covers (portion leftBook) 68 1 := coversOne ⟨cut68,cost68⟩
private theorem cut69 : borders leftBook 69 = true := by decide +kernel
private def m69a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm69a222222 : probe leftBook 69 m69a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m69a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm69a2222322 : probe leftBook 69 m69a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m69a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm69a222233 : probe leftBook 69 m69a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m69a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm69a22322 : probe leftBook 69 m69a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m69a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm69a22332222 : probe leftBook 69 m69a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m69a2233223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm69a2233223 : probe leftBook 69 m69a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m69a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm69a2233322 : probe leftBook 69 m69a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m69a22333322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm69a22333322 : probe leftBook 69 m69a22333322 [false,false,true,true,true,true,false,
    false] = true := by decide +kernel
private def m69a2233333 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.split (Plan.check 10)
    (Plan.check 10)))))
private theorem vm69a2233333 : probe leftBook 69 m69a2233333 [false,false,true,true,true,true,true] =
    true := by decide +kernel
private def m69a3 := (Plan.split Plan.absorb Plan.absorb)
private theorem vm69a3 : probe leftBook 69 m69a3 [true] = true := by decide +kernel
private theorem cost69 : ∃ pl, probe leftBook 69 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m69a222222 (Plan.split m69a2222322 m69a222233)) (Plan.split
      m69a22322 (Plan.split (Plan.split m69a22332222 m69a2233223) (Plan.split m69a2233322
      (Plan.split m69a22333322 m69a2233333))))) m69a3),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm69a222222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm69a2222322⟩,vm69a222233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm69a22322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm69a22332222⟩,vm69a2233223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm69a2233322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm69a22333322⟩,
      vm69a2233333⟩)⟩)⟩)⟩)⟩)⟩,vm69a3⟩)⟩
private theorem unit69 : Covers (portion leftBook) 69 1 := coversOne ⟨cut69,cost69⟩
private theorem cut70 : borders leftBook 70 = true := by decide +kernel
private def m70a22 := Plan.absorb
private theorem vm70a22 : probe leftBook 70 m70a22 [false,false] = true := by decide +kernel
private def m70a32222 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.check 8)) (Plan.split
    (Plan.check 7) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 9))))))
private theorem vm70a32222 : probe leftBook 70 m70a32222 [true,false,false,false,false] = true := by
      decide +kernel
private def m70a322322 := (Plan.check 4)
private theorem vm70a322322 : probe leftBook 70 m70a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m70a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm70a3223322 : probe leftBook 70 m70a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m70a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm70a322333 : probe leftBook 70 m70a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m70a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.check 8))))
private theorem vm70a332222 : probe leftBook 70 m70a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m70a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm70a3322322 : probe leftBook 70 m70a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m70a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm70a332233 : probe leftBook 70 m70a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m70a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split
    (Plan.check 8) (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free
    (Plan.check 11)))))) (Plan.check 5))
private theorem vm70a33322 : probe leftBook 70 m70a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m70a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm70a333322 : probe leftBook 70 m70a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m70a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm70a33333 : probe leftBook 70 m70a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost70 : ∃ pl, probe leftBook 70 pl [] = true :=
  ⟨(Plan.split m70a22 (Plan.split (Plan.split m70a32222 (Plan.split m70a322322 (Plan.split
      m70a3223322 m70a322333))) (Plan.split (Plan.split m70a332222 (Plan.split m70a3322322
      m70a332233)) (Plan.split m70a33322 (Plan.split m70a333322 m70a33333))))),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm70a22⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm70a32222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm70a322322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm70a3223322⟩,vm70a322333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm70a332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm70a3322322⟩,vm70a332233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm70a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm70a333322⟩,vm70a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit70 : Covers (portion leftBook) 70 1 := coversOne ⟨cut70,cost70⟩
private theorem cut71 : borders leftBook 71 = true := by decide +kernel
private def m71a22 := Plan.absorb
private theorem vm71a22 : probe leftBook 71 m71a22 [false,false] = true := by decide +kernel
private def m71a322 := (Plan.split (Plan.split Plan.free (Plan.split Plan.free (Plan.split Plan.free
    (Plan.check 7)))) Plan.free)
private theorem vm71a322 : probe leftBook 71 m71a322 [true,false,false] = true := by decide +kernel
private def m71a33 := (Plan.split (Plan.split (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    Plan.free (Plan.check 8)))) Plan.free) (Plan.split Plan.free (Plan.split Plan.free (Plan.split
    Plan.free (Plan.split Plan.free (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check
    10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.check
    10))))))))))
private theorem vm71a33 : probe leftBook 71 m71a33 [true,true] = true := by decide +kernel
private theorem cost71 : ∃ pl, probe leftBook 71 pl [] = true :=
  ⟨(Plan.split m71a22 (Plan.split m71a322 m71a33)),(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm71a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm71a322⟩,vm71a33⟩)⟩)⟩
private theorem unit71 : Covers (portion leftBook) 71 1 := coversOne ⟨cut71,cost71⟩
private theorem cut72 : borders leftBook 72 = true := by decide +kernel
private def m72a := (Plan.split Plan.absorb Plan.free)
private theorem vm72a : probe leftBook 72 m72a [] = true := by decide +kernel
private theorem cost72 : ∃ pl, probe leftBook 72 pl [] = true :=
  ⟨m72a,vm72a⟩
private theorem unit72 : Covers (portion leftBook) 72 1 := coversOne ⟨cut72,cost72⟩
private theorem cut73 : borders leftBook 73 = true := by decide +kernel
private def m73a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm73a222222 : probe leftBook 73 m73a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m73a22223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm73a22223 : probe leftBook 73 m73a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m73a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm73a22322 : probe leftBook 73 m73a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m73a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm73a223322 : probe leftBook 73 m73a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m73a22333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm73a22333 : probe leftBook 73 m73a22333 [false,false,true,true,true] = true := by
      decide +kernel
private def m73a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm73a3222222 : probe leftBook 73 m73a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m73a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm73a32222322 : probe leftBook 73 m73a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m73a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm73a3222233 : probe leftBook 73 m73a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m73a32232222 := (Plan.check 6)
private theorem vm73a32232222 : probe leftBook 73 m73a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m73a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm73a3223223 : probe leftBook 73 m73a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m73a32233 := (Plan.split (Plan.split (Plan.check 7) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check 9))))
    (Plan.check 5))
private theorem vm73a32233 : probe leftBook 73 m73a32233 [true,false,false,true,true] = true := by
      decide +kernel
private def m73a33 := Plan.absorb
private theorem vm73a33 : probe leftBook 73 m73a33 [true,true] = true := by decide +kernel
private theorem cost73 : ∃ pl, probe leftBook 73 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m73a222222 m73a22223) (Plan.split m73a22322 (Plan.split
      m73a223322 m73a22333))) (Plan.split (Plan.split (Plan.split m73a3222222 (Plan.split
      m73a32222322 m73a3222233)) (Plan.split (Plan.split m73a32232222 m73a3223223) m73a32233))
      m73a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm73a222222⟩,vm73a22223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm73a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm73a223322⟩,
      vm73a22333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm73a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm73a32222322⟩,vm73a3222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm73a32232222⟩,vm73a3223223⟩)⟩,vm73a32233⟩)⟩)⟩,vm73a33⟩)⟩)⟩
private theorem unit73 : Covers (portion leftBook) 73 1 := coversOne ⟨cut73,cost73⟩
private theorem cut74 : borders leftBook 74 = true := by decide +kernel
private def m74a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm74a222222 : probe leftBook 74 m74a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m74a22223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm74a22223 : probe leftBook 74 m74a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m74a223 := Plan.free
private theorem vm74a223 : probe leftBook 74 m74a223 [false,false,true] = true := by decide +kernel
private def m74a3 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11)
    (Plan.check 11)) (Plan.check 9)) (Plan.check 7)) (Plan.check 5)) (Plan.check 3)) Plan.absorb)
private theorem vm74a3 : probe leftBook 74 m74a3 [true] = true := by decide +kernel
private theorem cost74 : ∃ pl, probe leftBook 74 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m74a222222 m74a22223) m74a223) m74a3),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm74a222222⟩,vm74a22223⟩)⟩,vm74a223⟩)⟩,vm74a3⟩)⟩
private theorem unit74 : Covers (portion leftBook) 74 1 := coversOne ⟨cut74,cost74⟩
private theorem cut75 : borders leftBook 75 = true := by decide +kernel
private def m75a22 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10) Plan.free)
    Plan.free) Plan.free) Plan.free) Plan.free)
private theorem vm75a22 : probe leftBook 75 m75a22 [false,false] = true := by decide +kernel
private def m75a3222222 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm75a3222222 : probe leftBook 75 m75a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m75a322223 := (Plan.split (Plan.check 6) (Plan.split (Plan.check 7) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check
    11)))))))
private theorem vm75a322223 : probe leftBook 75 m75a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m75a3223 := (Plan.check 3)
private theorem vm75a3223 : probe leftBook 75 m75a3223 [true,false,false,true] = true := by decide +kernel
private def m75a33 := Plan.absorb
private theorem vm75a33 : probe leftBook 75 m75a33 [true,true] = true := by decide +kernel
private theorem cost75 : ∃ pl, probe leftBook 75 pl [] = true :=
  ⟨(Plan.split m75a22 (Plan.split (Plan.split (Plan.split m75a3222222 m75a322223) m75a3223)
      m75a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm75a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm75a3222222⟩,vm75a322223⟩)⟩,vm75a3223⟩)⟩,vm75a33⟩)⟩)⟩
private theorem unit75 : Covers (portion leftBook) 75 1 := coversOne ⟨cut75,cost75⟩
private theorem cut76 : borders leftBook 76 = true := by decide +kernel
private def m76a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split
    (Plan.split (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
    (Plan.check 6))
private theorem vm76a222222 : probe leftBook 76 m76a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m76a2222322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm76a2222322 : probe leftBook 76 m76a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m76a222233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm76a222233 : probe leftBook 76 m76a222233 [false,false,false,false,true,true] = true := by
      decide +kernel
private def m76a2232222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm76a2232222 : probe leftBook 76 m76a2232222 [false,false,true,false,false,false,false] =
    true := by decide +kernel
private def m76a223223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))) (Plan.check 7)))
private theorem vm76a223223 : probe leftBook 76 m76a223223 [false,false,true,false,false,true] = true := by
      decide +kernel
private def m76a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm76a223322 : probe leftBook 76 m76a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m76a22333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm76a22333 : probe leftBook 76 m76a22333 [false,false,true,true,true] = true := by
      decide +kernel
private def m76a3 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 11)
    (Plan.check 11)) (Plan.check 9)) (Plan.check 7)) (Plan.check 5)) (Plan.check 3)) Plan.absorb)
private theorem vm76a3 : probe leftBook 76 m76a3 [true] = true := by decide +kernel
private theorem cost76 : ∃ pl, probe leftBook 76 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m76a222222 (Plan.split m76a2222322 m76a222233)) (Plan.split
      (Plan.split m76a2232222 m76a223223) (Plan.split m76a223322 m76a22333))) m76a3),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm76a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm76a2222322⟩,
      vm76a222233⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm76a2232222⟩,vm76a223223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm76a223322⟩,vm76a22333⟩)⟩)⟩)⟩,
      vm76a3⟩)⟩
private theorem unit76 : Covers (portion leftBook) 76 1 := coversOne ⟨cut76,cost76⟩
private theorem cut77 : borders leftBook 77 = true := by decide +kernel
private def m77a22 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8)) Plan.free) Plan.free) Plan.free)
private theorem vm77a22 : probe leftBook 77 m77a22 [false,false] = true := by decide +kernel
private def m77a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm77a3222222 : probe leftBook 77 m77a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m77a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm77a32222322 : probe leftBook 77 m77a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m77a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm77a3222233 : probe leftBook 77 m77a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m77a3223 := (Plan.check 3)
private theorem vm77a3223 : probe leftBook 77 m77a3223 [true,false,false,true] = true := by decide +kernel
private def m77a33 := Plan.absorb
private theorem vm77a33 : probe leftBook 77 m77a33 [true,true] = true := by decide +kernel
private theorem cost77 : ∃ pl, probe leftBook 77 pl [] = true :=
  ⟨(Plan.split m77a22 (Plan.split (Plan.split (Plan.split m77a3222222 (Plan.split m77a32222322
      m77a3222233)) m77a3223) m77a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm77a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm77a3222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm77a32222322⟩,
      vm77a3222233⟩)⟩)⟩,vm77a3223⟩)⟩,vm77a33⟩)⟩)⟩
private theorem unit77 : Covers (portion leftBook) 77 1 := coversOne ⟨cut77,cost77⟩
private theorem cut78 : borders leftBook 78 = true := by decide +kernel
private def m78a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.check 8))))
private theorem vm78a222222 : probe leftBook 78 m78a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m78a2222322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm78a2222322 : probe leftBook 78 m78a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m78a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm78a22223322 : probe leftBook 78 m78a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m78a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm78a2222333 : probe leftBook 78 m78a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m78a2232222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm78a2232222 : probe leftBook 78 m78a2232222 [false,false,true,false,false,false,false] =
    true := by decide +kernel
private def m78a22322322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
private theorem vm78a22322322 : probe leftBook 78 m78a22322322 [false,false,true,false,false,true,false,
    false] = true := by decide +kernel
private def m78a223223322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm78a223223322 : probe leftBook 78 m78a223223322 [false,false,true,false,false,true,true,
    false,false] = true := by decide +kernel
private def m78a22322333 := (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.check 9)))
private theorem vm78a22322333 : probe leftBook 78 m78a22322333 [false,false,true,false,false,true,true,
    true] = true := by decide +kernel
private def m78a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm78a22332222 : probe leftBook 78 m78a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m78a2233223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm78a2233223 : probe leftBook 78 m78a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m78a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9))))
private theorem vm78a2233322 : probe leftBook 78 m78a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m78a22333322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm78a22333322 : probe leftBook 78 m78a22333322 [false,false,true,true,true,true,false,
    false] = true := by decide +kernel
private def m78a2233333 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm78a2233333 : probe leftBook 78 m78a2233333 [false,false,true,true,true,true,true] =
    true := by decide +kernel
private def m78a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm78a3222222 : probe leftBook 78 m78a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m78a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm78a32222322 : probe leftBook 78 m78a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m78a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.check 9) (Plan.check 9))))
private theorem vm78a3222233 : probe leftBook 78 m78a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m78a3223 := (Plan.check 3)
private theorem vm78a3223 : probe leftBook 78 m78a3223 [true,false,false,true] = true := by decide +kernel
private def m78a33 := Plan.absorb
private theorem vm78a33 : probe leftBook 78 m78a33 [true,true] = true := by decide +kernel
private theorem cost78 : ∃ pl, probe leftBook 78 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m78a222222 (Plan.split m78a2222322 (Plan.split m78a22223322
      m78a2222333))) (Plan.split (Plan.split m78a2232222 (Plan.split m78a22322322 (Plan.split
      m78a223223322 m78a22322333))) (Plan.split (Plan.split m78a22332222 m78a2233223) (Plan.split
      m78a2233322 (Plan.split m78a22333322 m78a2233333))))) (Plan.split (Plan.split (Plan.split
      m78a3222222 (Plan.split m78a32222322 m78a3222233)) m78a3223) m78a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm78a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a2222322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a22223322⟩,vm78a2222333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a2232222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a22322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a223223322⟩,vm78a22322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm78a22332222⟩,vm78a2233223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm78a2233322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a22333322⟩,
      vm78a2233333⟩)⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm78a32222322⟩,vm78a3222233⟩)⟩)⟩,vm78a3223⟩)⟩,vm78a33⟩)⟩)⟩
private theorem unit78 : Covers (portion leftBook) 78 1 := coversOne ⟨cut78,cost78⟩
private theorem cut79 : borders leftBook 79 = true := by decide +kernel
private def m79a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.check 8)
    (Plan.check 8))))
private theorem vm79a222222 : probe leftBook 79 m79a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m79a2222322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm79a2222322 : probe leftBook 79 m79a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m79a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm79a22223322 : probe leftBook 79 m79a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m79a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm79a2222333 : probe leftBook 79 m79a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m79a2232222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11))
    (Plan.check 9))))
private theorem vm79a2232222 : probe leftBook 79 m79a2232222 [false,false,true,false,false,false,false] =
    true := by decide +kernel
private def m79a22322322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
private theorem vm79a22322322 : probe leftBook 79 m79a22322322 [false,false,true,false,false,true,false,
    false] = true := by decide +kernel
private def m79a223223322 := (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    (Plan.check 10) (Plan.split (Plan.check 11) (Plan.check 11))))
private theorem vm79a223223322 : probe leftBook 79 m79a223223322 [false,false,true,false,false,true,true,
    false,false] = true := by decide +kernel
private def m79a22322333 := (Plan.split (Plan.split (Plan.check 10) Plan.free) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.check 9)))
private theorem vm79a22322333 : probe leftBook 79 m79a22322333 [false,false,true,false,false,true,true,
    true] = true := by decide +kernel
private def m79a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm79a22332222 : probe leftBook 79 m79a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m79a2233223 := (Plan.split (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) Plan.free)
    (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split (Plan.check 11)
    Plan.free) (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm79a2233223 : probe leftBook 79 m79a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m79a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.split (Plan.split
    (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.check
    9))))
private theorem vm79a2233322 : probe leftBook 79 m79a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m79a22333322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm79a22333322 : probe leftBook 79 m79a22333322 [false,false,true,true,true,true,false,
    false] = true := by decide +kernel
private def m79a2233333 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm79a2233333 : probe leftBook 79 m79a2233333 [false,false,true,true,true,true,true] =
    true := by decide +kernel
private def m79a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm79a3222222 : probe leftBook 79 m79a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m79a32222322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm79a32222322 : probe leftBook 79 m79a32222322 [true,false,false,false,false,true,false,
    false] = true := by decide +kernel
private def m79a3222233 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm79a3222233 : probe leftBook 79 m79a3222233 [true,false,false,false,false,true,true] =
    true := by decide +kernel
private def m79a3223 := (Plan.check 3)
private theorem vm79a3223 : probe leftBook 79 m79a3223 [true,false,false,true] = true := by decide +kernel
private def m79a33 := Plan.absorb
private theorem vm79a33 : probe leftBook 79 m79a33 [true,true] = true := by decide +kernel
private theorem cost79 : ∃ pl, probe leftBook 79 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m79a222222 (Plan.split m79a2222322 (Plan.split m79a22223322
      m79a2222333))) (Plan.split (Plan.split m79a2232222 (Plan.split m79a22322322 (Plan.split
      m79a223223322 m79a22322333))) (Plan.split (Plan.split m79a22332222 m79a2233223) (Plan.split
      m79a2233322 (Plan.split m79a22333322 m79a2233333))))) (Plan.split (Plan.split (Plan.split
      m79a3222222 (Plan.split m79a32222322 m79a3222233)) m79a3223) m79a33)),
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm79a222222⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a2222322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a22223322⟩,vm79a2222333⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a2232222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a22322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a223223322⟩,vm79a22322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm79a22332222⟩,vm79a2233223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm79a2233322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a22333322⟩,
      vm79a2233333⟩)⟩)⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a3222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm79a32222322⟩,vm79a3222233⟩)⟩)⟩,vm79a3223⟩)⟩,vm79a33⟩)⟩)⟩
private theorem unit79 : Covers (portion leftBook) 79 1 := coversOne ⟨cut79,cost79⟩
private theorem cut80 : borders leftBook 80 = true := by decide +kernel
private def m80a22 := Plan.absorb
private theorem vm80a22 : probe leftBook 80 m80a22 [false,false] = true := by decide +kernel
private def m80a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm80a3222222 : probe leftBook 80 m80a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m80a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm80a322223 : probe leftBook 80 m80a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m80a3223 := Plan.free
private theorem vm80a3223 : probe leftBook 80 m80a3223 [true,false,false,true] = true := by decide +kernel
private def m80a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm80a332222 : probe leftBook 80 m80a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m80a33223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm80a33223 : probe leftBook 80 m80a33223 [true,true,false,false,true] = true := by
      decide +kernel
private def m80a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm80a33322 : probe leftBook 80 m80a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m80a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm80a333322 : probe leftBook 80 m80a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m80a3333322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm80a3333322 : probe leftBook 80 m80a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m80a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm80a333333 : probe leftBook 80 m80a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost80 : ∃ pl, probe leftBook 80 pl [] = true :=
  ⟨(Plan.split m80a22 (Plan.split (Plan.split (Plan.split m80a3222222 m80a322223) m80a3223)
      (Plan.split (Plan.split m80a332222 m80a33223) (Plan.split m80a33322 (Plan.split m80a333322
      (Plan.split m80a3333322 m80a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm80a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm80a3222222⟩,vm80a322223⟩)⟩,vm80a3223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm80a332222⟩,vm80a33223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm80a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm80a333322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm80a3333322⟩,
      vm80a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit80 : Covers (portion leftBook) 80 1 := coversOne ⟨cut80,cost80⟩
private theorem cut81 : borders leftBook 81 = true := by decide +kernel
private def m81a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm81a222222 : probe leftBook 81 m81a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m81a22223 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm81a22223 : probe leftBook 81 m81a22223 [false,false,false,false,true] = true := by
      decide +kernel
private def m81a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    Plan.free)
private theorem vm81a22322 : probe leftBook 81 m81a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m81a22332222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm81a22332222 : probe leftBook 81 m81a22332222 [false,false,true,true,false,false,false,
    false] = true := by decide +kernel
private def m81a2233223 := (Plan.split (Plan.check 7) (Plan.split (Plan.check 8) (Plan.split (Plan.check 9)
    (Plan.split (Plan.check 10) (Plan.check 10)))))
private theorem vm81a2233223 : probe leftBook 81 m81a2233223 [false,false,true,true,false,false,true] =
    true := by decide +kernel
private def m81a2233322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm81a2233322 : probe leftBook 81 m81a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m81a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm81a223333 : probe leftBook 81 m81a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m81a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm81a3222222 : probe leftBook 81 m81a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m81a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm81a322223 : probe leftBook 81 m81a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m81a32232222 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm81a32232222 : probe leftBook 81 m81a32232222 [true,false,false,true,false,false,false,
    false] = true := by decide +kernel
private def m81a3223223 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.split (Plan.split (Plan.check 10) (Plan.check 10))
    (Plan.check 8)))
private theorem vm81a3223223 : probe leftBook 81 m81a3223223 [true,false,false,true,false,false,true] =
    true := by decide +kernel
private def m81a322332222 := (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split (Plan.check
    11) (Plan.check 11))))
private theorem vm81a322332222 : probe leftBook 81 m81a322332222 [true,false,false,true,true,false,false,
    false,false] = true := by decide +kernel
private def m81a32233223 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) (Plan.check 11)) (Plan.split (Plan.check 10) (Plan.split (Plan.check 11)
    (Plan.check 11)))))
private theorem vm81a32233223 : probe leftBook 81 m81a32233223 [true,false,false,true,true,false,false,
    true] = true := by decide +kernel
private def m81a32233322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm81a32233322 : probe leftBook 81 m81a32233322 [true,false,false,true,true,true,false,
    false] = true := by decide +kernel
private def m81a3223333 := (Plan.split (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.split
    (Plan.check 11) (Plan.check 11)))) (Plan.check 7))
private theorem vm81a3223333 : probe leftBook 81 m81a3223333 [true,false,false,true,true,true,true] =
    true := by decide +kernel
private def m81a33 := Plan.absorb
private theorem vm81a33 : probe leftBook 81 m81a33 [true,true] = true := by decide +kernel
private theorem cost81 : ∃ pl, probe leftBook 81 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m81a222222 m81a22223) (Plan.split m81a22322 (Plan.split
      (Plan.split m81a22332222 m81a2233223) (Plan.split m81a2233322 m81a223333)))) (Plan.split
      (Plan.split (Plan.split m81a3222222 m81a322223) (Plan.split (Plan.split m81a32232222
      m81a3223223) (Plan.split (Plan.split m81a322332222 m81a32233223) (Plan.split m81a32233322
      m81a3223333)))) m81a33)),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a222222⟩,vm81a22223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a22332222⟩,vm81a2233223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a2233322⟩,vm81a223333⟩)⟩)⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm81a3222222⟩,vm81a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a32232222⟩,vm81a3223223⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a322332222⟩,vm81a32233223⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm81a32233322⟩,vm81a3223333⟩)⟩)⟩)⟩)⟩,vm81a33⟩)⟩)⟩
private theorem unit81 : Covers (portion leftBook) 81 1 := coversOne ⟨cut81,cost81⟩
private theorem cut82 : borders leftBook 82 = true := by decide +kernel
private def m82a22 := Plan.absorb
private theorem vm82a22 : probe leftBook 82 m82a22 [false,false] = true := by decide +kernel
private def m82a3222222 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm82a3222222 : probe leftBook 82 m82a3222222 [true,false,false,false,false,false,false] =
    true := by decide +kernel
private def m82a322223 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.check 7) (Plan.check 7)))
private theorem vm82a322223 : probe leftBook 82 m82a322223 [true,false,false,false,false,true] = true := by
      decide +kernel
private def m82a322322 := (Plan.check 4)
private theorem vm82a322322 : probe leftBook 82 m82a322322 [true,false,false,true,false,false] = true := by
      decide +kernel
private def m82a3223322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
private theorem vm82a3223322 : probe leftBook 82 m82a3223322 [true,false,false,true,true,false,false] =
    true := by decide +kernel
private def m82a322333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) Plan.free)
    (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7)))
private theorem vm82a322333 : probe leftBook 82 m82a322333 [true,false,false,true,true,true] = true := by
      decide +kernel
private def m82a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm82a332222 : probe leftBook 82 m82a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m82a3322322 := (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) Plan.free)
private theorem vm82a3322322 : probe leftBook 82 m82a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m82a332233 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm82a332233 : probe leftBook 82 m82a332233 [true,true,false,false,true,true] = true := by
      decide +kernel
private def m82a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.check 5))
private theorem vm82a33322 : probe leftBook 82 m82a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m82a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm82a333322 : probe leftBook 82 m82a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m82a33333 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9)) (Plan.check 7))
    (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8)) (Plan.check
    6)))
private theorem vm82a33333 : probe leftBook 82 m82a33333 [true,true,true,true,true] = true := by
      decide +kernel
private theorem cost82 : ∃ pl, probe leftBook 82 pl [] = true :=
  ⟨(Plan.split m82a22 (Plan.split (Plan.split (Plan.split m82a3222222 m82a322223) (Plan.split
      m82a322322 (Plan.split m82a3223322 m82a322333))) (Plan.split (Plan.split m82a332222
      (Plan.split m82a3322322 m82a332233)) (Plan.split m82a33322 (Plan.split m82a333322
      m82a33333))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm82a22⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm82a3222222⟩,vm82a322223⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      vm82a322322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm82a3223322⟩,
      vm82a322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm82a332222⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm82a3322322⟩,vm82a332233⟩)⟩)⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm82a33322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm82a333322⟩,vm82a33333⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit82 : Covers (portion leftBook) 82 1 := coversOne ⟨cut82,cost82⟩
private theorem cut83 : borders leftBook 83 = true := by decide +kernel
private def m83a22 := Plan.absorb
private theorem vm83a22 : probe leftBook 83 m83a22 [false,false] = true := by decide +kernel
private def m83a322 := (Plan.split (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.check 9))
    Plan.free) (Plan.split Plan.free (Plan.split (Plan.split Plan.free (Plan.check 9)) (Plan.split
    Plan.free (Plan.split (Plan.split Plan.free (Plan.check 11)) (Plan.check 9)))))) Plan.free)
private theorem vm83a322 : probe leftBook 83 m83a322 [true,false,false] = true := by decide +kernel
private def m83a332222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm83a332222 : probe leftBook 83 m83a332222 [true,true,false,false,false,false] = true := by
      decide +kernel
private def m83a3322322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split
    (Plan.check 10) Plan.free) (Plan.split (Plan.split (Plan.check 11) (Plan.check 11)) (Plan.split
    Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm83a3322322 : probe leftBook 83 m83a3322322 [true,true,false,false,true,false,false] =
    true := by decide +kernel
private def m83a33223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.split (Plan.split
    (Plan.check 11) Plan.free) (Plan.split (Plan.check 10) (Plan.check 10))))
private theorem vm83a33223322 : probe leftBook 83 m83a33223322 [true,true,false,false,true,true,false,
    false] = true := by decide +kernel
private def m83a3322333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    (Plan.split (Plan.check 8) (Plan.check 8)))
private theorem vm83a3322333 : probe leftBook 83 m83a3322333 [true,true,false,false,true,true,true] =
    true := by decide +kernel
private def m83a33322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm83a33322 : probe leftBook 83 m83a33322 [true,true,true,false,false] = true := by
      decide +kernel
private def m83a333322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm83a333322 : probe leftBook 83 m83a333322 [true,true,true,true,false,false] = true := by
      decide +kernel
private def m83a3333322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm83a3333322 : probe leftBook 83 m83a3333322 [true,true,true,true,true,false,false] =
    true := by decide +kernel
private def m83a333333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm83a333333 : probe leftBook 83 m83a333333 [true,true,true,true,true,true] = true := by
      decide +kernel
private theorem cost83 : ∃ pl, probe leftBook 83 pl [] = true :=
  ⟨(Plan.split m83a22 (Plan.split m83a322 (Plan.split (Plan.split m83a332222 (Plan.split m83a3322322
      (Plan.split m83a33223322 m83a3322333))) (Plan.split m83a33322 (Plan.split m83a333322
      (Plan.split m83a3333322 m83a333333)))))),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm83a22⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm83a322⟩,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm83a332222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm83a3322322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm83a33223322⟩,vm83a3322333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm83a33322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm83a333322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm83a3333322⟩,
      vm83a333333⟩)⟩)⟩)⟩)⟩)⟩)⟩
private theorem unit83 : Covers (portion leftBook) 83 1 := coversOne ⟨cut83,cost83⟩
private theorem cut84 : borders leftBook 84 = true := by decide +kernel
private def m84a222222 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm84a222222 : probe leftBook 84 m84a222222 [false,false,false,false,false,false] = true :=
    by decide +kernel
private def m84a2222322 := (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.check 8)
    (Plan.split (Plan.check 9) (Plan.split Plan.free (Plan.split Plan.free (Plan.check 11))))))
private theorem vm84a2222322 : probe leftBook 84 m84a2222322 [false,false,false,false,true,false,false] =
    true := by decide +kernel
private def m84a22223322 := (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check 8))
private theorem vm84a22223322 : probe leftBook 84 m84a22223322 [false,false,false,false,true,true,false,
    false] = true := by decide +kernel
private def m84a2222333 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    (Plan.split (Plan.check 8) (Plan.split (Plan.check 9) (Plan.split (Plan.check 10) (Plan.check
    10)))))
private theorem vm84a2222333 : probe leftBook 84 m84a2222333 [false,false,false,false,true,true,true] =
    true := by decide +kernel
private def m84a22322 := (Plan.split (Plan.split (Plan.split (Plan.check 9) (Plan.split Plan.free
    (Plan.split Plan.free (Plan.check 11)))) (Plan.split Plan.free (Plan.split Plan.free (Plan.check
    9)))) Plan.free)
private theorem vm84a22322 : probe leftBook 84 m84a22322 [false,false,true,false,false] = true := by
      decide +kernel
private def m84a223322 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.check 6))
private theorem vm84a223322 : probe leftBook 84 m84a223322 [false,false,true,true,false,false] = true := by
      decide +kernel
private def m84a2233322 := (Plan.split (Plan.split (Plan.split (Plan.check 11) Plan.free) (Plan.check 9))
    Plan.free)
private theorem vm84a2233322 : probe leftBook 84 m84a2233322 [false,false,true,true,true,false,false] =
    true := by decide +kernel
private def m84a223333 := (Plan.split (Plan.split (Plan.split (Plan.check 10) (Plan.check 10)) (Plan.check
    8)) (Plan.split (Plan.split (Plan.check 9) Plan.free) (Plan.split (Plan.split (Plan.check 10)
    (Plan.check 10)) (Plan.check 8))))
private theorem vm84a223333 : probe leftBook 84 m84a223333 [false,false,true,true,true,true] = true := by
      decide +kernel
private def m84a3 := (Plan.split Plan.absorb Plan.absorb)
private theorem vm84a3 : probe leftBook 84 m84a3 [true] = true := by decide +kernel
private theorem cost84 : ∃ pl, probe leftBook 84 pl [] = true :=
  ⟨(Plan.split (Plan.split (Plan.split m84a222222 (Plan.split m84a2222322 (Plan.split m84a22223322
      m84a2222333))) (Plan.split m84a22322 (Plan.split m84a223322 (Plan.split m84a2233322
      m84a223333)))) m84a3),(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm84a222222⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm84a2222322⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm84a22223322⟩,vm84a2222333⟩)⟩)⟩)⟩,(Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm84a22322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨rfl,vm84a223322⟩,(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,vm84a2233322⟩,
      vm84a223333⟩)⟩)⟩)⟩)⟩,vm84a3⟩)⟩
private theorem unit84 : Covers (portion leftBook) 84 1 := coversOne ⟨cut84,cost84⟩
theorem leftCert : Borders leftBook ∧ Prices leftBook :=
  total (coversSum (n := 0) (k := 42) (r := 43) (coversSum (n := 0) (k := 21) (r := 21) (coversSum
      (n := 0) (k := 10) (r := 11) (coversSum (n := 0) (k := 5) (r := 5) (coversSum (n := 0) (k :=
      2) (r := 3) (coversSum (n := 0) (k := 1) (r := 1) unit0 unit1) (coversSum (n := 2) (k := 1)
      (r := 2) unit2 (coversSum (n := 3) (k := 1) (r := 1) unit3 unit4))) (coversSum (n := 5) (k :=
      2) (r := 3) (coversSum (n := 5) (k := 1) (r := 1) unit5 unit6) (coversSum (n := 7) (k := 1)
      (r := 2) unit7 (coversSum (n := 8) (k := 1) (r := 1) unit8 unit9)))) (coversSum (n := 10)
      (k := 5) (r := 6) (coversSum (n := 10) (k := 2) (r := 3) (coversSum (n := 10) (k := 1) (r :=
      1) unit10 unit11) (coversSum (n := 12) (k := 1) (r := 2) unit12 (coversSum (n := 13) (k := 1)
      (r := 1) unit13 unit14))) (coversSum (n := 15) (k := 3) (r := 3) (coversSum (n := 15) (k := 1)
      (r := 2) unit15 (coversSum (n := 16) (k := 1) (r := 1) unit16 unit17)) (coversSum (n := 18)
      (k := 1) (r := 2) unit18 (coversSum (n := 19) (k := 1) (r := 1) unit19 unit20))))) (coversSum
      (n := 21) (k := 10) (r := 11) (coversSum (n := 21) (k := 5) (r := 5) (coversSum (n := 21)
      (k := 2) (r := 3) (coversSum (n := 21) (k := 1) (r := 1) unit21 unit22) (coversSum (n := 23)
      (k := 1) (r := 2) unit23 (coversSum (n := 24) (k := 1) (r := 1) unit24 unit25))) (coversSum
      (n := 26) (k := 2) (r := 3) (coversSum (n := 26) (k := 1) (r := 1) unit26 unit27) (coversSum
      (n := 28) (k := 1) (r := 2) unit28 (coversSum (n := 29) (k := 1) (r := 1) unit29 unit30))))
      (coversSum (n := 31) (k := 5) (r := 6) (coversSum (n := 31) (k := 2) (r := 3) (coversSum (n :=
      31) (k := 1) (r := 1) unit31 unit32) (coversSum (n := 33) (k := 1) (r := 2) unit33 (coversSum
      (n := 34) (k := 1) (r := 1) unit34 unit35))) (coversSum (n := 36) (k := 3) (r := 3) (coversSum
      (n := 36) (k := 1) (r := 2) unit36 (coversSum (n := 37) (k := 1) (r := 1) unit37 unit38))
      (coversSum (n := 39) (k := 1) (r := 2) unit39 (coversSum (n := 40) (k := 1) (r := 1) unit40
      unit41)))))) (coversSum (n := 42) (k := 21) (r := 22) (coversSum (n := 42) (k := 10) (r := 11)
      (coversSum (n := 42) (k := 5) (r := 5) (coversSum (n := 42) (k := 2) (r := 3) (coversSum (n :=
      42) (k := 1) (r := 1) unit42 unit43) (coversSum (n := 44) (k := 1) (r := 2) unit44 (coversSum
      (n := 45) (k := 1) (r := 1) unit45 unit46))) (coversSum (n := 47) (k := 2) (r := 3) (coversSum
      (n := 47) (k := 1) (r := 1) unit47 unit48) (coversSum (n := 49) (k := 1) (r := 2) unit49
      (coversSum (n := 50) (k := 1) (r := 1) unit50 unit51)))) (coversSum (n := 52) (k := 5) (r :=
      6) (coversSum (n := 52) (k := 2) (r := 3) (coversSum (n := 52) (k := 1) (r := 1) unit52
      unit53) (coversSum (n := 54) (k := 1) (r := 2) unit54 (coversSum (n := 55) (k := 1) (r := 1)
      unit55 unit56))) (coversSum (n := 57) (k := 3) (r := 3) (coversSum (n := 57) (k := 1) (r := 2)
      unit57 (coversSum (n := 58) (k := 1) (r := 1) unit58 unit59)) (coversSum (n := 60) (k := 1)
      (r := 2) unit60 (coversSum (n := 61) (k := 1) (r := 1) unit61 unit62))))) (coversSum (n := 63)
      (k := 11) (r := 11) (coversSum (n := 63) (k := 5) (r := 6) (coversSum (n := 63) (k := 2) (r :=
      3) (coversSum (n := 63) (k := 1) (r := 1) unit63 unit64) (coversSum (n := 65) (k := 1) (r :=
      2) unit65 (coversSum (n := 66) (k := 1) (r := 1) unit66 unit67))) (coversSum (n := 68) (k :=
      3) (r := 3) (coversSum (n := 68) (k := 1) (r := 2) unit68 (coversSum (n := 69) (k := 1) (r :=
      1) unit69 unit70)) (coversSum (n := 71) (k := 1) (r := 2) unit71 (coversSum (n := 72) (k := 1)
      (r := 1) unit72 unit73)))) (coversSum (n := 74) (k := 5) (r := 6) (coversSum (n := 74) (k :=
      2) (r := 3) (coversSum (n := 74) (k := 1) (r := 1) unit74 unit75) (coversSum (n := 76) (k :=
      1) (r := 2) unit76 (coversSum (n := 77) (k := 1) (r := 1) unit77 unit78))) (coversSum (n :=
      79) (k := 3) (r := 3) (coversSum (n := 79) (k := 1) (r := 2) unit79 (coversSum (n := 80) (k :=
      1) (r := 1) unit80 unit81)) (coversSum (n := 82) (k := 1) (r := 2) unit82 (coversSum (n := 83)
      (k := 1) (r := 1) unit83 unit84)))))))
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
