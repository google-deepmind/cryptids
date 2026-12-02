/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/Support/ZF192Support/Machine/RegisterProgram/TreeData.lean` in James
Chang's MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.Tree

/-!
# Concrete `zf_173` Binary-Tree Program DAG Data (`ZfThirdParty.TreeData`)

Replaced in place from James Chang's `ZF192` `TreeData.lean`. Note: `dagNd_0..13` retain
the 11-leaf `SHIFT` halt-test gadget structure inherited from `ZF192` (`EQ7` architecture),
while `dagNd_14..177` encode Google's 5-axiom `C_NEQ + G_B2` proof enumerator for `zf_173`.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

abbrev recordNumRegs : ℕ := 9

def dagNd_0 : DAGTree recordNumRegs := .leaf (.dec ⟨5, by decide⟩)
def dagNd_1 : DAGTree recordNumRegs := .leaf (.dec ⟨6, by decide⟩)
def dagNd_2 : DAGTree recordNumRegs := .leaf (.continueTo 2)
def dagNd_3 : DAGTree recordNumRegs := .node 2 dagNd_1 dagNd_2
def dagNd_4 : DAGTree recordNumRegs := .leaf (.breakTo 1)
def dagNd_5 : DAGTree recordNumRegs := .node 3 dagNd_3 dagNd_4
def dagNd_6 : DAGTree recordNumRegs := .node 4 dagNd_0 dagNd_5
def dagNd_7 : DAGTree recordNumRegs := .node 5 dagNd_6 dagNd_1
def dagNd_8 : DAGTree recordNumRegs := .leaf (.continueTo 1)
def dagNd_9 : DAGTree recordNumRegs := .node 2 dagNd_0 dagNd_8
def dagNd_10 : DAGTree recordNumRegs := .node 5 dagNd_9 dagNd_5
def dagNd_11 : DAGTree recordNumRegs := .node 10 dagNd_7 dagNd_10
def dagNd_12 : DAGTree recordNumRegs := .leaf .halt
def dagNd_13 : DAGTree recordNumRegs := .node 11 dagNd_11 dagNd_12
def dagNd_14 : DAGTree recordNumRegs := .leaf (.dec ⟨2, by decide⟩)
def dagNd_15 : DAGTree recordNumRegs := .leaf (.incContinue ⟨7, by decide⟩ 2)
def dagNd_16 : DAGTree recordNumRegs := .node 2 dagNd_1 dagNd_15
def dagNd_17 : DAGTree recordNumRegs := .leaf (.dec ⟨7, by decide⟩)
def dagNd_18 : DAGTree recordNumRegs := .leaf (.incContinue ⟨6, by decide⟩ 1)
def dagNd_19 : DAGTree recordNumRegs := .node 2 dagNd_17 dagNd_18
def dagNd_20 : DAGTree recordNumRegs := .node 4 dagNd_16 dagNd_19
def dagNd_21 : DAGTree recordNumRegs := .leaf (.incContinue ⟨6, by decide⟩ 2)
def dagNd_22 : DAGTree recordNumRegs := .node 5 dagNd_20 dagNd_21
def dagNd_23 : DAGTree recordNumRegs := .node 6 dagNd_14 dagNd_22
def dagNd_24 : DAGTree recordNumRegs := .leaf (.incContinue ⟨2, by decide⟩ 1)
def dagNd_25 : DAGTree recordNumRegs := .node 2 dagNd_17 dagNd_24
def dagNd_26 : DAGTree recordNumRegs := .node 8 dagNd_23 dagNd_25
def dagNd_27 : DAGTree recordNumRegs := .leaf (.incContinue ⟨5, by decide⟩ 1)
def dagNd_28 : DAGTree recordNumRegs := .node 2 dagNd_1 dagNd_27
def dagNd_29 : DAGTree recordNumRegs := .node 10 dagNd_26 dagNd_28
def dagNd_30 : DAGTree recordNumRegs := .node 21 dagNd_13 dagNd_29
def dagNd_31 : DAGTree recordNumRegs := .leaf (.dec ⟨8, by decide⟩)
def dagNd_32 : DAGTree recordNumRegs := .node 2 dagNd_31 dagNd_4
def dagNd_33 : DAGTree recordNumRegs := .leaf (.dec ⟨0, by decide⟩)
def dagNd_34 : DAGTree recordNumRegs := .leaf (.inc ⟨8, by decide⟩)
def dagNd_35 : DAGTree recordNumRegs := .node 2 dagNd_34 dagNd_21
def dagNd_36 : DAGTree recordNumRegs := .node 3 dagNd_33 dagNd_35
def dagNd_37 : DAGTree recordNumRegs := .leaf (.inc ⟨0, by decide⟩)
def dagNd_38 : DAGTree recordNumRegs := .leaf (.decCont1 ⟨6, by decide⟩)
def dagNd_39 : DAGTree recordNumRegs := .node 2 dagNd_37 dagNd_38
def dagNd_40 : DAGTree recordNumRegs := .node 5 dagNd_36 dagNd_39
def dagNd_41 : DAGTree recordNumRegs := .node 7 dagNd_32 dagNd_40
def dagNd_42 : DAGTree recordNumRegs := .node 6 dagNd_31 dagNd_22
def dagNd_43 : DAGTree recordNumRegs := .leaf (.incContinue ⟨8, by decide⟩ 1)
def dagNd_44 : DAGTree recordNumRegs := .node 2 dagNd_17 dagNd_43
def dagNd_45 : DAGTree recordNumRegs := .node 8 dagNd_42 dagNd_44
def dagNd_46 : DAGTree recordNumRegs := .leaf (.incContinue ⟨3, by decide⟩ 1)
def dagNd_47 : DAGTree recordNumRegs := .node 2 dagNd_1 dagNd_46
def dagNd_48 : DAGTree recordNumRegs := .node 10 dagNd_45 dagNd_47
def dagNd_49 : DAGTree recordNumRegs := .node 17 dagNd_41 dagNd_48
def dagNd_50 : DAGTree recordNumRegs := .leaf (.dec ⟨3, by decide⟩)
def dagNd_51 : DAGTree recordNumRegs := .node 2 dagNd_14 dagNd_18
def dagNd_52 : DAGTree recordNumRegs := .leaf (.inc ⟨1, by decide⟩)
def dagNd_53 : DAGTree recordNumRegs := .leaf (.dec ⟨1, by decide⟩)
def dagNd_54 : DAGTree recordNumRegs := .node 2 dagNd_53 dagNd_18
def dagNd_55 : DAGTree recordNumRegs := .node 4 dagNd_16 dagNd_54
def dagNd_56 : DAGTree recordNumRegs := .node 5 dagNd_55 dagNd_38
def dagNd_57 : DAGTree recordNumRegs := .node 6 dagNd_52 dagNd_56
def dagNd_58 : DAGTree recordNumRegs := .node 8 dagNd_57 dagNd_25
def dagNd_59 : DAGTree recordNumRegs := .node 10 dagNd_51 dagNd_58
def dagNd_60 : DAGTree recordNumRegs := .node 2 dagNd_52 dagNd_21
def dagNd_61 : DAGTree recordNumRegs := .node 3 dagNd_0 dagNd_60
def dagNd_62 : DAGTree recordNumRegs := .node 5 dagNd_61 dagNd_28
def dagNd_63 : DAGTree recordNumRegs := .node 15 dagNd_59 dagNd_62
def dagNd_64 : DAGTree recordNumRegs := .leaf (.dec ⟨4, by decide⟩)
def dagNd_65 : DAGTree recordNumRegs := .node 3 dagNd_64 dagNd_60
def dagNd_66 : DAGTree recordNumRegs := .leaf (.incContinue ⟨4, by decide⟩ 1)
def dagNd_67 : DAGTree recordNumRegs := .node 2 dagNd_1 dagNd_66
def dagNd_68 : DAGTree recordNumRegs := .node 5 dagNd_65 dagNd_67
def dagNd_69 : DAGTree recordNumRegs := .node 15 dagNd_59 dagNd_68
def dagNd_70 : DAGTree recordNumRegs := .node 2 dagNd_52 dagNd_52
def dagNd_71 : DAGTree recordNumRegs := .node 4 dagNd_70 dagNd_70
def dagNd_72 : DAGTree recordNumRegs := .leaf (.decCont1 ⟨7, by decide⟩)
def dagNd_73 : DAGTree recordNumRegs := .node 5 dagNd_71 dagNd_72
def dagNd_74 : DAGTree recordNumRegs := .node 11 dagNd_57 dagNd_73
def dagNd_75 : DAGTree recordNumRegs := .node 19 dagNd_26 dagNd_74
def dagNd_76 : DAGTree recordNumRegs := .node 34 dagNd_69 dagNd_75
def dagNd_77 : DAGTree recordNumRegs := .node 35 dagNd_76 dagNd_52
def dagNd_78 : DAGTree recordNumRegs := .node 50 dagNd_63 dagNd_77
def dagNd_79 : DAGTree recordNumRegs := .node 10 dagNd_45 dagNd_28
def dagNd_80 : DAGTree recordNumRegs := .node 60 dagNd_78 dagNd_79
def dagNd_81 : DAGTree recordNumRegs := .node 3 dagNd_50 dagNd_60
def dagNd_82 : DAGTree recordNumRegs := .node 5 dagNd_81 dagNd_47
def dagNd_83 : DAGTree recordNumRegs := .node 15 dagNd_59 dagNd_82
def dagNd_84 : DAGTree recordNumRegs := .node 49 dagNd_83 dagNd_76
def dagNd_85 : DAGTree recordNumRegs := .node 10 dagNd_45 dagNd_67
def dagNd_86 : DAGTree recordNumRegs := .node 44 dagNd_85 dagNd_76
def dagNd_87 : DAGTree recordNumRegs := .node 93 dagNd_84 dagNd_86
def dagNd_88 : DAGTree recordNumRegs := .node 34 dagNd_83 dagNd_75
def dagNd_89 : DAGTree recordNumRegs := .node 49 dagNd_69 dagNd_88
def dagNd_90 : DAGTree recordNumRegs := .node 49 dagNd_63 dagNd_88
def dagNd_91 : DAGTree recordNumRegs := .node 34 dagNd_63 dagNd_75
def dagNd_92 : DAGTree recordNumRegs := .node 35 dagNd_91 dagNd_52
def dagNd_93 : DAGTree recordNumRegs := .node 36 dagNd_92 dagNd_52
def dagNd_94 : DAGTree recordNumRegs := .node 51 dagNd_69 dagNd_93
def dagNd_95 : DAGTree recordNumRegs := .node 70 dagNd_75 dagNd_94
def dagNd_96 : DAGTree recordNumRegs := .node 89 dagNd_75 dagNd_95
def dagNd_97 : DAGTree recordNumRegs := .node 20 dagNd_52 dagNd_75
def dagNd_98 : DAGTree recordNumRegs := .node 21 dagNd_52 dagNd_97
def dagNd_99 : DAGTree recordNumRegs := .node 31 dagNd_59 dagNd_98
def dagNd_100 : DAGTree recordNumRegs := .node 66 dagNd_92 dagNd_99
def dagNd_101 : DAGTree recordNumRegs := .node 67 dagNd_52 dagNd_100
def dagNd_102 : DAGTree recordNumRegs := .node 36 dagNd_52 dagNd_77
def dagNd_103 : DAGTree recordNumRegs := .node 85 dagNd_90 dagNd_102
def dagNd_104 : DAGTree recordNumRegs := .node 152 dagNd_101 dagNd_103
def dagNd_105 : DAGTree recordNumRegs := .node 54 dagNd_88 dagNd_97
def dagNd_106 : DAGTree recordNumRegs := .node 81 dagNd_83 dagNd_100
def dagNd_107 : DAGTree recordNumRegs := .node 135 dagNd_105 dagNd_106
def dagNd_108 : DAGTree recordNumRegs := .node 185 dagNd_78 dagNd_107
def dagNd_109 : DAGTree recordNumRegs := .node 81 dagNd_69 dagNd_100
def dagNd_110 : DAGTree recordNumRegs := .node 116 dagNd_92 dagNd_109
def dagNd_111 : DAGTree recordNumRegs := .node 150 dagNd_76 dagNd_110
def dagNd_112 : DAGTree recordNumRegs := .node 140 dagNd_96 dagNd_94
def dagNd_113 : DAGTree recordNumRegs := .node 155 dagNd_83 dagNd_112
def dagNd_114 : DAGTree recordNumRegs := .node 51 dagNd_83 dagNd_93
def dagNd_115 : DAGTree recordNumRegs := .node 55 dagNd_98 dagNd_88
def dagNd_116 : DAGTree recordNumRegs := .node 56 dagNd_115 dagNd_52
def dagNd_117 : DAGTree recordNumRegs := .node 105 dagNd_84 dagNd_116
def dagNd_118 : DAGTree recordNumRegs := .node 51 dagNd_90 dagNd_70
def dagNd_119 : DAGTree recordNumRegs := .node 105 dagNd_89 dagNd_116
def dagNd_120 : DAGTree recordNumRegs := .node 156 dagNd_118 dagNd_119
def dagNd_121 : DAGTree recordNumRegs := .node 261 dagNd_117 dagNd_120
def dagNd_122 : DAGTree recordNumRegs := .node 312 dagNd_114 dagNd_121
def dagNd_123 : DAGTree recordNumRegs := .node 101 dagNd_99 dagNd_95
def dagNd_124 : DAGTree recordNumRegs := .node 121 dagNd_123 dagNd_97
def dagNd_125 : DAGTree recordNumRegs := .node 85 dagNd_75 dagNd_100
def dagNd_126 : DAGTree recordNumRegs := .node 104 dagNd_125 dagNd_75
def dagNd_127 : DAGTree recordNumRegs := .node 155 dagNd_114 dagNd_126
def dagNd_128 : DAGTree recordNumRegs := .node 170 dagNd_83 dagNd_127
def dagNd_129 : DAGTree recordNumRegs := .node 205 dagNd_128 dagNd_92
def dagNd_130 : DAGTree recordNumRegs := .node 220 dagNd_83 dagNd_129
def dagNd_131 : DAGTree recordNumRegs := .node 171 dagNd_83 dagNd_120
def dagNd_132 : DAGTree recordNumRegs := .node 391 dagNd_130 dagNd_131
def dagNd_133 : DAGTree recordNumRegs := .node 54 dagNd_75 dagNd_77
def dagNd_134 : DAGTree recordNumRegs := .node 209 dagNd_133 dagNd_127
def dagNd_135 : DAGTree recordNumRegs := .node 240 dagNd_99 dagNd_134
def dagNd_136 : DAGTree recordNumRegs := .node 294 dagNd_133 dagNd_135
def dagNd_137 : DAGTree recordNumRegs := .node 514 dagNd_130 dagNd_136
def dagNd_138 : DAGTree recordNumRegs := .node 50 dagNd_75 dagNd_99
def dagNd_139 : DAGTree recordNumRegs := .leaf (.inc ⟨7, by decide⟩)
def dagNd_140 : DAGTree recordNumRegs := .node 2 dagNd_139 dagNd_21
def dagNd_141 : DAGTree recordNumRegs := .node 3 dagNd_50 dagNd_140
def dagNd_142 : DAGTree recordNumRegs := .node 53 dagNd_138 dagNd_141
def dagNd_143 : DAGTree recordNumRegs := .leaf (.clrDec ⟨1, by decide⟩)
def dagNd_144 : DAGTree recordNumRegs := .node 11 dagNd_11 dagNd_143
def dagNd_145 : DAGTree recordNumRegs := .node 13 dagNd_144 dagNd_19
def dagNd_146 : DAGTree recordNumRegs := .node 2 dagNd_64 dagNd_27
def dagNd_147 : DAGTree recordNumRegs := .node 12 dagNd_146 dagNd_11
def dagNd_148 : DAGTree recordNumRegs := .node 25 dagNd_145 dagNd_147
def dagNd_149 : DAGTree recordNumRegs := .node 78 dagNd_142 dagNd_148
def dagNd_150 : DAGTree recordNumRegs := .node 132 dagNd_105 dagNd_149
def dagNd_151 : DAGTree recordNumRegs := .node 646 dagNd_137 dagNd_150
def dagNd_152 : DAGTree recordNumRegs := .node 1037 dagNd_132 dagNd_151
def dagNd_153 : DAGTree recordNumRegs := .node 1158 dagNd_124 dagNd_152
def dagNd_154 : DAGTree recordNumRegs := .node 1470 dagNd_122 dagNd_153
def dagNd_155 : DAGTree recordNumRegs := .node 1524 dagNd_105 dagNd_154
def dagNd_156 : DAGTree recordNumRegs := .node 1679 dagNd_113 dagNd_155
def dagNd_157 : DAGTree recordNumRegs := .node 1829 dagNd_111 dagNd_156
def dagNd_158 : DAGTree recordNumRegs := .node 2014 dagNd_108 dagNd_157
def dagNd_159 : DAGTree recordNumRegs := .node 2166 dagNd_104 dagNd_158
def dagNd_160 : DAGTree recordNumRegs := .node 2255 dagNd_96 dagNd_159
def dagNd_161 : DAGTree recordNumRegs := .node 2304 dagNd_90 dagNd_160
def dagNd_162 : DAGTree recordNumRegs := .node 2353 dagNd_89 dagNd_161
def dagNd_163 : DAGTree recordNumRegs := .node 2446 dagNd_87 dagNd_162
def dagNd_164 : DAGTree recordNumRegs := .node 2506 dagNd_80 dagNd_163
def dagNd_165 : DAGTree recordNumRegs := .node 2507 dagNd_50 dagNd_164
def dagNd_166 : DAGTree recordNumRegs := .node 25 dagNd_11 dagNd_69
def dagNd_167 : DAGTree recordNumRegs := .node 27 dagNd_54 dagNd_166
def dagNd_168 : DAGTree recordNumRegs := .node 71 dagNd_86 dagNd_167
def dagNd_169 : DAGTree recordNumRegs := .node 2578 dagNd_165 dagNd_168
def dagNd_170 : DAGTree recordNumRegs := .leaf (.continueTo 3)
def dagNd_171 : DAGTree recordNumRegs := .node 2579 dagNd_169 dagNd_170
def dagNd_172 : DAGTree recordNumRegs := .node 2580 dagNd_50 dagNd_171
def dagNd_173 : DAGTree recordNumRegs := .node 7 dagNd_54 dagNd_62
def dagNd_174 : DAGTree recordNumRegs := .node 2587 dagNd_172 dagNd_173
def dagNd_175 : DAGTree recordNumRegs := .node 2604 dagNd_49 dagNd_174
def dagNd_176 : DAGTree recordNumRegs := .node 2605 dagNd_175 dagNd_21
def dagNd_177 : DAGTree recordNumRegs := .node 2626 dagNd_30 dagNd_176

def recordTree : DAGTree recordNumRegs := dagNd_177

abbrev recordProgLen : ℕ := 2626

theorem recordTree_size : recordTree.size = recordProgLen := by decide +kernel
theorem recordTree_wellFormed : recordTree.wellFormed = true := by decide +kernel

def recordPhysReg (r : Fin recordNumRegs) : Fin recordNumRegs :=
  match r with
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨1, by decide⟩
  | ⟨8, _⟩ => ⟨3, by decide⟩

def recordInvPhysReg (r : Fin recordNumRegs) : Fin recordNumRegs :=
  match r with
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨6, by decide⟩

theorem recordPerm_inv1 :
    (List.finRange recordNumRegs).all (fun r => decide (recordInvPhysReg (recordPhysReg r) = r)) =
      true := by decide +kernel
theorem recordPerm_inv2 :
    (List.finRange recordNumRegs).all (fun r => decide (recordPhysReg (recordInvPhysReg r) = r)) =
      true := by decide +kernel

def recordLogicalProg : RMProg recordNumRegs recordProgLen :=
  fun pc => recordTree.toRMProg id (pc.cast recordTree_size.symm)

def recordProg : RMProg recordNumRegs recordProgLen :=
  fun pc => recordTree.toRMProg recordPhysReg (pc.cast recordTree_size.symm)

def recordInlineProg : RMProg recordNumRegs recordProgLen :=
  fun pc => recordTree.toRMProgInline recordPhysReg (pc.cast recordTree_size.symm)

def recordSitePath (pc : Fin recordProgLen) : List Bool :=
  recordTree.sitePath (pc.cast recordTree_size.symm)

def recordLive (_pc : Fin recordProgLen) : Bool :=
  true

end ZfcIndependentTm.VMCorrectness
