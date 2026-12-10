/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_spec (f : ℕ → Bool) :
    ∀ (n : ℕ), allBelow f n = true → ∀ (i : ℕ), i < n → f i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allBelow_spec f k h.2 i hlt
    · exact h.1

theorem allBelow2_spec (f : ℕ → ℕ → Bool) (n1 n2 : ℕ)
    (h : allBelow (fun i => allBelow (f i) n2) n1 = true)
    {i1 i2 : ℕ} (h1 : i1 < n1) (h2 : i2 < n2) : f i1 i2 = true :=
  allBelow_spec (f i1) n2 (allBelow_spec _ n1 h i1 h1) i2 h2

theorem allBelow3_spec (f : ℕ → ℕ → ℕ → Bool) (n1 n2 n3 : ℕ)
    (h : allBelow (fun i => allBelow (fun j => allBelow (f i j) n3) n2) n1 = true)
    {i1 i2 i3 : ℕ} (h1 : i1 < n1) (h2 : i2 < n2) (h3 : i3 < n3) : f i1 i2 i3 = true :=
  allBelow_spec (f i1 i2) n3 (allBelow2_spec (fun i j => allBelow (f i j) n3) n1 n2 h h1 h2) i3 h3

theorem bimp_spec {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h
  exact h

/-- Four head modes of `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` (`797:`1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF`). -/
inductive SegMode where
  | mDR
  | mFR
  | mBL
  | mEL
deriving DecidableEq, Repr

/-- Parameterized one-run word `1^(a+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | a + 1 => 1 :: oWord a

/-- Right half-tape interior word `0 :: 1^(a+1)`. -/
@[simp]
def oneWord (a : ℕ) : List (Fin 2) := 0 :: oWord a

@[simp]
def encOne : List ℕ → zB
  | [] => default
  | a :: Os => oneWord a +> encOne Os

@[simp]
def encLeft : ℕ → List ℕ → zB
  | 0, Os => encOne Os
  | b + 1, Os => (1 : Fin 2) >> encLeft b Os

/-- Left half-tape zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encZero : List ℕ → zB
  | [] => default
  | k :: Z => zWord k +> encZero Z

@[simp]
def push0Z : List ℕ → List ℕ
  | [] => []
  | k :: Z => (k + 1) :: Z

@[simp]
def prependZeros : ℕ → List ℕ → List ℕ
  | 0, Z => Z
  | k + 1, Z => 0 :: prependZeros k Z

@[simp]
def iterPush0Z : ℕ → List ℕ → List ℕ
  | 0, Z => Z
  | k + 1, Z => push0Z (iterPush0Z k Z)

abbrev SegState := SegMode × ℕ × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def dSucc (x : ℕ) : ℕ :=
  bif Nat.ble x 14 then x + 1 else 10

theorem dSucc_lt (x : ℕ) : dSucc x < 16 := by
  unfold dSucc
  cases h : Nat.ble x 14
  · simp only [cond_false]; decide
  · simp only [cond_true]
    have hle := Nat.le_of_ble_eq_true h
    omega

@[simp]
def dCap : ℕ → ℕ
  | 0 => 0
  | d + 1 => dSucc (dCap d)

theorem dCap_lt : ∀ d : ℕ, dCap d < 16
  | 0 => by decide
  | d + 1 => dSucc_lt (dCap d)

def symOs (dc : ℕ) : ℕ :=
  bif Nat.beq dc 0 then 0
  else bif Nat.beq (dc % 6) 0 then 1
  else bif Nat.beq (dc % 6) 2 then 2
  else bif Nat.beq (dc % 6) 3 then 3
  else 4

def zSymSucc (x : ℕ) : ℕ :=
  bif Nat.ble x 12 then x + 1 else 8

theorem zSymSucc_lt (x : ℕ) : zSymSucc x < 14 := by
  unfold zSymSucc
  cases h : Nat.ble x 12
  · simp only [cond_false]; decide
  · simp only [cond_true]
    have hle := Nat.le_of_ble_eq_true h
    omega

@[simp]
def zSym : ℕ → ℕ
  | 0 => 0
  | z + 1 => zSymSucc (zSym z)

theorem zSym_lt : ∀ z : ℕ, zSym z < 14
  | 0 => by decide
  | z + 1 => zSymSucc_lt (zSym z)

def stepOsRow (sym : ℕ) : ℕ :=
  bif Nat.ble sym 1 then
    bif Nat.beq sym 0 then 11650509189930 else 11288319378506
  else
    bif Nat.ble sym 2 then
      11361620153690
    else
      bif Nat.beq sym 3 then 11728124029601 else 11728124029610

def stepOs (sym qo : ℕ) : ℕ := ((stepOsRow sym) >>> (qo * 4)) &&& 15

def stepZRow (sym : ℕ) : ℕ :=
  bif Nat.ble sym 6 then
    bif Nat.ble sym 2 then
      bif Nat.ble sym 0 then
        85759358697542768125335620543526097966908596283110924455094407197028296323847482292156279856542035406740980569909773526440259305454934668290703034488135998950165958386971368030849
      else
        bif Nat.beq sym 1 then 85257030895616056188232124015536197127131830289319053657546689571935235316034670468191750904295955712321324190429903405886823563631541396528294788528048875630212988558328919819010 else 85265007787934432850996474183075422634817138854531847496079781433272810467810980447558807765499338412182547435447544803851327860627826562623035751774727467151399145134083341091203
    else
      bif Nat.ble sym 4 then
        bif Nat.beq sym 3 then 85272978883446524987879361302351143727053145468608625758478064453174752933327187639792043571930978121470303816139219496464045395614101890827271656084786644829623415107904884507012 else 85280955775764901650643711469890371004440635146195125485129717921691824458468998677839398993411522910674789773538515686129133040849550753875281967654625644682366721486748179038595
      else
        bif Nat.beq sym 5 then 85288932668083278313402007642665260400289139952337289848414553300447779734830765856675290138200554663433345031537202522620705811137010565105122844141283428875292436475499748065667 else 85296909560401654976169817235784105307327289255186352077346298299024067536466178875747484007346758497700657611367950612162546412516415480043217925922476869682688311376646174474627
  else
    bif Nat.ble sym 9 then
      bif Nat.ble sym 7 then
        85304886452720031638935897116113140121421866831361432876160423366723931242597292651140350108428021953511832496320142110240701953697284921579812243104663827469271429930084444995971
      else
        bif Nat.beq sym 8 then 85312863345038408301702841852837079981988230270873504390033358399862006996480556048372880093541755598551076228711611904050700024977422099817156942586354026766260926657376793461123 else 85272978883446524987868118169217380679156413073313146820668683234171628227064239062210230167973087373354857566754262935000709668576736208630433445177903030281313443020915051135363
    else
      bif Nat.ble sym 11 then
        bif Nat.beq sym 10 then 85320840237356784964469786589561019842554593710385575903906293433000082750363819445605410078655489243590319961103081697860698096257559278054501642068044226063250423384669141926275 else 85288932668083278313402007642665260400289139952337289848414553300447779734830765856675290138200554663433345031537202522620705811137010565105122844141283428875292436475499748065667
      else
        bif Nat.beq sym 12 then 85328817129675161627236731326284959703120957149897647417779228466138158504247082842837940063769222888629563693494551491670696167537696456291846341549734425360239920111961490391427 else 85304886452720031638935897116113140121421866831361432876160423366723931242597292651140350108428021953511832496320142110240701953697284921579812243104663827469271429930084444995971

def stepZ (sym qz : ℕ) : ℕ := ((stepZRow sym) >>> (qz * 7)) &&& 127

def nfTag (qz : ℕ) : ℕ := (37218885826280411410148581504219992453751977991914474385803982366713710168264 >>> (qz * 3)) &&& 7
def maskSweepBL (qz : ℕ) : ℕ := (5988137504697925408428406164968470624378464694109258096059187884527460309452308172180480301023890289765945033284531662006808697220146614049746125790253693441012548286897764106945879880324312016759056590176915427799956202209677353080212565018410169481302802233526886630410200393516729617538590341714366756489619436492873764277748700493269004501821352677568185385597700983683817991150769279309507210248968 >>> (qz * 16)) &&& 2047
def maskAfterDR (qz : ℕ) : ℕ := (5988046134365084846070992912335168521712725942893203031944577302948956859274945353541518167956911164311844191310497019957011553050571264617515351266746178049953136913735733853741463698641198690483465290615037051676527321243193877659577967295684976918124751580824124876233344619002273496710377942575096844538723067573569013045645916305679293472411278394615425844245468965149425219082717884083505979719680 >>> (qz * 16)) &&& 2047
def maskAfterFR (qz : ℕ) : ℕ := (8061134813471454564702450331367746071149403778627342561766997678375335086092878420395251383487746446011791033805802098440513806166815233150159876332811065878323277396448171627961906972381900201589226493558988165700280629712961233386075758476235384077400045894238208 >>> (qz * 16)) &&& 2047

def preOs (k : ℕ) : ℕ :=
  bif Nat.ble k 4 then
    bif Nat.ble k 1 then
      bif Nat.beq k 0 then 0 else 46768052394588893383151739947035171329746782912512
    else
      bif Nat.ble k 2 then
        2
      else
        bif Nat.beq k 3 then 12 else 5564297263891185754628511870497598440734720
  else
    bif Nat.ble k 7 then
      bif Nat.ble k 5 then
        23338354271127855975381385852475559130371685613568
      else
        bif Nat.beq k 6 then 16 else 32
    else
      bif Nat.ble k 8 then
        320
      else
        bif Nat.beq k 9 then 640 else 95710864891888039634146970316466301375213478227213313

def maskFront (m : SegMode) (qz : ℕ) : ℕ :=
  match m with
  | .mDR =>
    bif Nat.ble qz 41 then
      bif Nat.ble qz 20 then
        bif Nat.ble qz 9 then
          bif Nat.ble qz 4 then
            bif Nat.ble qz 1 then
              bif Nat.beq qz 0 then 0 else 1298074369073980362901501152608256
            else
              0
          else
            0
        else
          bif Nat.ble qz 14 then
            bif Nat.ble qz 11 then
              bif Nat.beq qz 10 then 8778913153024 else 0
            else
              bif Nat.ble qz 12 then
                0
              else
                bif Nat.beq qz 13 then 0 else 154440273455777655983857664
          else
            bif Nat.ble qz 17 then
              0
            else
              bif Nat.ble qz 18 then
                36821430553381175296
              else
                bif Nat.beq qz 19 then 154440273455777655983857664 else 0
      else
        bif Nat.ble qz 30 then
          0
        else
          bif Nat.ble qz 35 then
            bif Nat.ble qz 32 then
              bif Nat.beq qz 31 then 154440273455777655983857664 else 0
            else
              bif Nat.ble qz 33 then
                0
              else
                bif Nat.beq qz 34 then 47796983778916445725409059529800736001535681186250752 else 154440310277217022637522944
          else
            bif Nat.ble qz 38 then
              bif Nat.ble qz 36 then
                47796960942950645488027577919695962785206663932436480
              else
                bif Nat.beq qz 37 then 0 else 1298074369073980362901501152608256
            else
              bif Nat.ble qz 39 then
                34231646596686529907089297083995410623880912896
              else
                bif Nat.beq qz 40 then 154440273455768877070311424 else 0
    else
      bif Nat.ble qz 62 then
        bif Nat.ble qz 51 then
          bif Nat.ble qz 46 then
            bif Nat.ble qz 43 then
              bif Nat.beq qz 42 then 0 else 47796983778916445725409059529800736001535681186250752
            else
              bif Nat.ble qz 44 then
                154440273455786469256347648
              else
                bif Nat.beq qz 45 then 8778913153024 else 154440273455777655983857664
          else
            0
        else
          bif Nat.ble qz 56 then
            bif Nat.ble qz 53 then
              bif Nat.beq qz 52 then 0 else 154440273455768877070704640
            else
              bif Nat.ble qz 54 then
                0
              else
                bif Nat.beq qz 55 then 0 else 154440273455777655983857664
          else
            bif Nat.ble qz 59 then
              bif Nat.ble qz 57 then
                8778913153024
              else
                bif Nat.beq qz 58 then 8778913153024 else 0
            else
              bif Nat.ble qz 60 then
                8778913153024
              else
                0
      else
        bif Nat.ble qz 73 then
          bif Nat.ble qz 67 then
            bif Nat.ble qz 64 then
              bif Nat.beq qz 63 then 8778913153024 else 154440273455768877070704640
            else
              bif Nat.ble qz 65 then
                0
              else
                bif Nat.beq qz 66 then 154440273455768877070704640 else 0
          else
            bif Nat.ble qz 70 then
              bif Nat.ble qz 68 then
                0
              else
                bif Nat.beq qz 69 then 0 else 154440273455777655983857664
            else
              8778913153024
        else
          bif Nat.ble qz 78 then
            bif Nat.ble qz 75 then
              bif Nat.beq qz 74 then 8778913153024 else 154440273455777655983857664
            else
              154440273455777655983857664
          else
            bif Nat.ble qz 81 then
              154440273455777655983857664
            else
              bif Nat.ble qz 82 then
                154440273455777655983857664
              else
                bif Nat.beq qz 83 then 154440273455777655983857664 else 0
  | .mFR =>
    bif Nat.ble qz 41 then
      bif Nat.ble qz 20 then
        bif Nat.ble qz 9 then
          bif Nat.ble qz 4 then
            bif Nat.ble qz 1 then
              0
            else
              bif Nat.ble qz 2 then
                4076863488
              else
                0
          else
            0
        else
          bif Nat.ble qz 14 then
            bif Nat.ble qz 11 then
              bif Nat.beq qz 10 then 0 else 35019990702432976896
            else
              0
          else
            bif Nat.ble qz 17 then
              bif Nat.ble qz 15 then
                35019990706719555584
              else
                0
            else
              bif Nat.ble qz 18 then
                0
              else
                bif Nat.beq qz 19 then 0 else 23338354271131841063220311332715530285017951371264
      else
        bif Nat.ble qz 30 then
          0
        else
          bif Nat.ble qz 35 then
            bif Nat.ble qz 32 then
              bif Nat.beq qz 31 then 0 else 23338354271131841063220311332715530285017951373312
            else
              0
          else
            bif Nat.ble qz 38 then
              bif Nat.ble qz 36 then
                0
              else
                bif Nat.beq qz 37 then 4286578688 else 0
            else
              bif Nat.ble qz 39 then
                0
              else
                bif Nat.beq qz 40 then 0 else 4085252096
    else
      bif Nat.ble qz 62 then
        bif Nat.ble qz 51 then
          0
        else
          bif Nat.ble qz 56 then
            bif Nat.ble qz 53 then
              0
            else
              bif Nat.ble qz 54 then
                4286580736
              else
                0
          else
            0
      else
        bif Nat.ble qz 73 then
          bif Nat.ble qz 67 then
            bif Nat.ble qz 64 then
              0
            else
              bif Nat.ble qz 65 then
                4286578688
              else
                0
          else
            bif Nat.ble qz 70 then
              bif Nat.ble qz 68 then
                0
              else
                bif Nat.beq qz 69 then 2048 else 0
            else
              0
        else
          0
  | .mBL =>
    bif Nat.ble qz 41 then
      bif Nat.ble qz 20 then
        bif Nat.ble qz 9 then
          bif Nat.ble qz 4 then
            bif Nat.ble qz 1 then
              bif Nat.beq qz 0 then 46768052394588893382517914722331346402314488382216 else 972
            else
              bif Nat.ble qz 2 then
                17979214137393152
              else
                0
          else
            0
        else
          bif Nat.ble qz 14 then
            bif Nat.ble qz 11 then
              bif Nat.beq qz 10 then 70106412230014013249718880428022600957704032747520 else 0
            else
              bif Nat.ble qz 12 then
                75410289773324647007180
              else
                bif Nat.beq qz 13 then 17979214137393152 else 70106412230014013249718880428022600957708109611008
          else
            bif Nat.ble qz 17 then
              bif Nat.ble qz 15 then
                16714671189788344681195945841794634093690880
              else
                0
            else
              bif Nat.ble qz 18 then
                1022
              else
                bif Nat.beq qz 19 then 70106412230014013249718880428022600957708109611008 else 16714671189788344681195945841794634093691852
      else
        bif Nat.ble qz 30 then
          bif Nat.ble qz 25 then
            bif Nat.ble qz 22 then
              bif Nat.beq qz 21 then 75410289773324647007180 else 70106423380387939146877806995456572254739685704456
            else
              bif Nat.ble qz 23 then
                75410307752547374334728
              else
                bif Nat.beq qz 24 then 70106412230014013249718880428022600957704032748492 else 46768052394588893383151740022445461103062839984904
          else
            bif Nat.ble qz 27 then
              bif Nat.beq qz 26 then 16714671189788344681195945841794634093691852 else 75410289773324647006988
            else
              bif Nat.ble qz 28 then
                75410289773333236941576
              else
                bif Nat.beq qz 29 then 46768052394588893383151740022445461103062839984904 else 0
        else
          bif Nat.ble qz 35 then
            bif Nat.ble qz 32 then
              bif Nat.beq qz 31 then 70106412230014013249718880428022600957716699545600 else 16714671189788344681195945841794634093691852
            else
              bif Nat.ble qz 33 then
                75410289773324647007180
              else
                1022
          else
            bif Nat.ble qz 38 then
              bif Nat.ble qz 36 then
                972
              else
                bif Nat.beq qz 37 then 16714671189788344681195945841794634093690880 else 972
            else
              bif Nat.ble qz 39 then
                1022
              else
                bif Nat.beq qz 40 then 972 else 11150372599265311570918974881755223537221632
    else
      bif Nat.ble qz 62 then
        bif Nat.ble qz 51 then
          bif Nat.ble qz 46 then
            bif Nat.ble qz 43 then
              bif Nat.beq qz 42 then 0 else 1022
            else
              bif Nat.ble qz 44 then
                972
              else
                bif Nat.beq qz 45 then 70106412230014013249718880428022600957704032747520 else 70106412230014013249718880428022600957708109611008
          else
            0
        else
          bif Nat.ble qz 56 then
            bif Nat.ble qz 53 then
              bif Nat.beq qz 52 then 0 else 70106412230014013249718880428022600957716699545600
            else
              bif Nat.ble qz 54 then
                16714671189788344681195945841794634093690880
              else
                bif Nat.beq qz 55 then 0 else 70106412230014013249718880428022600957716699545600
          else
            bif Nat.ble qz 59 then
              bif Nat.ble qz 57 then
                70106412230014013249718880428022600957704032747520
              else
                bif Nat.beq qz 58 then 70106412230014013249718880428022600957704032747520 else 0
            else
              bif Nat.ble qz 60 then
                70106412230014013249718880428022600957704032747520
              else
                0
      else
        bif Nat.ble qz 73 then
          bif Nat.ble qz 67 then
            bif Nat.ble qz 64 then
              bif Nat.beq qz 63 then 70106412230014013249718880428022600957704032747520 else 70106412230014013249718880428022600957708109611008
            else
              bif Nat.ble qz 65 then
                16714671189788344681195945841794634093690880
              else
                bif Nat.beq qz 66 then 70106412230014013249718880428022600957716699545600 else 0
          else
            bif Nat.ble qz 70 then
              bif Nat.ble qz 68 then
                8589934592
              else
                bif Nat.beq qz 69 then 0 else 70106412230014013249718880428022600957708109611008
            else
              70106412230014013249718880428022600957704032747520
        else
          bif Nat.ble qz 78 then
            bif Nat.ble qz 75 then
              bif Nat.beq qz 74 then 70106412230014013249718880428022600957704032747520 else 70106412230014013249718880428022600957708109611008
            else
              70106412230014013249718880428022600957708109611008
          else
            bif Nat.ble qz 81 then
              70106412230014013249718880428022600957708109611008
            else
              bif Nat.ble qz 82 then
                70106412230014013249718880428022600957708109611008
              else
                bif Nat.beq qz 83 then 70106412230014013249718880428022600957708109611008 else 0
  | .mEL =>
    bif Nat.ble qz 41 then
      bif Nat.ble qz 20 then
        bif Nat.ble qz 9 then
          bif Nat.ble qz 4 then
            bif Nat.ble qz 1 then
              bif Nat.beq qz 0 then 17099604835172352 else 1990656
            else
              bif Nat.ble qz 2 then
                0
              else
                bif Nat.beq qz 3 then 0 else 4286578688
          else
            bif Nat.ble qz 6 then
              0
            else
              bif Nat.ble qz 7 then
                0
              else
                bif Nat.beq qz 8 then 1990656 else 0
        else
          bif Nat.ble qz 14 then
            0
          else
            bif Nat.ble qz 17 then
              bif Nat.ble qz 15 then
                0
              else
                bif Nat.beq qz 16 then 23338354271131841063220311332680510294315518394368 else 2093056
            else
              bif Nat.ble qz 18 then
                0
              else
                17099604835172352
      else
        bif Nat.ble qz 30 then
          bif Nat.ble qz 25 then
            bif Nat.ble qz 22 then
              bif Nat.beq qz 21 then 17979214137393152 else 23338354271131841063220311332680510294315518394368
            else
              bif Nat.ble qz 23 then
                17979214137393152
              else
                bif Nat.beq qz 24 then 23338354271131841063220311332680510294315518394368 else 17099609121753088
          else
            bif Nat.ble qz 27 then
              bif Nat.beq qz 26 then 17099604835172352 else 17979214137393152
            else
              bif Nat.ble qz 28 then
                17979214137393152
              else
                bif Nat.beq qz 29 then 17099604835174400 else 0
        else
          bif Nat.ble qz 35 then
            bif Nat.ble qz 32 then
              bif Nat.beq qz 31 then 17099604837265408 else 17099604835172352
            else
              bif Nat.ble qz 33 then
                17979214137395200
              else
                bif Nat.beq qz 34 then 2093056 else 1990656
          else
            bif Nat.ble qz 38 then
              bif Nat.ble qz 36 then
                1990656
              else
                bif Nat.beq qz 37 then 0 else 2093056
            else
              bif Nat.ble qz 39 then
                1990656
              else
                bif Nat.beq qz 40 then 2093056 else 0
    else
      bif Nat.ble qz 62 then
        bif Nat.ble qz 51 then
          bif Nat.ble qz 46 then
            bif Nat.ble qz 43 then
              bif Nat.beq qz 42 then 2658455991569831745843642921866231808 else 1990656
            else
              bif Nat.ble qz 44 then
                1990656
              else
                bif Nat.beq qz 45 then 0 else 47796960942950645488027577919695962802332639866908672
          else
            0
        else
          bif Nat.ble qz 56 then
            bif Nat.ble qz 53 then
              0
            else
              bif Nat.ble qz 54 then
                0
              else
                bif Nat.beq qz 55 then 2048 else 47796960942950645488027577919695962802332639866908673
          else
            bif Nat.ble qz 59 then
              bif Nat.ble qz 57 then
                1990656
              else
                bif Nat.beq qz 58 then 1990656 else 2093056
            else
              bif Nat.ble qz 60 then
                2093056
              else
                bif Nat.beq qz 61 then 1994752 else 1990656
      else
        bif Nat.ble qz 73 then
          bif Nat.ble qz 67 then
            bif Nat.ble qz 64 then
              bif Nat.beq qz 63 then 17099604835172352 else 0
            else
              0
          else
            bif Nat.ble qz 70 then
              bif Nat.ble qz 68 then
                0
              else
                bif Nat.beq qz 69 then 0 else 2093056
            else
              bif Nat.ble qz 71 then
                17099604835172352
              else
                bif Nat.beq qz 72 then 17099604835172352 else 0
        else
          bif Nat.ble qz 78 then
            bif Nat.ble qz 75 then
              bif Nat.beq qz 74 then 0 else 47796960942950645488027577919695962802332639866908672
            else
              bif Nat.ble qz 76 then
                2093056
              else
                bif Nat.beq qz 77 then 2093057 else 0
          else
            bif Nat.ble qz 81 then
              bif Nat.ble qz 79 then
                1
              else
                bif Nat.beq qz 80 then 17099604837265408 else 47796960942950645488027577919695962802332639866908672
            else
              bif Nat.ble qz 82 then
                17099604835172352
              else
                bif Nat.beq qz 83 then 47796960942950645488027577919695962802332639866908672 else 0

def shiftD1DR (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            bif Nat.beq qz 0 then 0 else 46768052394588893383151740022445461103062839984904
          else
            0
        else
          0
      else
        bif Nat.ble qz 14 then
          bif Nat.ble qz 11 then
            bif Nat.beq qz 10 then 4286578688 else 0
          else
            bif Nat.ble qz 12 then
              0
            else
              bif Nat.beq qz 13 then 0 else 75410289773328933585868
        else
          bif Nat.ble qz 17 then
            0
          else
            bif Nat.ble qz 18 then
              17979214137393152
            else
              bif Nat.beq qz 19 then 75410289773328933585868 else 0
    else
      bif Nat.ble qz 30 then
        0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            bif Nat.beq qz 31 then 75410289773328933585868 else 0
          else
            bif Nat.ble qz 33 then
              0
            else
              bif Nat.beq qz 34 then 70106423380387939146877806995456572254739685704456 else 75410307752547374334728
        else
          bif Nat.ble qz 38 then
            bif Nat.ble qz 36 then
              70106412230014013249718880428022600957704032748492
            else
              bif Nat.beq qz 37 then 0 else 46768052394588893383151740022445461103062839984904
          else
            bif Nat.ble qz 39 then
              16714671189788344681195945841794634093691852
            else
              bif Nat.beq qz 40 then 75410289773324647006988 else 0
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        bif Nat.ble qz 46 then
          bif Nat.ble qz 43 then
            bif Nat.beq qz 42 then 0 else 70106423380387939146877806995456572254739685704456
          else
            bif Nat.ble qz 44 then
              75410289773333236941576
            else
              bif Nat.beq qz 45 then 4286578688 else 75410289773328933585868
        else
          0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            bif Nat.beq qz 52 then 0 else 75410289773324647007180
          else
            bif Nat.ble qz 54 then
              0
            else
              bif Nat.beq qz 55 then 0 else 75410289773328933585868
        else
          bif Nat.ble qz 59 then
            bif Nat.ble qz 57 then
              4286578688
            else
              bif Nat.beq qz 58 then 4286578688 else 0
          else
            bif Nat.ble qz 60 then
              4286578688
            else
              0
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            bif Nat.beq qz 63 then 4286578688 else 75410289773324647007180
          else
            bif Nat.ble qz 65 then
              0
            else
              bif Nat.beq qz 66 then 75410289773324647007180 else 0
        else
          bif Nat.ble qz 70 then
            bif Nat.ble qz 68 then
              0
            else
              bif Nat.beq qz 69 then 0 else 75410289773328933585868
          else
            4286578688
      else
        bif Nat.ble qz 78 then
          bif Nat.ble qz 75 then
            bif Nat.beq qz 74 then 4286578688 else 75410289773328933585868
          else
            75410289773328933585868
        else
          bif Nat.ble qz 81 then
            75410289773328933585868
          else
            bif Nat.ble qz 82 then
              75410289773328933585868
            else
              bif Nat.beq qz 83 then 75410289773328933585868 else 0

def shiftD1FR (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            0
          else
            bif Nat.ble qz 2 then
              1990656
            else
              0
        else
          0
      else
        bif Nat.ble qz 14 then
          bif Nat.ble qz 11 then
            bif Nat.beq qz 10 then 0 else 17099604835172352
          else
            0
        else
          bif Nat.ble qz 17 then
            bif Nat.ble qz 15 then
              17099604837265408
            else
              0
          else
            bif Nat.ble qz 18 then
              0
            else
              bif Nat.beq qz 19 then 0 else 47796960942950645488027577919695962802332639866908672
    else
      bif Nat.ble qz 30 then
        0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            bif Nat.beq qz 31 then 0 else 47796960942950645488027577919695962802332639866908673
          else
            0
        else
          bif Nat.ble qz 38 then
            bif Nat.ble qz 36 then
              0
            else
              bif Nat.beq qz 37 then 2093056 else 0
          else
            bif Nat.ble qz 39 then
              0
            else
              bif Nat.beq qz 40 then 0 else 1994752
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            0
          else
            bif Nat.ble qz 54 then
              2093057
            else
              0
        else
          0
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            0
          else
            bif Nat.ble qz 65 then
              2093056
            else
              0
        else
          bif Nat.ble qz 70 then
            bif Nat.ble qz 68 then
              0
            else
              bif Nat.beq qz 69 then 1 else 0
          else
            0
      else
        0

def shiftD1EL (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            bif Nat.beq qz 0 then 8349416423424 else 972
          else
            bif Nat.ble qz 2 then
              0
            else
              bif Nat.beq qz 3 then 0 else 2093056
        else
          bif Nat.ble qz 6 then
            0
          else
            bif Nat.ble qz 7 then
              0
            else
              bif Nat.beq qz 8 then 972 else 0
      else
        bif Nat.ble qz 14 then
          0
        else
          bif Nat.ble qz 17 then
            bif Nat.ble qz 15 then
              0
            else
              bif Nat.beq qz 16 then 47796960942950645488027577919695962785233035031736320 else 1022
          else
            bif Nat.ble qz 18 then
              0
            else
              8349416423424
    else
      bif Nat.ble qz 30 then
        bif Nat.ble qz 25 then
          bif Nat.ble qz 22 then
            bif Nat.beq qz 21 then 8778913153024 else 47796960942950645488027577919695962785233035031736320
          else
            bif Nat.ble qz 23 then
              8778913153024
            else
              bif Nat.beq qz 24 then 47796960942950645488027577919695962785233035031736320 else 8349418516481
        else
          bif Nat.ble qz 27 then
            bif Nat.beq qz 26 then 8349416423424 else 8778913153024
          else
            bif Nat.ble qz 28 then
              8778913153024
            else
              bif Nat.beq qz 29 then 8349416423425 else 0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            bif Nat.beq qz 31 then 8349416424446 else 8349416423424
          else
            bif Nat.ble qz 33 then
              8778913153025
            else
              bif Nat.beq qz 34 then 1022 else 972
        else
          bif Nat.ble qz 38 then
            bif Nat.ble qz 36 then
              972
            else
              bif Nat.beq qz 37 then 0 else 1022
          else
            bif Nat.ble qz 39 then
              972
            else
              bif Nat.beq qz 40 then 1022 else 0
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        bif Nat.ble qz 46 then
          bif Nat.ble qz 43 then
            bif Nat.beq qz 42 then 1298074214633706907150216270442496 else 972
          else
            bif Nat.ble qz 44 then
              972
            else
              bif Nat.beq qz 45 then 0 else 70106412230014013249718880428022600966066325685246
        else
          0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            0
          else
            bif Nat.ble qz 54 then
              0
            else
              bif Nat.beq qz 55 then 1 else 70106412230014013249718880428022600966066325685246
        else
          bif Nat.ble qz 59 then
            bif Nat.ble qz 57 then
              972
            else
              bif Nat.beq qz 58 then 972 else 1022
          else
            bif Nat.ble qz 60 then
              1022
            else
              bif Nat.beq qz 61 then 974 else 972
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            bif Nat.beq qz 63 then 8349416423424 else 0
          else
            0
        else
          bif Nat.ble qz 70 then
            bif Nat.ble qz 68 then
              0
            else
              bif Nat.beq qz 69 then 0 else 1022
          else
            bif Nat.ble qz 71 then
              8349416423424
            else
              bif Nat.beq qz 72 then 8349416423424 else 0
      else
        bif Nat.ble qz 78 then
          bif Nat.ble qz 75 then
            bif Nat.beq qz 74 then 0 else 70106412230014013249718880428022600966066325685246
          else
            bif Nat.ble qz 76 then
              1022
            else
              bif Nat.beq qz 77 then 1022 else 0
        else
          bif Nat.ble qz 81 then
            bif Nat.ble qz 79 then
              0
            else
              bif Nat.beq qz 80 then 8349416424446 else 70106412230014013249718880428022600966066325685246
          else
            bif Nat.ble qz 82 then
              8349416423424
            else
              bif Nat.beq qz 83 then 70106412230014013249718880428022600966066325685246 else 0

def shiftD2DR (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            bif Nat.beq qz 0 then 0 else 22835963083295358097242060557834697804229902336
          else
            0
        else
          0
      else
        bif Nat.ble qz 14 then
          bif Nat.ble qz 11 then
            bif Nat.beq qz 10 then 2093056 else 0
          else
            bif Nat.ble qz 12 then
              0
            else
              bif Nat.beq qz 13 then 0 else 36821430553383268352
        else
          bif Nat.ble qz 17 then
            0
          else
            bif Nat.ble qz 18 then
              8778913153024
            else
              bif Nat.beq qz 19 then 36821430553383268352 else 0
    else
      bif Nat.ble qz 30 then
        0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            bif Nat.beq qz 31 then 36821430553383268352 else 0
          else
            bif Nat.ble qz 33 then
              0
            else
              bif Nat.beq qz 34 then 47796983778921890241981720330582516875107039145099264 else 36821439332298522624
        else
          bif Nat.ble qz 38 then
            bif Nat.ble qz 36 then
              34231646596686529907089297083995410623878922240
            else
              bif Nat.beq qz 37 then 0 else 22835963083295358097242060557834697804229902336
          else
            bif Nat.ble qz 39 then
              47796949547278010497475197609329685082758181671665664
            else
              bif Nat.beq qz 40 then 36821430553381175296 else 0
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        bif Nat.ble qz 46 then
          bif Nat.ble qz 43 then
            bif Nat.beq qz 42 then 0 else 47796983778921890241981720330582516875107039145099264
          else
            bif Nat.ble qz 44 then
              36821430553385369600
            else
              bif Nat.beq qz 45 then 2093056 else 36821430553383268352
        else
          0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            bif Nat.beq qz 52 then 0 else 36821430553381175296
          else
            bif Nat.ble qz 54 then
              0
            else
              bif Nat.beq qz 55 then 0 else 36821430553383268352
        else
          bif Nat.ble qz 59 then
            bif Nat.ble qz 57 then
              2093056
            else
              bif Nat.beq qz 58 then 2093056 else 0
          else
            bif Nat.ble qz 60 then
              2093056
            else
              0
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            bif Nat.beq qz 63 then 2093056 else 36821430553381175296
          else
            bif Nat.ble qz 65 then
              0
            else
              bif Nat.beq qz 66 then 36821430553381175296 else 0
        else
          bif Nat.ble qz 70 then
            bif Nat.ble qz 68 then
              0
            else
              bif Nat.beq qz 69 then 0 else 36821430553383268352
          else
            2093056
      else
        bif Nat.ble qz 78 then
          bif Nat.ble qz 75 then
            bif Nat.beq qz 74 then 2093056 else 36821430553383268352
          else
            36821430553383268352
        else
          bif Nat.ble qz 81 then
            36821430553383268352
          else
            bif Nat.ble qz 82 then
              36821430553383268352
            else
              bif Nat.beq qz 83 then 36821430553383268352 else 0

def shiftD2BL (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            bif Nat.beq qz 0 then 11150372599265311570767859154303394890383360 else 0
          else
            bif Nat.ble qz 2 then
              4286578688
            else
              0
        else
          0
      else
        bif Nat.ble qz 14 then
          bif Nat.ble qz 11 then
            bif Nat.beq qz 10 then 16714671189788344681195945841794634093690880 else 0
          else
            bif Nat.ble qz 12 then
              17979214137393152
            else
              bif Nat.beq qz 13 then 4286578688 else 16714671189788344681195945841794634093691852
        else
          bif Nat.ble qz 17 then
            bif Nat.ble qz 15 then
              23338354271131841063220311332680510294315518394368
            else
              0
          else
            bif Nat.ble qz 18 then
              0
            else
              bif Nat.beq qz 19 then 16714671189788344681195945841794634093691852 else 23338354271131841063220311332680510294315518394368
    else
      bif Nat.ble qz 30 then
        bif Nat.ble qz 25 then
          bif Nat.ble qz 22 then
            bif Nat.beq qz 21 then 17979214137393152 else 23338370985801704219717636880167244567923358957568
          else
            bif Nat.ble qz 23 then
              17979218423973888
            else
              bif Nat.beq qz 24 then 16714671189788344681195945841794634093690880 else 11150372599265311570918974881755223537221632
        else
          bif Nat.ble qz 27 then
            bif Nat.beq qz 26 then 23338354271131841063220311332680510294315518394368 else 17979214137393152
          else
            bif Nat.ble qz 28 then
              17979214137395200
            else
              bif Nat.beq qz 29 then 11150372599265311570918974881755223537221632 else 0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            bif Nat.beq qz 31 then 16714671189788344681195945841794634093693900 else 23338354271131841063220311332680510294315518394368
          else
            bif Nat.ble qz 33 then
              17979214137393152
            else
              0
        else
          bif Nat.ble qz 38 then
            bif Nat.ble qz 36 then
              0
            else
              bif Nat.beq qz 37 then 23338354271131841063220311332680510294315518394368 else 0
          else
            bif Nat.ble qz 39 then
              0
            else
              bif Nat.beq qz 40 then 0 else 2658455991569831745843642921866231808
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        bif Nat.ble qz 46 then
          bif Nat.ble qz 43 then
            0
          else
            bif Nat.ble qz 44 then
              0
            else
              bif Nat.beq qz 45 then 16714671189788344681195945841794634093690880 else 16714671189788344681195945841794634093691852
        else
          0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            bif Nat.beq qz 52 then 0 else 16714671189788344681195945841794634093693900
          else
            bif Nat.ble qz 54 then
              23338354271131841063220311332680510294315518394368
            else
              bif Nat.beq qz 55 then 0 else 16714671189788344681195945841794634093693900
        else
          bif Nat.ble qz 59 then
            bif Nat.ble qz 57 then
              16714671189788344681195945841794634093690880
            else
              bif Nat.beq qz 58 then 16714671189788344681195945841794634093690880 else 0
          else
            bif Nat.ble qz 60 then
              16714671189788344681195945841794634093690880
            else
              0
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            bif Nat.beq qz 63 then 16714671189788344681195945841794634093690880 else 16714671189788344681195945841794634093691852
          else
            bif Nat.ble qz 65 then
              23338354271131841063220311332680510294315518394368
            else
              bif Nat.beq qz 66 then 16714671189788344681195945841794634093693900 else 0
        else
          bif Nat.ble qz 70 then
            bif Nat.ble qz 68 then
              2048
            else
              bif Nat.beq qz 69 then 0 else 16714671189788344681195945841794634093691852
          else
            16714671189788344681195945841794634093690880
      else
        bif Nat.ble qz 78 then
          bif Nat.ble qz 75 then
            bif Nat.beq qz 74 then 16714671189788344681195945841794634093690880 else 16714671189788344681195945841794634093691852
          else
            16714671189788344681195945841794634093691852
        else
          bif Nat.ble qz 81 then
            16714671189788344681195945841794634093691852
          else
            bif Nat.ble qz 82 then
              16714671189788344681195945841794634093691852
            else
              bif Nat.beq qz 83 then 16714671189788344681195945841794634093691852 else 0

def shiftD2EL (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            bif Nat.beq qz 0 then 4076863488 else 0
          else
            bif Nat.ble qz 2 then
              0
            else
              bif Nat.beq qz 3 then 0 else 1022
        else
          0
      else
        bif Nat.ble qz 14 then
          0
        else
          bif Nat.ble qz 17 then
            bif Nat.ble qz 15 then
              0
            else
              bif Nat.beq qz 16 then 70106412230014013249718880428022600957716909261822 else 0
          else
            bif Nat.ble qz 18 then
              0
            else
              4076863488
    else
      bif Nat.ble qz 30 then
        bif Nat.ble qz 25 then
          bif Nat.ble qz 22 then
            bif Nat.beq qz 21 then 4286578688 else 70106412230014013249718880428022600957716909261822
          else
            bif Nat.ble qz 23 then
              4286578688
            else
              bif Nat.beq qz 24 then 70106412230014013249718880428022600957716909261822 else 4076864510
        else
          bif Nat.ble qz 27 then
            bif Nat.beq qz 26 then 4076863488 else 4286578688
          else
            bif Nat.ble qz 28 then
              4286578688
            else
              bif Nat.beq qz 29 then 4076863488 else 0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            4076863488
          else
            bif Nat.ble qz 33 then
              4286578688
            else
              0
        else
          0
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        bif Nat.ble qz 46 then
          bif Nat.ble qz 43 then
            bif Nat.beq qz 42 then 46768052394588893383151739947035171329746782913534 else 0
          else
            bif Nat.ble qz 44 then
              0
            else
              bif Nat.beq qz 45 then 0 else 34231646596686529907089297083995410627962073088
        else
          0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            0
          else
            bif Nat.ble qz 54 then
              0
            else
              bif Nat.beq qz 55 then 0 else 34231646596686529907089297083995410627962073088
        else
          0
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            bif Nat.beq qz 63 then 4076863488 else 0
          else
            0
        else
          bif Nat.ble qz 70 then
            0
          else
            bif Nat.ble qz 71 then
              4076863488
            else
              bif Nat.beq qz 72 then 4076863488 else 0
      else
        bif Nat.ble qz 78 then
          bif Nat.ble qz 75 then
            bif Nat.beq qz 74 then 0 else 34231646596686529907089297083995410627962073088
          else
            0
        else
          bif Nat.ble qz 81 then
            bif Nat.ble qz 79 then
              0
            else
              bif Nat.beq qz 80 then 4076863488 else 34231646596686529907089297083995410627962073088
          else
            bif Nat.ble qz 82 then
              4076863488
            else
              bif Nat.beq qz 83 then 34231646596686529907089297083995410627962073088 else 0

def shiftD3EL (qz : ℕ) : ℕ :=
  bif Nat.ble qz 41 then
    bif Nat.ble qz 20 then
      bif Nat.ble qz 9 then
        bif Nat.ble qz 4 then
          bif Nat.ble qz 1 then
            bif Nat.beq qz 0 then 1990656 else 0
          else
            0
        else
          0
      else
        bif Nat.ble qz 14 then
          0
        else
          bif Nat.ble qz 17 then
            bif Nat.ble qz 15 then
              0
            else
              bif Nat.beq qz 16 then 34231646596686529907089297083995410623885209600 else 0
          else
            bif Nat.ble qz 18 then
              0
            else
              1990656
    else
      bif Nat.ble qz 30 then
        bif Nat.ble qz 25 then
          bif Nat.ble qz 22 then
            bif Nat.beq qz 21 then 2093056 else 34231646596686529907089297083995410623885209600
          else
            bif Nat.ble qz 23 then
              2093056
            else
              bif Nat.beq qz 24 then 34231646596686529907089297083995410623885209600 else 1990656
        else
          bif Nat.ble qz 27 then
            bif Nat.beq qz 26 then 1990656 else 2093056
          else
            bif Nat.ble qz 28 then
              2093056
            else
              bif Nat.beq qz 29 then 1990656 else 0
      else
        bif Nat.ble qz 35 then
          bif Nat.ble qz 32 then
            1990656
          else
            bif Nat.ble qz 33 then
              2093056
            else
              0
        else
          0
  else
    bif Nat.ble qz 62 then
      bif Nat.ble qz 51 then
        bif Nat.ble qz 46 then
          bif Nat.ble qz 43 then
            bif Nat.beq qz 42 then 22835963083295358097242060521013267250852921344 else 0
          else
            bif Nat.ble qz 44 then
              0
            else
              bif Nat.beq qz 45 then 0 else 16714671189788344681195945841794634095684606
        else
          0
      else
        bif Nat.ble qz 56 then
          bif Nat.ble qz 53 then
            0
          else
            bif Nat.ble qz 54 then
              0
            else
              bif Nat.beq qz 55 then 0 else 16714671189788344681195945841794634095684606
        else
          0
    else
      bif Nat.ble qz 73 then
        bif Nat.ble qz 67 then
          bif Nat.ble qz 64 then
            bif Nat.beq qz 63 then 1990656 else 0
          else
            0
        else
          bif Nat.ble qz 70 then
            0
          else
            bif Nat.ble qz 71 then
              1990656
            else
              bif Nat.beq qz 72 then 1990656 else 0
      else
        bif Nat.ble qz 78 then
          bif Nat.ble qz 75 then
            bif Nat.beq qz 74 then 0 else 16714671189788344681195945841794634095684606
          else
            0
        else
          bif Nat.ble qz 81 then
            bif Nat.ble qz 79 then
              0
            else
              bif Nat.beq qz 80 then 1990656 else 16714671189788344681195945841794634095684606
          else
            bif Nat.ble qz 82 then
              1990656
            else
              bif Nat.beq qz 83 then 16714671189788344681195945841794634095684606 else 0


theorem stepOs_lt {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11) : stepOs (symOs dc) qo < 11 :=
  Nat.lt_succ_of_le (Nat.le_of_ble_eq_true
    (allBelow2_spec (fun d q => Nat.ble (stepOs (symOs d) q) 10) 16 11 (Eq.refl true) hdc hqo))

theorem stepZ_lt {sz qz : ℕ} (hsz : sz < 14) (hqz : qz < 85) : stepZ sz qz < 85 :=
  Nat.lt_succ_of_le (Nat.le_of_ble_eq_true
    (allBelow2_spec (fun s q => Nat.ble (stepZ s q) 84) 14 85 (Eq.refl true) hsz hqz))

@[simp]
def classifyOs : List ℕ → ℕ
  | [] => 0
  | a :: Os => stepOs (symOs (dCap a)) (classifyOs Os)

theorem classifyOs_lt : ∀ Os : List ℕ, classifyOs Os < 11
  | [] => by decide
  | a :: Os => stepOs_lt (dCap_lt a) (classifyOs_lt Os)

@[simp]
def classifyZ : List ℕ → ℕ
  | [] => 0
  | z :: Zs => stepZ (zSym z) (classifyZ Zs)

theorem classifyZ_lt : ∀ Z : List ℕ, classifyZ Z < 85
  | [] => by decide
  | z :: Zs => stepZ_lt (zSym_lt z) (classifyZ_lt Zs)

def validFront (m : SegMode) (dc qo qz : ℕ) : Bool :=
  (maskFront m qz).testBit (dc * 11 + qo)

def validSweepBL (qo qz : ℕ) : Bool :=
  (maskSweepBL qz).testBit qo

def ValidSeg : SegState → Prop
  | (m, d, Os, Z) => validFront m (dCap d) (classifyOs Os) (classifyZ Z) = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map zWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] (s.2.1 + 1), .finWord (s.2.2.1.map oneWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_oneWords (Os : List ℕ) :
    evalSegRegion (.finWord (Os.map oneWord)) +> (default : zB) = encOne Os := by
  induction Os with
  | nil => simp [evalSegRegion, encOne, listblank_append_nil]
  | cons a rest ih =>
    simp only [List.map_cons, evalSegRegion, encOne, ← ih]
    exact append_assoc_blank (oneWord a) (evalSegRegion (.finWord (rest.map oneWord))) default

theorem evalSegRegion_ones (b : ℕ) (Os : List ℕ) :
    evalSegRegion (.reg [1] b) +> encOne Os = encLeft b Os := by
  simp only [evalSegRegion]
  induction b with
  | zero => simp [pow_zero_list, listblank_append_nil, encLeft]
  | succ b ih =>
    rw [pow_succ_list, List.cons_append, List.nil_append, listblank_append_cons, ih]
    rfl

theorem evalSegRegion_zWords (Z : List ℕ) :
    evalSegRegion (.finWord (Z.map zWord)) +> (default : zB) = encZero Z := by
  induction Z with
  | nil => simp [evalSegRegion, encZero, listblank_append_nil]
  | cons z rest ih =>
    simp only [List.map_cons, evalSegRegion, encZero, ← ih]
    exact append_assoc_blank (zWord z) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (d : ℕ) (Os Z : List ℕ) :
    evalSegmentedHalf (segsL (m, d, Os, Z)) = encZero Z :=
  evalSegRegion_zWords Z

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (d : ℕ) (Os Z : List ℕ) :
    evalSegmentedHalf (segsR (m, d, Os, Z)) = encLeft (d + 1) Os := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion_oneWords, evalSegRegion_ones]

-- Nowhere-dense proof for `segsR` (`NoFactor [0, 0, 1]`)
theorem oWord_nth_zero (a : ℕ) (t : zB) : (oWord a +> t).nth 0 = 1 := by
  cases a <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_oWord (a : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oWord a +> t) := by
  induction a with
  | zero =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ a ih =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encOne : ∀ Os : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encOne Os)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | a :: Os => by
    simp only [encOne, oneWord, ListBlank.append]
    have ho := noFactor_001_oWord a (encOne Os) (noFactor_001_encOne Os)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) _ ho 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, oWord_nth_zero]; decide)

theorem noFactor_001_encLeft :
    ∀ (b : ℕ) (Os : List ℕ), WordRunStack.NoFactor [0, 0, 1] (encLeft b Os)
  | 0, Os => noFactor_001_encOne Os
  | b + 1, Os => by
    simp only [encLeft]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _
      (noFactor_001_encLeft b Os) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, d, Os, _⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encLeft (d + 1) Os)

-- Nowhere-dense proof for `segsL` (`NoFactor [1, 0, 1, 0]` on reachable `Z`)
@[simp]
def zStartsZero : List ℕ → Bool
  | 0 :: _ => true
  | _ => false

@[simp]
def validTailNo1010 : List ℕ → Bool
  | [] => true
  | 0 :: Zs => validTailNo1010 Zs
  | 1 :: Zs => zStartsZero Zs && validTailNo1010 Zs
  | (_ + 2) :: Zs => validTailNo1010 Zs

@[simp]
def validNo1010 : List ℕ → Bool
  | [] => true
  | _ :: Zs => validTailNo1010 Zs

theorem nfTag_step0 {qz : ℕ} (hqz : qz < 85) (h : nfTag (stepZ 0 qz) ≠ 5) :
    nfTag qz ≠ 5 ∧ nfTag qz ≠ 3 ∧ nfTag (stepZ 0 qz) = 1 := by
  have hb := allBelow_spec
    (fun q => (nfTag (stepZ 0 q) == 5) || (!(nfTag q == 5) && !(nfTag q == 3) && (nfTag (stepZ 0 q) == 1)))
    85 (Eq.refl true) qz hqz
  have hf : (nfTag (stepZ 0 qz) == 5) = false := beq_eq_false_iff_ne.mpr h
  rw [hf, Bool.false_or] at hb
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

theorem nfTag_step1 {qz : ℕ} (hqz : qz < 85) (h : nfTag (stepZ 1 qz) ≠ 5) :
    nfTag qz ≠ 5 ∧ nfTag qz ≠ 3 ∧
      ((nfTag qz = 1 ∧ nfTag (stepZ 1 qz) = 2) ∨ (nfTag qz ≠ 1 ∧ nfTag (stepZ 1 qz) = 3)) := by
  have hb := allBelow_spec
    (fun q => (nfTag (stepZ 1 q) == 5) ||
      (!(nfTag q == 5) && !(nfTag q == 3) &&
        (((nfTag q == 1) && (nfTag (stepZ 1 q) == 2)) || (!(nfTag q == 1) && (nfTag (stepZ 1 q) == 3)))))
    85 (Eq.refl true) qz hqz
  have hf : (nfTag (stepZ 1 qz) == 5) = false := beq_eq_false_iff_ne.mpr h
  rw [hf, Bool.false_or] at hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

theorem nfTag_stepGe2 {sz qz : ℕ} (hsz : sz < 14) (hqz : qz < 85)
    (h : nfTag (stepZ (zSymSucc (zSymSucc sz)) qz) ≠ 5) :
    nfTag qz ≠ 5 ∧ nfTag qz ≠ 3 ∧ nfTag (stepZ (zSymSucc (zSymSucc sz)) qz) = 4 := by
  have hb := allBelow2_spec
    (fun s q => (nfTag (stepZ (zSymSucc (zSymSucc s)) q) == 5) ||
      (!(nfTag q == 5) && !(nfTag q == 3) && (nfTag (stepZ (zSymSucc (zSymSucc s)) q) == 4)))
    14 85 (Eq.refl true) hsz hqz
  have hf : (nfTag (stepZ (zSymSucc (zSymSucc sz)) qz) == 5) = false := beq_eq_false_iff_ne.mpr h
  rw [hf, Bool.false_or] at hb
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

theorem nfTag_sound :
    ∀ Z : List ℕ, nfTag (classifyZ Z) ≠ 5 →
      validNo1010 Z = true ∧
      (nfTag (classifyZ Z) ≠ 3 → validTailNo1010 Z = true) ∧
      (nfTag (classifyZ Z) = 1 → zStartsZero Z = true)
  | [], _ => by decide
  | 0 :: Zs, h => by
    simp only [classifyZ, zSym] at h ⊢
    rcases nfTag_step0 (classifyZ_lt Zs) h with ⟨h1, h2, _⟩
    rcases nfTag_sound Zs h1 with ⟨_, htail, _⟩
    exact ⟨htail h2, fun _ => htail h2, fun _ => rfl⟩
  | 1 :: Zs, h => by
    have hcls : classifyZ (1 :: Zs) = stepZ 1 (classifyZ Zs) := rfl
    rw [hcls] at h ⊢
    rcases nfTag_step1 (classifyZ_lt Zs) h with ⟨h1, h2, hcases⟩
    rcases nfTag_sound Zs h1 with ⟨_, htail, hz0⟩
    have ht := htail h2
    rcases hcases with ⟨hq1, htag2⟩ | ⟨_, htag3⟩
    · refine ⟨ht, fun _ => ?_, ?_⟩
      · simp only [validTailNo1010, hz0 hq1, ht, Bool.and_self]
      · rw [htag2]; intro hc; cases hc
    · refine ⟨ht, ?_, ?_⟩
      · rw [htag3]; intro hc; exact False.elim (hc rfl)
      · rw [htag3]; intro hc; cases hc
  | (k + 2) :: Zs, h => by
    have hcls : classifyZ ((k + 2) :: Zs) = stepZ (zSymSucc (zSymSucc (zSym k))) (classifyZ Zs) := rfl
    rw [hcls] at h ⊢
    rcases nfTag_stepGe2 (zSym_lt k) (classifyZ_lt Zs) h with ⟨h1, h2, h3⟩
    rcases nfTag_sound Zs h1 with ⟨_, htail, _⟩
    have ht := htail h2
    refine ⟨ht, fun _ => ht, ?_⟩
    rw [h3]; intro hc; cases hc

theorem noFactor_1010_prepend_zeros :
    ∀ (z : ℕ) (t : zB), WordRunStack.NoFactor [1, 0, 1, 0] ((1 : Fin 2) >> t) →
      WordRunStack.NoFactor [1, 0, 1, 0] (zWord z +> t)
  | 0, t, ht => ht
  | z + 1, t, ht => by
    simp only [zWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0] (0 : Fin 2) _
      (noFactor_1010_prepend_zeros z t ht) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_1010_one_cons_encZero (Zs : List ℕ)
    (htail : validTailNo1010 Zs = true)
    (ih : WordRunStack.NoFactor [1, 0, 1, 0] (encZero Zs)) :
    WordRunStack.NoFactor [1, 0, 1, 0] ((1 : Fin 2) >> encZero Zs) := by
  rcases Zs with _ | ⟨_ | _ | k, Zs2⟩
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0] (1 : Fin 2) _ ih 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, encZero]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0] (1 : Fin 2) _ ih 1 (by decide)
      (by simp only [encZero, zWord, ListBlank.append,
        WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  · simp only [validTailNo1010, Bool.and_eq_true] at htail
    rcases Zs2 with _ | ⟨_ | m, Zs3⟩
    · simp [zStartsZero] at htail
    · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0] (1 : Fin 2) _ ih 3 (by decide)
        (by simp only [encZero, zWord, ListBlank.append,
          WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    · simp [zStartsZero] at htail
  · exact WordRunStack.noFactor_cons_of_nth_ne [1, 0, 1, 0] (1 : Fin 2) _ ih 2 (by decide)
      (by simp only [encZero, zWord, ListBlank.append,
        WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_1010_of_validTail :
    ∀ Z : List ℕ, validTailNo1010 Z = true → WordRunStack.NoFactor [1, 0, 1, 0] (encZero Z)
  | [], _ => WordRunStack.noFactor_default [1, 0, 1, 0] 0 (by decide) (by decide)
  | z :: Zs, h => by
    have htail : validTailNo1010 Zs = true := by
      rcases z with _ | _ | k
      · exact h
      · simp only [validTailNo1010, Bool.and_eq_true] at h; exact h.2
      · exact h
    have ih := noFactor_1010_of_validTail Zs htail
    exact noFactor_1010_prepend_zeros z (encZero Zs) (noFactor_1010_one_cons_encZero Zs htail ih)

theorem noFactor_1010_of_validNo1010 (Z : List ℕ) (h : validNo1010 Z = true) :
    WordRunStack.NoFactor [1, 0, 1, 0] (encZero Z) := by
  cases Z with
  | nil => exact WordRunStack.noFactor_default [1, 0, 1, 0] 0 (by decide) (by decide)
  | cons z Zs =>
    simp only [validNo1010] at h
    have ih := noFactor_1010_of_validTail Zs h
    exact noFactor_1010_prepend_zeros z (encZero Zs) (noFactor_1010_one_cons_encZero Zs h ih)

theorem vf_nfTag_ne_5 (m : SegMode) {qz : ℕ} (hqz : qz < 85)
    (h : maskFront m qz ≠ 0) : nfTag qz ≠ 5 := by
  have hb : ((maskFront m qz == 0) || !(nfTag qz == 5)) = true := by
    cases m
    · exact allBelow_spec (fun q => (maskFront .mDR q == 0) || !(nfTag q == 5)) 85 (Eq.refl true) qz hqz
    · exact allBelow_spec (fun q => (maskFront .mFR q == 0) || !(nfTag q == 5)) 85 (Eq.refl true) qz hqz
    · exact allBelow_spec (fun q => (maskFront .mBL q == 0) || !(nfTag q == 5)) 85 (Eq.refl true) qz hqz
    · exact allBelow_spec (fun q => (maskFront .mEL q == 0) || !(nfTag q == 5)) 85 (Eq.refl true) qz hqz
  have hf : (maskFront m qz == 0) = false := beq_eq_false_iff_ne.mpr h
  rw [hf, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hb
  exact hb

theorem maskFront_ne_zero_of_valid (m : SegMode) (dc qo qz : ℕ)
    (hv : validFront m dc qo qz = true) : maskFront m qz ≠ 0 := by
  intro h0
  rw [validFront, h0, Nat.zero_testBit] at hv
  cases hv

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 0, 1, 0]
    (fun ⟨m, d, Os, Z⟩ hv => by
      rw [evalSegmentedHalf_segsL]
      have hnz := maskFront_ne_zero_of_valid m (dCap d) (classifyOs Os) (classifyZ Z) hv
      have hne5 := vf_nfTag_ne_5 m (classifyZ_lt Z) hnz
      exact noFactor_1010_of_validNo1010 Z (nfTag_sound Z hne5).1)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → ℕ → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mDR, d, Os, Z =>
    (applyView (.id []) (encZero Z)) {{3}}> (applyView (.id []) (encLeft (d + 1) Os))
  | .mFR, d, Os, Z =>
    (applyView (.id []) (encZero Z)) {{5}}> (applyView (.id []) (encLeft (d + 1) Os))
  | .mBL, d, Os, Z =>
    (applyView (.id []) (encZero Z)) <{{1}} (applyView (.id []) (encLeft (d + 1) Os))
  | .mEL, d, Os, Z =>
    (applyView (.id []) (encZero Z)) <{{4}} (applyView (.id []) (encLeft (d + 1) Os))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Os, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFR =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Os, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Os, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, Os, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

@[simp]
def s₀ : SegState := (.mBL, 15, [], [])

theorem validSeg_s₀ : ValidSeg s₀ := by
  simp only [s₀, ValidSeg]
  decide

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, encLeft, encOne, oneWord, oWord, encZero,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute; execute; execute; execute; execute; execute

theorem encLeft_succ_eq_oWord (a : ℕ) (Os : List ℕ) :
    encLeft (a + 1) Os = oWord a +> encOne Os := by
  induction a with
  | zero => simp [encLeft, oWord, ListBlank.append]
  | succ a ih =>
    change (1 : Fin 2) >> encLeft (a + 1) Os = (1 : Fin 2) >> (oWord a +> encOne Os)
    rw [ih]

theorem zero_cons_encZero (Z : List ℕ) :
    ((0 : Fin 2) >> encZero Z) = encZero (push0Z Z) := by
  cases Z with
  | nil => simp [encZero, push0Z, zero_cons_default]
  | cons z Zs => rfl

-- Mode mDR micro-steps & inductive drain
theorem step_mDR_succ (d : ℕ) (Os Z : List ℕ) :
    (evalSegCfg .mDR (d + 1) Os Z) [target_tm]⊢⁺ evalSegCfg .mDR d Os (0 :: Z) := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_zero_nil (Z : List ℕ) :
    (evalSegCfg .mDR 0 [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 0 [] (0 :: Z) := by
  simp only [evalSegCfg, applyView, encLeft, encOne, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mDR_zero_cons (a : ℕ) (Os Z : List ℕ) :
    (evalSegCfg .mDR 0 (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mEL (a + 1) Os (0 :: Z) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encOne, oneWord,
    encZero, zWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem prependZeros_succ_right (k : ℕ) (Z : List ℕ) :
    prependZeros k (0 :: Z) = 0 :: prependZeros k Z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prependZeros, ih]

theorem step_mDR_drain_nil (d : ℕ) (Z : List ℕ) :
    (evalSegCfg .mDR d [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 0 [] (prependZeros (d + 1) Z) := by
  induction d generalizing Z with
  | zero => exact step_mDR_zero_nil Z
  | succ d ih =>
    have h1 := step_mDR_succ d [] Z
    have h2 := ih (0 :: Z)
    rw [prependZeros_succ_right (d + 1) Z] at h2
    exact stepPlus_trans h1 h2

theorem step_mDR_drain_cons (d a : ℕ) (Os Z : List ℕ) :
    (evalSegCfg .mDR d (a :: Os) Z) [target_tm]⊢⁺
      evalSegCfg .mEL (a + 1) Os (prependZeros (d + 1) Z) := by
  induction d generalizing Z with
  | zero => exact step_mDR_zero_cons a Os Z
  | succ d ih =>
    have h1 := step_mDR_succ d (a :: Os) Z
    have h2 := ih (0 :: Z)
    rw [prependZeros_succ_right (d + 1) Z] at h2
    exact stepPlus_trans h1 h2

-- Mode mFR micro-steps & inductive drain
theorem step_mFR_succ (d : ℕ) (Os Z : List ℕ) :
    (evalSegCfg .mFR (d + 1) Os Z) [target_tm]⊢⁺ evalSegCfg .mFR d Os (push0Z Z) := by
  have h1 : (evalSegCfg .mFR (d + 1) Os Z) [target_tm]⊢⁺
      (((0 : Fin 2) >> encZero Z) {{5}}> encLeft (d + 1) Os) := by
    simp only [evalSegCfg, applyView, encLeft,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  simpa only [evalSegCfg, applyView, listblank_append_nil, zero_cons_encZero] using h1

theorem step_mFR_zero_nil (Z : List ℕ) :
    (evalSegCfg .mFR 0 [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 1 [] Z := by
  simp only [evalSegCfg, applyView, encLeft, encOne,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mFR_zero_cons (a : ℕ) (Os Z : List ℕ) :
    (evalSegCfg .mFR 0 (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mEL (a + 2) Os Z := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encOne, oneWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem iterPush0Z_succ_right (k : ℕ) (Z : List ℕ) :
    iterPush0Z k (push0Z Z) = push0Z (iterPush0Z k Z) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterPush0Z, ih]

theorem step_mFR_drain_nil (d : ℕ) (Z : List ℕ) :
    (evalSegCfg .mFR d [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 1 [] (iterPush0Z d Z) := by
  induction d generalizing Z with
  | zero => exact step_mFR_zero_nil Z
  | succ d ih =>
    have h1 := step_mFR_succ d [] Z
    have h2 := ih (push0Z Z)
    rw [iterPush0Z_succ_right d Z] at h2
    exact stepPlus_trans h1 h2

theorem step_mFR_drain_cons (d a : ℕ) (Os Z : List ℕ) :
    (evalSegCfg .mFR d (a :: Os) Z) [target_tm]⊢⁺
      evalSegCfg .mEL (a + 2) Os (iterPush0Z d Z) := by
  induction d generalizing Z with
  | zero => exact step_mFR_zero_cons a Os Z
  | succ d ih =>
    have h1 := step_mFR_succ d (a :: Os) Z
    have h2 := ih (push0Z Z)
    rw [iterPush0Z_succ_right d Z] at h2
    exact stepPlus_trans h1 h2

-- Mode mBL micro-steps & List-inductive `0 :: 0` pair sweep
theorem step_mBL_nil (d : ℕ) (Os : List ℕ) :
    (evalSegCfg .mBL d Os []) [target_tm]⊢⁺ evalSegCfg .mDR (d + 1) Os [0] := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mBL_z0_nil (d : ℕ) (Os : List ℕ) :
    (evalSegCfg .mBL d Os [0]) [target_tm]⊢⁺ evalSegCfg .mEL (d + 1) Os [0] := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mBL_z00 (d : ℕ) (Os Zs : List ℕ) :
    (evalSegCfg .mBL d Os (0 :: 0 :: Zs)) [target_tm]⊢⁺ evalSegCfg .mBL 0 (d :: Os) Zs := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encOne, oneWord,
    encZero, zWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

@[simp]
def sweepZeroPairs : List ℕ → List ℕ → List ℕ × List ℕ
  | 0 :: 0 :: Zs, Os => sweepZeroPairs Zs (0 :: Os)
  | Z, Os => (Z, Os)

theorem step_mBL_z00_sweep : ∀ (Z Os : List ℕ),
    (evalSegCfg .mBL 0 Os Z) [target_tm]⊢*
      evalSegCfg .mBL 0 (sweepZeroPairs Z Os).2 (sweepZeroPairs Z Os).1
  | [], _ => stepStar_refl target_tm _
  | [0], _ => stepStar_refl target_tm _
  | 0 :: 0 :: Zs, Os =>
    stepStar_trans (stepPlus_stepStar (step_mBL_z00 0 Os Zs)) (step_mBL_z00_sweep Zs (0 :: Os))
  | 0 :: (_ + 1) :: _, _ => stepStar_refl target_tm _
  | (_ + 1) :: _, _ => stepStar_refl target_tm _

theorem step_mBL_z0_zsucc (d z2 : ℕ) (Os Zs2 : List ℕ) :
    (evalSegCfg .mBL d Os (0 :: (z2 + 1) :: Zs2)) [target_tm]⊢⁺
      evalSegCfg .mEL (d + 1) Os (0 :: z2 :: Zs2) := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_z1 (d : ℕ) (Os Zs : List ℕ) :
    (evalSegCfg .mBL d Os (1 :: Zs)) [target_tm]⊢⁺ evalSegCfg .mBL (d + 2) Os Zs := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_zge2 (d z : ℕ) (Os Zs : List ℕ) :
    (evalSegCfg .mBL d Os ((z + 2) :: Zs)) [target_tm]⊢⁺
      evalSegCfg .mDR (d + 1) Os (0 :: z :: Zs) := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mEL micro-steps & halting configuration
theorem step_mEL_nil (d : ℕ) (Os : List ℕ) :
    (evalSegCfg .mEL d Os []) [target_tm]⊢⁺ evalSegCfg .mBL (d + 2) Os [] := by
  simp only [evalSegCfg, applyView, encLeft, encZero,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mEL_z0_nil (d : ℕ) (Os : List ℕ) :
    (evalSegCfg .mEL d Os [0]) [target_tm]⊢⁺ evalSegCfg .mEL (d + 3) Os [] := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mEL_z00 (d : ℕ) (Os Zs2 : List ℕ) :
    (evalSegCfg .mEL d Os (0 :: 0 :: Zs2)) [target_tm]⊢⁺
      evalSegCfg .mFR (d + 1) Os (push0Z Zs2) := by
  have h1 : (evalSegCfg .mEL d Os (0 :: 0 :: Zs2)) [target_tm]⊢⁺
      (((0 : Fin 2) >> encZero Zs2) {{5}}> encLeft (d + 2) Os) := by
    simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  simpa only [evalSegCfg, applyView, listblank_append_nil, zero_cons_encZero] using h1

theorem step_mEL_z01 (d : ℕ) (Os Zs2 : List ℕ) :
    (evalSegCfg .mEL d Os (0 :: 1 :: Zs2)) [target_tm]⊢⁺
      evalSegCfg .mDR (d + 2) Os (0 :: Zs2) := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEL_z0_zge2 (d z2 : ℕ) (Os Zs2 : List ℕ) :
    (evalSegCfg .mEL d Os (0 :: (z2 + 2) :: Zs2)) [target_tm]⊢⁺
      evalSegCfg .mEL (d + 3) Os (z2 :: Zs2) := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

@[simp]
def cfgHaltA (d : ℕ) (Os Zs : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> encZero Zs) <{{0}} ((0 : Fin 2) >> encLeft (d + 1) Os)

theorem step_mEL_z1_halt (d : ℕ) (Os Zs : List ℕ) :
    (evalSegCfg .mEL d Os (1 :: Zs)) [target_tm]⊢⁺ cfgHaltA d Os Zs := by
  simp only [evalSegCfg, cfgHaltA, applyView, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgHaltA_isNone (d : ℕ) (Os Zs : List ℕ) :
    (step target_tm (cfgHaltA d Os Zs)).isNone := by
  simp [cfgHaltA, step, target_tm]

theorem step_mEL_zge2 (d z : ℕ) (Os Zs : List ℕ) :
    (evalSegCfg .mEL d Os ((z + 2) :: Zs)) [target_tm]⊢⁺
      evalSegCfg .mBL (d + 2) Os (z :: Zs) := by
  simp only [evalSegCfg, applyView, encLeft, encZero, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Abstraction homomorphisms for `prependZeros` and `iterPush0Z`
@[simp]
def iterStepZ0 : ℕ → ℕ → ℕ
  | 0, qz => qz
  | k + 1, qz => stepZ 0 (iterStepZ0 k qz)

theorem classifyZ_prependZeros (k : ℕ) (Z : List ℕ) :
    classifyZ (prependZeros k Z) = iterStepZ0 k (classifyZ Z) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prependZeros, classifyZ, zSym, iterStepZ0, ih]

theorem iterStepZ0_step {dc qz : ℕ} (hdc : dc < 16) (hqz : qz < 85) :
    stepZ 0 (iterStepZ0 (dc + 1) qz) = iterStepZ0 (dSucc dc + 1) qz :=
  beq_iff_eq.mp (allBelow2_spec
    (fun d q => stepZ 0 (iterStepZ0 (d + 1) q) == iterStepZ0 (dSucc d + 1) q)
    16 85 (Eq.refl true) hdc hqz)

theorem iterStepZ0_dCap (d : ℕ) {qz : ℕ} (hqz : qz < 85) :
    iterStepZ0 (d + 1) qz = iterStepZ0 (dCap d + 1) qz := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change stepZ 0 (iterStepZ0 (d + 1) qz) = iterStepZ0 (dSucc (dCap d) + 1) qz
    rw [ih]
    exact iterStepZ0_step (dCap_lt d) hqz

@[simp]
def iterZSymSucc : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => zSymSucc (iterZSymSucc k s)

theorem iterPush0Z_nil (k : ℕ) : iterPush0Z k [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterPush0Z, ih, push0Z]

theorem iterPush0Z_cons (k z : ℕ) (Zs : List ℕ) :
    iterPush0Z k (z :: Zs) = (z + k) :: Zs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterPush0Z, ih, push0Z]
    have heq : z + k + 1 = z + (k + 1) := by omega
    rw [heq]

theorem zSym_add (k z : ℕ) : zSym (z + k) = iterZSymSucc k (zSym z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq : z + (k + 1) = (z + k) + 1 := by omega
    rw [heq, zSym, ih, iterZSymSucc]

theorem iterZSymSucc_step {dc s : ℕ} (hdc : dc < 16) (hs : s < 14) :
    zSymSucc (iterZSymSucc dc s) = iterZSymSucc (dSucc dc) s :=
  beq_iff_eq.mp (allBelow2_spec
    (fun d x => zSymSucc (iterZSymSucc d x) == iterZSymSucc (dSucc d) x)
    16 14 (Eq.refl true) hdc hs)

theorem iterZSymSucc_dCap (d : ℕ) {s : ℕ} (hs : s < 14) :
    iterZSymSucc d s = iterZSymSucc (dCap d) s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change zSymSucc (iterZSymSucc d s) = iterZSymSucc (dSucc (dCap d)) s
    rw [ih]
    exact iterZSymSucc_step (dCap_lt d) hs

-- Bitmask subset, shifted-mask, and `pullOsAux` preimage combinators
def maskSubsetNat (a b : ℕ) : Bool := (a &&& b) == a

theorem maskSubsetNat_spec (a b i : ℕ) (hsub : maskSubsetNat a b = true) (hi : a.testBit i = true) :
    b.testBit i = true := by
  have hab : a &&& b = a := beq_iff_eq.mp hsub
  have h1 : (a &&& b).testBit i = true := by rw [hab]; exact hi
  rw [Nat.testBit_and, hi, Bool.true_and] at h1
  exact h1

theorem slice11_testBit_2047 (M dc qo : ℕ) (hqo11 : qo < 11)
    (hv : M.testBit (dc * 11 + qo) = true) :
    (((M >>> (dc * 11)) &&& 2047)).testBit qo = true := by
  have h2047 : (2047 : ℕ).testBit qo = true :=
    allBelow_spec (fun q => (2047 : ℕ).testBit q) 11 (Eq.refl true) qo hqo11
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hv, h2047, Bool.and_self]

theorem slice11_eq_testBit (A B dc ndc qo : ℕ) (hqo : qo < 11)
    (hsl : ((A >>> (dc * 11)) &&& 2047) = ((B >>> (ndc * 11)) &&& 2047)) :
    A.testBit (dc * 11 + qo) = B.testBit (ndc * 11 + qo) := by
  have hbit : (((A >>> (dc * 11)) &&& 2047)).testBit qo =
      (((B >>> (ndc * 11)) &&& 2047)).testBit qo := by rw [hsl]
  have h2047 : (2047 : ℕ).testBit qo = true :=
    allBelow_spec (fun q => (2047 : ℕ).testBit q) 11 (Eq.refl true) qo hqo
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, h2047, Bool.and_true] using hbit

def pullOsAux (m11 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (bif m11.testBit k then preOs k else 0) ||| pullOsAux m11 k

theorem preOs_spec {k dc qo : ℕ} (hk : k < 11) (hdc : dc < 16) (hqo : qo < 11) :
    (preOs k).testBit (dc * 11 + qo) = (stepOs (symOs dc) qo == k) :=
  beq_iff_eq.mp (allBelow3_spec
    (fun k d q => (preOs k).testBit (d * 11 + q) == (stepOs (symOs d) q == k))
    11 16 11 (Eq.refl true) hk hdc hqo)

theorem pullOsAux_mem (m11 i : ℕ) :
    ∀ (n k : ℕ), k < n → m11.testBit k = true → (preOs k).testBit i = true →
      (pullOsAux m11 n).testBit i = true
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, hm, hp => by
    simp only [pullOsAux, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact Or.inr (pullOsAux_mem m11 i n k hlt hm hp)
    · left; rw [hm, cond_true]; exact hp

theorem pullOsAux_inv (m11 i : ℕ) :
    ∀ (n : ℕ), (pullOsAux m11 n).testBit i = true →
      ∃ k, k < n ∧ m11.testBit k = true ∧ (preOs k).testBit i = true
  | 0, h => by rw [pullOsAux, Nat.zero_testBit] at h; cases h
  | n + 1, h => by
    simp only [pullOsAux, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hhead | htail
    · cases hm : m11.testBit n
      · rw [hm, cond_false, Nat.zero_testBit] at hhead; cases hhead
      · rw [hm, cond_true] at hhead
        exact ⟨n, Nat.lt_succ_self n, hm, hhead⟩
    · rcases pullOsAux_inv m11 i n htail with ⟨k, hk, hm, hp⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hm, hp⟩

theorem pullOs11_mem (m11 : ℕ) {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (hm : m11.testBit (stepOs (symOs dc) qo) = true) :
    (pullOsAux m11 11).testBit (dc * 11 + qo) = true := by
  have hk : stepOs (symOs dc) qo < 11 := stepOs_lt hdc hqo
  have hp : (preOs (stepOs (symOs dc) qo)).testBit (dc * 11 + qo) = true := by
    rw [preOs_spec hk hdc hqo, beq_self_eq_true]
  exact pullOsAux_mem m11 (dc * 11 + qo) 11 _ hk hm hp

theorem pullOs11_inv (m11 : ℕ) {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (hpull : (pullOsAux m11 11).testBit (dc * 11 + qo) = true) :
    m11.testBit (stepOs (symOs dc) qo) = true := by
  rcases pullOsAux_inv m11 (dc * 11 + qo) 11 hpull with ⟨k, hk, hm, hp⟩
  rw [preOs_spec hk hdc hqo, beq_iff_eq] at hp
  rw [hp]
  exact hm

theorem shiftD1DR_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD1DR qz).testBit (dc * 11 + qo) = validFront .mDR (dSucc dc) qo qz :=
  slice11_eq_testBit (shiftD1DR qz) (maskFront .mDR qz) dc (dSucc dc) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD1DR q >>> (d * 11)) &&& 2047) == ((maskFront .mDR q >>> (dSucc d * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

theorem shiftD1FR_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD1FR qz).testBit (dc * 11 + qo) = validFront .mFR (dSucc dc) qo qz :=
  slice11_eq_testBit (shiftD1FR qz) (maskFront .mFR qz) dc (dSucc dc) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD1FR q >>> (d * 11)) &&& 2047) == ((maskFront .mFR q >>> (dSucc d * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

theorem shiftD1EL_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD1EL qz).testBit (dc * 11 + qo) = validFront .mEL (dSucc dc) qo qz :=
  slice11_eq_testBit (shiftD1EL qz) (maskFront .mEL qz) dc (dSucc dc) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD1EL q >>> (d * 11)) &&& 2047) == ((maskFront .mEL q >>> (dSucc d * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

theorem shiftD2DR_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD2DR qz).testBit (dc * 11 + qo) = validFront .mDR (dSucc (dSucc dc)) qo qz :=
  slice11_eq_testBit (shiftD2DR qz) (maskFront .mDR qz) dc (dSucc (dSucc dc)) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD2DR q >>> (d * 11)) &&& 2047) == ((maskFront .mDR q >>> (dSucc (dSucc d) * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

theorem shiftD2BL_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD2BL qz).testBit (dc * 11 + qo) = validFront .mBL (dSucc (dSucc dc)) qo qz :=
  slice11_eq_testBit (shiftD2BL qz) (maskFront .mBL qz) dc (dSucc (dSucc dc)) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD2BL q >>> (d * 11)) &&& 2047) == ((maskFront .mBL q >>> (dSucc (dSucc d) * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

theorem shiftD2EL_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD2EL qz).testBit (dc * 11 + qo) = validFront .mEL (dSucc (dSucc dc)) qo qz :=
  slice11_eq_testBit (shiftD2EL qz) (maskFront .mEL qz) dc (dSucc (dSucc dc)) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD2EL q >>> (d * 11)) &&& 2047) == ((maskFront .mEL q >>> (dSucc (dSucc d) * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

theorem shiftD3EL_spec {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85) :
    (shiftD3EL qz).testBit (dc * 11 + qo) = validFront .mEL (dSucc (dSucc (dSucc dc))) qo qz :=
  slice11_eq_testBit (shiftD3EL qz) (maskFront .mEL qz) dc (dSucc (dSucc (dSucc dc))) qo hqo
    (beq_iff_eq.mp (allBelow2_spec
      (fun d q => ((shiftD3EL q >>> (d * 11)) &&& 2047) == ((maskFront .mEL q >>> (dSucc (dSucc (dSucc d)) * 11)) &&& 2047))
      16 85 (Eq.refl true) hdc hqz))

-- mDR & mFR finite closure lemmas
theorem iterStepZ0_lt : ∀ (k : ℕ) {qz : ℕ}, qz < 85 → iterStepZ0 k qz < 85
  | 0, _, hqz => hqz
  | k + 1, _, hqz => stepZ_lt (by decide) (iterStepZ0_lt k hqz)

theorem iterZSymSucc_lt : ∀ (k : ℕ) {sz : ℕ}, sz < 14 → iterZSymSucc k sz < 14
  | 0, _, hsz => hsz
  | k + 1, sz, _ => zSymSucc_lt (iterZSymSucc k sz)

theorem vf_mDR_slice_ok :
    allBelow (fun d => allBelow (fun q =>
      maskSubsetNat (((maskFront .mDR q) >>> (d * 11)) &&& 2047) (maskAfterDR (iterStepZ0 (d + 1) q))) 85) 16 = true :=
  Eq.refl true

theorem vf_mDR_slice_sub {dc qz : ℕ} (hdc : dc < 16) (hqz : qz < 85) :
    maskSubsetNat (((maskFront .mDR qz) >>> (dc * 11)) &&& 2047)
      (maskAfterDR (iterStepZ0 (dc + 1) qz)) = true :=
  allBelow2_spec
    (fun d q => maskSubsetNat (((maskFront .mDR q) >>> (d * 11)) &&& 2047) (maskAfterDR (iterStepZ0 (d + 1) q)))
    16 85 vf_mDR_slice_ok hdc hqz

theorem maskAfterDR_bit0 {qzOut : ℕ} (hqzOut : qzOut < 85)
    (h : (maskAfterDR qzOut).testBit 0 = true) :
    validFront .mEL 0 0 qzOut = true :=
  bimp_spec (allBelow_spec
    (fun q => !((maskAfterDR q).testBit 0) || validFront .mEL 0 0 q)
    85 (Eq.refl true) qzOut hqzOut) h

theorem vf_mDR_cons_pop_sub {qzOut : ℕ} (hqzOut : qzOut < 85) :
    maskSubsetNat (pullOsAux (maskAfterDR qzOut) 11) (shiftD1EL qzOut) = true :=
  allBelow_spec
    (fun q => maskSubsetNat (pullOsAux (maskAfterDR q) 11) (shiftD1EL q))
    85 (Eq.refl true) qzOut hqzOut

theorem vf_mDR_cons_pop {ac qo2 qzOut : ℕ} (hac : ac < 16) (hqo2 : qo2 < 11) (hqzOut : qzOut < 85)
    (h : (maskAfterDR qzOut).testBit (stepOs (symOs ac) qo2) = true) :
    validFront .mEL (dSucc ac) qo2 qzOut = true := by
  rw [← shiftD1EL_spec hac hqo2 hqzOut]
  exact maskSubsetNat_spec _ _ _ (vf_mDR_cons_pop_sub hqzOut) (pullOs11_mem _ hac hqo2 h)

theorem vf_mFR_z0_slice_ok :
    allBelow (fun d => maskSubsetNat (((maskFront .mFR 0) >>> (d * 11)) &&& 2047) (maskAfterFR 0)) 16 = true :=
  Eq.refl true

theorem vf_mFR_z0_slice_sub {dc : ℕ} (hdc : dc < 16) :
    maskSubsetNat (((maskFront .mFR 0) >>> (dc * 11)) &&& 2047) (maskAfterFR 0) = true :=
  allBelow_spec
    (fun d => maskSubsetNat (((maskFront .mFR 0) >>> (d * 11)) &&& 2047) (maskAfterFR 0))
    16 vf_mFR_z0_slice_ok dc hdc

theorem vf_mFR_zcons_slice_ok :
    allBelow (fun d => allBelow (fun s =>
      let ns := iterZSymSucc d s
      let sh := d * 11
      allBelow (fun q =>
        maskSubsetNat (((maskFront .mFR (stepZ s q)) >>> sh) &&& 2047)
          (maskAfterFR (stepZ ns q))) 85) 14) 16 = true :=
  Eq.refl true

theorem vf_mFR_zcons_slice_sub {dc sz qz1 : ℕ} (hdc : dc < 16) (hsz : sz < 14) (hqz1 : qz1 < 85) :
    maskSubsetNat (((maskFront .mFR (stepZ sz qz1)) >>> (dc * 11)) &&& 2047)
      (maskAfterFR (stepZ (iterZSymSucc dc sz) qz1)) = true := by
  have h2 := allBelow2_spec
    (fun d s =>
      let ns := iterZSymSucc d s
      let sh := d * 11
      allBelow (fun q =>
        maskSubsetNat (((maskFront .mFR (stepZ s q)) >>> sh) &&& 2047)
          (maskAfterFR (stepZ ns q))) 85)
    16 14 vf_mFR_zcons_slice_ok hdc hsz
  exact allBelow_spec _ 85 h2 qz1 hqz1

theorem maskAfterFR_bit0 {qzOut : ℕ} (hqzOut : qzOut < 85)
    (h : (maskAfterFR qzOut).testBit 0 = true) :
    validFront .mEL 1 0 qzOut = true :=
  bimp_spec (allBelow_spec
    (fun q => !((maskAfterFR q).testBit 0) || validFront .mEL 1 0 q)
    85 (Eq.refl true) qzOut hqzOut) h

theorem vf_mFR_cons_pop_sub {qzOut : ℕ} (hqzOut : qzOut < 85) :
    maskSubsetNat (pullOsAux (maskAfterFR qzOut) 11) (shiftD2EL qzOut) = true :=
  allBelow_spec
    (fun q => maskSubsetNat (pullOsAux (maskAfterFR q) 11) (shiftD2EL q))
    85 (Eq.refl true) qzOut hqzOut

theorem vf_mFR_cons_pop {ac qo2 qzOut : ℕ} (hac : ac < 16) (hqo2 : qo2 < 11) (hqzOut : qzOut < 85)
    (h : (maskAfterFR qzOut).testBit (stepOs (symOs ac) qo2) = true) :
    validFront .mEL (dSucc (dSucc ac)) qo2 qzOut = true := by
  rw [← shiftD2EL_spec hac hqo2 hqzOut]
  exact maskSubsetNat_spec _ _ _ (vf_mFR_cons_pop_sub hqzOut) (pullOs11_mem _ hac hqo2 h)

-- mBL finite closure & sweep lemmas
theorem vf_mBL_nil {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (h : validFront .mBL dc qo 0 = true) :
    validFront .mDR (dSucc dc) qo (stepZ 0 0) = true :=
  bimp_spec (allBelow2_spec
    (fun d q => !(validFront .mBL d q 0) || validFront .mDR (dSucc d) q (stepZ 0 0))
    16 11 (Eq.refl true) hdc hqo) h

theorem vf_mBL_z0_nil {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (h : validFront .mBL dc qo (stepZ 0 0) = true) :
    validFront .mEL (dSucc dc) qo (stepZ 0 0) = true :=
  bimp_spec (allBelow2_spec
    (fun d q => !(validFront .mBL d q (stepZ 0 0)) || validFront .mEL (dSucc d) q (stepZ 0 0))
    16 11 (Eq.refl true) hdc hqo) h

theorem vf_mBL_z00_enter_sub {qz : ℕ} (hqz : qz < 85) :
    maskSubsetNat (maskFront .mBL (stepZ 0 (stepZ 0 qz))) (pullOsAux (maskSweepBL qz) 11) = true :=
  allBelow_spec
    (fun q => maskSubsetNat (maskFront .mBL (stepZ 0 (stepZ 0 q))) (pullOsAux (maskSweepBL q) 11))
    85 (Eq.refl true) qz hqz

theorem vf_mBL_z00_enter {dc qo qz : ℕ} (hdc : dc < 16) (hqo : qo < 11) (hqz : qz < 85)
    (h : validFront .mBL dc qo (stepZ 0 (stepZ 0 qz)) = true) :
    validSweepBL (stepOs (symOs dc) qo) qz = true :=
  pullOs11_inv (maskSweepBL qz) hdc hqo
    (maskSubsetNat_spec _ _ _ (vf_mBL_z00_enter_sub hqz) h)

theorem vf_sweep_step {qo qz : ℕ} (hqo : qo < 11) (hqz : qz < 85)
    (h : validSweepBL qo (stepZ 0 (stepZ 0 qz)) = true) :
    validSweepBL (stepOs 0 qo) qz = true :=
  bimp_spec (allBelow2_spec
    (fun qo q => !(validSweepBL qo (stepZ 0 (stepZ 0 q))) || validSweepBL (stepOs 0 qo) q)
    11 85 (Eq.refl true) hqo hqz) h

theorem vf_sweep_exit_nil {qo : ℕ} (hqo : qo < 11)
    (h : validSweepBL qo 0 = true) :
    validFront .mBL 0 qo 0 = true :=
  bimp_spec (allBelow_spec
    (fun qo => !(validSweepBL qo 0) || validFront .mBL 0 qo 0)
    11 (Eq.refl true) qo hqo) h

theorem vf_sweep_exit_z0 {qo : ℕ} (hqo : qo < 11)
    (h : validSweepBL qo (stepZ 0 0) = true) :
    validFront .mBL 0 qo (stepZ 0 0) = true :=
  bimp_spec (allBelow_spec
    (fun qo => !(validSweepBL qo (stepZ 0 0)) || validFront .mBL 0 qo (stepZ 0 0))
    11 (Eq.refl true) qo hqo) h

theorem vf_sweep_exit_0_zsucc_sub {sz qz2 : ℕ} (hsz : sz < 14) (hqz2 : qz2 < 85) :
    maskSubsetNat (maskSweepBL (stepZ 0 (stepZ (zSymSucc sz) qz2)))
      (maskFront .mBL (stepZ 0 (stepZ (zSymSucc sz) qz2))) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskSweepBL (stepZ 0 (stepZ (zSymSucc s) q)))
      (maskFront .mBL (stepZ 0 (stepZ (zSymSucc s) q))))
    14 85 (Eq.refl true) hsz hqz2

theorem vf_sweep_exit_zsucc_sub {sz qz1 : ℕ} (hsz : sz < 14) (hqz1 : qz1 < 85) :
    maskSubsetNat (maskSweepBL (stepZ (zSymSucc sz) qz1))
      (maskFront .mBL (stepZ (zSymSucc sz) qz1)) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskSweepBL (stepZ (zSymSucc s) q))
      (maskFront .mBL (stepZ (zSymSucc s) q)))
    14 85 (Eq.refl true) hsz hqz1

theorem sweepZeroPairs_valid : ∀ (Z Os : List ℕ),
    validSweepBL (classifyOs Os) (classifyZ Z) = true →
    ValidSeg (.mBL, 0, (sweepZeroPairs Z Os).2, (sweepZeroPairs Z Os).1)
  | [], Os, h => vf_sweep_exit_nil (classifyOs_lt Os) h
  | [0], Os, h => vf_sweep_exit_z0 (classifyOs_lt Os) h
  | 0 :: 0 :: Zs, Os, h =>
    sweepZeroPairs_valid Zs (0 :: Os) (vf_sweep_step (classifyOs_lt Os) (classifyZ_lt Zs) h)
  | 0 :: (z2 + 1) :: Zs2, Os, h => by
    simp only [sweepZeroPairs, ValidSeg, dCap, validFront, Nat.zero_mul, Nat.zero_add]
    exact maskSubsetNat_spec _ _ _ (vf_sweep_exit_0_zsucc_sub (zSym_lt z2) (classifyZ_lt Zs2)) h
  | (z + 1) :: Zs, Os, h => by
    simp only [sweepZeroPairs, ValidSeg, dCap, validFront, Nat.zero_mul, Nat.zero_add]
    exact maskSubsetNat_spec _ _ _ (vf_sweep_exit_zsucc_sub (zSym_lt z) (classifyZ_lt Zs)) h

theorem vf_mBL_z0_zsucc_sub {sz2 qz2 : ℕ} (hsz2 : sz2 < 14) (hqz2 : qz2 < 85) :
    maskSubsetNat (maskFront .mBL (stepZ 0 (stepZ (zSymSucc sz2) qz2)))
      (shiftD1EL (stepZ 0 (stepZ sz2 qz2))) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskFront .mBL (stepZ 0 (stepZ (zSymSucc s) q)))
      (shiftD1EL (stepZ 0 (stepZ s q))))
    14 85 (Eq.refl true) hsz2 hqz2

theorem vf_mBL_z1_sub {qz : ℕ} (hqz : qz < 85) :
    maskSubsetNat (maskFront .mBL (stepZ 1 qz)) (shiftD2BL qz) = true :=
  allBelow_spec
    (fun q => maskSubsetNat (maskFront .mBL (stepZ 1 q)) (shiftD2BL q))
    85 (Eq.refl true) qz hqz

theorem vf_mBL_zge2_sub {sz qz : ℕ} (hsz : sz < 14) (hqz : qz < 85) :
    maskSubsetNat (maskFront .mBL (stepZ (zSymSucc (zSymSucc sz)) qz))
      (shiftD1DR (stepZ 0 (stepZ sz qz))) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskFront .mBL (stepZ (zSymSucc (zSymSucc s)) q))
      (shiftD1DR (stepZ 0 (stepZ s q))))
    14 85 (Eq.refl true) hsz hqz

-- mEL finite closure lemmas
theorem vf_mEL_nil {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (h : validFront .mEL dc qo 0 = true) :
    validFront .mBL (dSucc (dSucc dc)) qo 0 = true :=
  bimp_spec (allBelow2_spec
    (fun d q => !(validFront .mEL d q 0) || validFront .mBL (dSucc (dSucc d)) q 0)
    16 11 (Eq.refl true) hdc hqo) h

theorem vf_mEL_z0_nil {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (h : validFront .mEL dc qo (stepZ 0 0) = true) :
    validFront .mEL (dSucc (dSucc (dSucc dc))) qo 0 = true :=
  bimp_spec (allBelow2_spec
    (fun d q => !(validFront .mEL d q (stepZ 0 0)) || validFront .mEL (dSucc (dSucc (dSucc d))) q 0)
    16 11 (Eq.refl true) hdc hqo) h

theorem vf_mEL_z00_nil {dc qo : ℕ} (hdc : dc < 16) (hqo : qo < 11)
    (h : validFront .mEL dc qo (stepZ 0 (stepZ 0 0)) = true) :
    validFront .mFR (dSucc dc) qo 0 = true :=
  bimp_spec (allBelow2_spec
    (fun d q => !(validFront .mEL d q (stepZ 0 (stepZ 0 0))) || validFront .mFR (dSucc d) q 0)
    16 11 (Eq.refl true) hdc hqo) h

theorem vf_mEL_z00_cons_sub {sz3 qz3 : ℕ} (hsz3 : sz3 < 14) (hqz3 : qz3 < 85) :
    maskSubsetNat (maskFront .mEL (stepZ 0 (stepZ 0 (stepZ sz3 qz3))))
      (shiftD1FR (stepZ (zSymSucc sz3) qz3)) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskFront .mEL (stepZ 0 (stepZ 0 (stepZ s q))))
      (shiftD1FR (stepZ (zSymSucc s) q)))
    14 85 (Eq.refl true) hsz3 hqz3

theorem vf_mEL_z01_sub {qz2 : ℕ} (hqz2 : qz2 < 85) :
    maskSubsetNat (maskFront .mEL (stepZ 0 (stepZ 1 qz2)))
      (shiftD2DR (stepZ 0 qz2)) = true :=
  allBelow_spec
    (fun q => maskSubsetNat (maskFront .mEL (stepZ 0 (stepZ 1 q))) (shiftD2DR (stepZ 0 q)))
    85 (Eq.refl true) qz2 hqz2

theorem vf_mEL_z0_zge2_sub {sz2 qz2 : ℕ} (hsz2 : sz2 < 14) (hqz2 : qz2 < 85) :
    maskSubsetNat (maskFront .mEL (stepZ 0 (stepZ (zSymSucc (zSymSucc sz2)) qz2)))
      (shiftD3EL (stepZ sz2 qz2)) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskFront .mEL (stepZ 0 (stepZ (zSymSucc (zSymSucc s)) q)))
      (shiftD3EL (stepZ s q)))
    14 85 (Eq.refl true) hsz2 hqz2

theorem vf_mEL_zge2_sub {sz qz : ℕ} (hsz : sz < 14) (hqz : qz < 85) :
    maskSubsetNat (maskFront .mEL (stepZ (zSymSucc (zSymSucc sz)) qz))
      (shiftD2BL (stepZ sz qz)) = true :=
  allBelow2_spec
    (fun s q => maskSubsetNat (maskFront .mEL (stepZ (zSymSucc (zSymSucc s)) q))
      (shiftD2BL (stepZ s q)))
    14 85 (Eq.refl true) hsz hqz

theorem segmented_step_sound (m : SegMode) (d : ℕ) (Os Z : List ℕ)
    (hv : ValidSeg (m, d, Os, Z)) :
    ∃ cfg', ((evalSegCfg m d Os Z) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mDR =>
    have hsl := slice11_testBit_2047 _ (dCap d) (classifyOs Os) (classifyOs_lt Os) hv
    have hbr := maskSubsetNat_spec _ _ _ (vf_mDR_slice_sub (dCap_lt d) (classifyZ_lt Z)) hsl
    have hqz_out := iterStepZ0_lt (dCap d + 1) (classifyZ_lt Z)
    cases Os with
    | nil =>
      refine ⟨evalCfg (.mEL, 0, [], prependZeros (d + 1) Z),
        step_mDR_drain_nil d Z,
        Or.inl ⟨(.mEL, 0, [], prependZeros (d + 1) Z), ?_, rfl⟩⟩
      simp only [ValidSeg, dCap, classifyOs, classifyZ_prependZeros,
        iterStepZ0_dCap d (classifyZ_lt Z)] at hbr ⊢
      exact maskAfterDR_bit0 hqz_out hbr
    | cons a Os' =>
      refine ⟨evalCfg (.mEL, a + 1, Os', prependZeros (d + 1) Z),
        step_mDR_drain_cons d a Os' Z,
        Or.inl ⟨(.mEL, a + 1, Os', prependZeros (d + 1) Z), ?_, rfl⟩⟩
      simp only [ValidSeg, dCap, classifyZ_prependZeros, iterStepZ0_dCap d (classifyZ_lt Z)]
      exact vf_mDR_cons_pop (dCap_lt a) (classifyOs_lt Os') hqz_out hbr
  | mFR =>
    have hsl := slice11_testBit_2047 _ (dCap d) (classifyOs Os) (classifyOs_lt Os) hv
    cases Os with
    | nil =>
      refine ⟨evalCfg (.mEL, 1, [], iterPush0Z d Z),
        step_mFR_drain_nil d Z,
        Or.inl ⟨(.mEL, 1, [], iterPush0Z d Z), ?_, rfl⟩⟩
      cases Z with
      | nil =>
        simp only [ValidSeg, iterPush0Z_nil, dCap, classifyOs, classifyZ] at hsl ⊢
        exact maskAfterFR_bit0 (by decide) (maskSubsetNat_spec _ _ _ (vf_mFR_z0_slice_sub (dCap_lt d)) hsl)
      | cons z Zs =>
        simp only [ValidSeg, iterPush0Z_cons, dCap, classifyOs, classifyZ,
          zSym_add, iterZSymSucc_dCap d (zSym_lt z)] at hsl ⊢
        have hdr := maskSubsetNat_spec _ _ _ (vf_mFR_zcons_slice_sub (dCap_lt d) (zSym_lt z) (classifyZ_lt Zs)) hsl
        exact maskAfterFR_bit0 (stepZ_lt (iterZSymSucc_lt (dCap d) (zSym_lt z)) (classifyZ_lt Zs)) hdr
    | cons a Os' =>
      refine ⟨evalCfg (.mEL, a + 2, Os', iterPush0Z d Z),
        step_mFR_drain_cons d a Os' Z,
        Or.inl ⟨(.mEL, a + 2, Os', iterPush0Z d Z), ?_, rfl⟩⟩
      cases Z with
      | nil =>
        simp only [ValidSeg, iterPush0Z_nil, dCap, classifyZ] at hsl ⊢
        have hdr := maskSubsetNat_spec _ _ _ (vf_mFR_z0_slice_sub (dCap_lt d)) hsl
        exact vf_mFR_cons_pop (dCap_lt a) (classifyOs_lt Os') (by decide) hdr
      | cons z Zs =>
        simp only [ValidSeg, iterPush0Z_cons, dCap, classifyZ,
          zSym_add, iterZSymSucc_dCap d (zSym_lt z)] at hsl ⊢
        have hdr := maskSubsetNat_spec _ _ _ (vf_mFR_zcons_slice_sub (dCap_lt d) (zSym_lt z) (classifyZ_lt Zs)) hsl
        exact vf_mFR_cons_pop (dCap_lt a) (classifyOs_lt Os')
          (stepZ_lt (iterZSymSucc_lt (dCap d) (zSym_lt z)) (classifyZ_lt Zs)) hdr
  | mBL =>
    rcases Z with _ | ⟨_ | _ | z, Zs⟩
    · refine ⟨evalCfg (.mDR, d + 1, Os, [0]), step_mBL_nil d Os,
        Or.inl ⟨(.mDR, d + 1, Os, [0]), vf_mBL_nil (dCap_lt d) (classifyOs_lt Os) hv, rfl⟩⟩
    · rcases Zs with _ | ⟨_ | z2, Zs2⟩
      · refine ⟨evalCfg (.mEL, d + 1, Os, [0]), step_mBL_z0_nil d Os,
          Or.inl ⟨(.mEL, d + 1, Os, [0]), vf_mBL_z0_nil (dCap_lt d) (classifyOs_lt Os) hv, rfl⟩⟩
      · have h1 := step_mBL_z00 d Os Zs2
        have hsw := step_mBL_z00_sweep Zs2 (d :: Os)
        refine ⟨evalCfg (.mBL, 0, (sweepZeroPairs Zs2 (d :: Os)).2, (sweepZeroPairs Zs2 (d :: Os)).1),
          stepPlus_stepStar_stepPlus h1 hsw,
          Or.inl ⟨(.mBL, 0, (sweepZeroPairs Zs2 (d :: Os)).2, (sweepZeroPairs Zs2 (d :: Os)).1),
            ?_, rfl⟩⟩
        have hen := vf_mBL_z00_enter (dCap_lt d) (classifyOs_lt Os) (classifyZ_lt Zs2) hv
        exact sweepZeroPairs_valid Zs2 (d :: Os) hen
      · refine ⟨evalCfg (.mEL, d + 1, Os, 0 :: z2 :: Zs2),
          step_mBL_z0_zsucc d z2 Os Zs2,
          Or.inl ⟨(.mEL, d + 1, Os, 0 :: z2 :: Zs2), ?_, rfl⟩⟩
        simp only [ValidSeg, dCap, classifyZ, zSym] at hv ⊢
        rw [← shiftD1EL_spec (dCap_lt d) (classifyOs_lt Os)
          (stepZ_lt (by decide) (stepZ_lt (zSym_lt z2) (classifyZ_lt Zs2)))]
        exact maskSubsetNat_spec _ _ _ (vf_mBL_z0_zsucc_sub (zSym_lt z2) (classifyZ_lt Zs2)) hv
    · refine ⟨evalCfg (.mBL, d + 2, Os, Zs), step_mBL_z1 d Os Zs,
        Or.inl ⟨(.mBL, d + 2, Os, Zs), ?_, rfl⟩⟩
      have hv' : (maskFront .mBL (stepZ 1 (classifyZ Zs))).testBit (dCap d * 11 + classifyOs Os) = true := hv
      simp only [ValidSeg, dCap]
      rw [← shiftD2BL_spec (dCap_lt d) (classifyOs_lt Os) (classifyZ_lt Zs)]
      exact maskSubsetNat_spec _ _ _ (vf_mBL_z1_sub (classifyZ_lt Zs)) hv'
    · refine ⟨evalCfg (.mDR, d + 1, Os, 0 :: z :: Zs), step_mBL_zge2 d z Os Zs,
        Or.inl ⟨(.mDR, d + 1, Os, 0 :: z :: Zs), ?_, rfl⟩⟩
      simp only [ValidSeg, dCap, classifyZ, zSym] at hv ⊢
      rw [← shiftD1DR_spec (dCap_lt d) (classifyOs_lt Os)
        (stepZ_lt (by decide) (stepZ_lt (zSym_lt z) (classifyZ_lt Zs)))]
      exact maskSubsetNat_spec _ _ _ (vf_mBL_zge2_sub (zSym_lt z) (classifyZ_lt Zs)) hv
  | mEL =>
    rcases Z with _ | ⟨_ | _ | z, Zs⟩
    · refine ⟨evalCfg (.mBL, d + 2, Os, []), step_mEL_nil d Os,
        Or.inl ⟨(.mBL, d + 2, Os, []), vf_mEL_nil (dCap_lt d) (classifyOs_lt Os) hv, rfl⟩⟩
    · rcases Zs with _ | ⟨_ | _ | z2, Zs2⟩
      · refine ⟨evalCfg (.mEL, d + 3, Os, []), step_mEL_z0_nil d Os,
          Or.inl ⟨(.mEL, d + 3, Os, []), vf_mEL_z0_nil (dCap_lt d) (classifyOs_lt Os) hv, rfl⟩⟩
      · refine ⟨evalCfg (.mFR, d + 1, Os, push0Z Zs2), step_mEL_z00 d Os Zs2,
          Or.inl ⟨(.mFR, d + 1, Os, push0Z Zs2), ?_, rfl⟩⟩
        cases Zs2 with
        | nil => exact vf_mEL_z00_nil (dCap_lt d) (classifyOs_lt Os) hv
        | cons z3 Zs3 =>
          simp only [ValidSeg, dCap, push0Z, classifyZ, zSym] at hv ⊢
          rw [← shiftD1FR_spec (dCap_lt d) (classifyOs_lt Os)
            (stepZ_lt (zSymSucc_lt (zSym z3)) (classifyZ_lt Zs3))]
          exact maskSubsetNat_spec _ _ _ (vf_mEL_z00_cons_sub (zSym_lt z3) (classifyZ_lt Zs3)) hv
      · refine ⟨evalCfg (.mDR, d + 2, Os, 0 :: Zs2), step_mEL_z01 d Os Zs2,
          Or.inl ⟨(.mDR, d + 2, Os, 0 :: Zs2), ?_, rfl⟩⟩
        have hv' : (maskFront .mEL (stepZ 0 (stepZ 1 (classifyZ Zs2)))).testBit
            (dCap d * 11 + classifyOs Os) = true := hv
        simp only [ValidSeg, dCap, classifyZ, zSym]
        rw [← shiftD2DR_spec (dCap_lt d) (classifyOs_lt Os) (stepZ_lt (by decide) (classifyZ_lt Zs2))]
        exact maskSubsetNat_spec _ _ _ (vf_mEL_z01_sub (classifyZ_lt Zs2)) hv'
      · refine ⟨evalCfg (.mEL, d + 3, Os, z2 :: Zs2), step_mEL_z0_zge2 d z2 Os Zs2,
          Or.inl ⟨(.mEL, d + 3, Os, z2 :: Zs2), ?_, rfl⟩⟩
        simp only [ValidSeg, dCap, classifyZ, zSym] at hv ⊢
        rw [← shiftD3EL_spec (dCap_lt d) (classifyOs_lt Os) (stepZ_lt (zSym_lt z2) (classifyZ_lt Zs2))]
        exact maskSubsetNat_spec _ _ _ (vf_mEL_z0_zge2_sub (zSym_lt z2) (classifyZ_lt Zs2)) hv
    · exact ⟨cfgHaltA d Os Zs, step_mEL_z1_halt d Os Zs, Or.inr (step_cfgHaltA_isNone d Os Zs)⟩
    · refine ⟨evalCfg (.mBL, d + 2, Os, z :: Zs), step_mEL_zge2 d z Os Zs,
        Or.inl ⟨(.mBL, d + 2, Os, z :: Zs), ?_, rfl⟩⟩
      simp only [ValidSeg, dCap, classifyZ, zSym] at hv ⊢
      rw [← shiftD2BL_spec (dCap_lt d) (classifyOs_lt Os) (stepZ_lt (zSym_lt z) (classifyZ_lt Zs))]
      exact maskSubsetNat_spec _ _ _ (vf_mEL_zge2_sub (zSym_lt z) (classifyZ_lt Zs)) hv

theorem segmented_system_closed :
    ∀ s : SegState, ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rintro ⟨m, d, Os, Z⟩ hv
  exact segmented_step_sound m d Os Z hv

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mDR, .mFR, .mBL, .mEL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, validSeg_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF
