module

public import SymPlGH.Evaluation.Odd.Record.KernelCaps
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessRaw
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListNatMember

/-!
# The overlap of the kernel test as a program

See Section 15.

The input of the kernel test (`kernelRaw`) is computed from the two pairs and the window by list programs
(`kernelRawProgram`, `kernelRawProgram_run`). The covered positions are those of the caps of the first pair; the class
of a position is read by membership tests; the rank of a covered position among the covered positions is the number
of covered positions below it (`rankK_eq_count`); every block is placed by an arithmetic program on its positions with
the class data and relabelled to its twisted spinor by a fixed table (`tKeyProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap Twist Tests WitnessProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

/-! ### Ranks as counts -/

/-- **The rank of a position in its class** is the number of positions of the class below it. -/
theorem rankK_eq_count {cls : ℕ → Fin 3} {n p : ℕ} (hp : p < n) :
    rankK cls n p = ((List.range p).filter fun q => cls q = cls p).length := by
  unfold rankK idxK
  obtain ⟨k, rfl⟩ : ∃ k, n = p + (k + 1) := ⟨n - p - 1, by omega⟩
  rw [List.range_add, List.range_succ_eq_map, List.map_cons, List.filter_append,
    List.filter_cons_of_pos (by simp), Nat.add_zero, List.idxOf_append_of_notMem, List.idxOf_cons_self, add_zero]
  simp [List.mem_filter, List.mem_range]

/-- The positions of class `0` are as many as the covered positions below `n`. -/
theorem length_idxK_zero (cov Y : List ℕ) (n : ℕ) :
    (idxK (kcls cov Y) n 0).length = ((List.range n).filter fun q => decide (q ∈ cov)).length := by
  unfold idxK
  congr 1
  exact List.filter_congr fun q _ => by simp [kcls_eq_zero]

/-- The rank of a covered position is the number of covered positions below it. -/
theorem rankK_kcls {cov Y : List ℕ} {n p : ℕ} (hp : p < n) (hc : p ∈ cov) :
    rankK (kcls cov Y) n p = ((List.range p).filter fun q => decide (q ∈ cov)).length := by
  rw [rankK_eq_count hp, kcls_eq_zero.mpr hc]
  congr 1
  exact List.filter_congr fun q _ => by simp [kcls_eq_zero]

/-! ### Membership -/

/-- Membership of a number in a list of numbers (`natMemberProgram`). -/
abbrev memProgram : Program (ℕ × List ℕ) Bool (prodBitEncoding NB NL) BB := natMemberProgram

/-- The membership program decides membership of `i` in `l`. -/
theorem memProgram_run (i : ℕ) (l : List ℕ) : memProgram.run (i, l) = decide (i ∈ l) :=
  natMemberProgram_run i l

/-! ### Positions of the copies from the class data -/

/-- The encoding of a position with the class data: the positions below the length, the covered positions and the
window. -/
abbrev CtxB := prodBitEncoding NL (prodBitEncoding NL NL)

/-- The encoding of a position with the class data. -/
abbrev PCB := prodBitEncoding NB CtxB

/-- The class data of the positions below `n` with the covered positions `cov` and the window `Y`. -/
abbrev ctxOf (n : ℕ) (cov Y : List ℕ) : List ℕ × (List ℕ × List ℕ) := (List.range n, (cov, Y))

/-- The position. -/
def posProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB := projectFirst NB CtxB

/-- The positions below the length. -/
def rangeP : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) PCB NL :=
  (projectFirst NL (prodBitEncoding NL NL)).comp (projectSecond NB CtxB)

/-- The covered positions. -/
def covProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) PCB NL :=
  (projectFirst NL NL).comp ((projectSecond NL (prodBitEncoding NL NL)).comp (projectSecond NB CtxB))

/-- The window. -/
def winProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) PCB NL :=
  (projectSecond NL NL).comp ((projectSecond NL (prodBitEncoding NL NL)).comp (projectSecond NB CtxB))

/-- Whether the position is covered. -/
def inCovProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB := memProgram.comp (posProgram.fanout covProgram)

/-- Whether the position is in the window. -/
def inWinProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB := memProgram.comp (posProgram.fanout winProgram)

/-- The length. -/
def lenP : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB := (lengthFramedList NB).comp rangeP

/-- The number of covered positions below a number computed from the input. -/
def countBelowProgram (k : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB) :
    Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB :=
  (lengthFramedList NB).comp (retainedFramedFilter PCB NB ((framedPrefixRange NB).comp (k.fanout rangeP))
    (memProgram.comp ((projectSecond PCB NB).fanout (covProgram.comp (projectFirst PCB NB)))))

/-- The position in the second copy. -/
def posR2Program : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB := addP lenP posProgram

/-- The position in the third copy. -/
def posR3Program : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB := addP (addP lenP lenP) (countBelowProgram posProgram)

/-- The position in the fourth copy. -/
def posR4Program : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB :=
  addP (addP (addP lenP lenP) (countBelowProgram lenP)) (countBelowProgram posProgram)

/-- The placement of the tree of the first word among the bras. -/
def posBraAP : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB := iteProgram inCovProgram posR3Program (iteProgram inWinProgram posR2Program posProgram)

/-- The placement of the tree of the second word among the bras. -/
def posBraBP : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB := iteProgram inCovProgram posR4Program (iteProgram inWinProgram posProgram posR2Program)

/-- No twist. -/
def twNoProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB := constant PCB BB false

/-- The twist at the window. -/
def twWinProgram : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB := iteProgram inCovProgram twNoProgram inWinProgram

section Runs

variable (n p : ℕ) (cov Y : List ℕ)

/-- The program `inCovProgram` decides whether the position is covered. -/
theorem inCovProgram_run : inCovProgram.run (p, ctxOf n cov Y) = decide (p ∈ cov) := memProgram_run p cov

/-- The program `inWinProgram` decides whether the position is in the window. -/
theorem inWinProgram_run : inWinProgram.run (p, ctxOf n cov Y) = decide (p ∈ Y) := memProgram_run p Y

/-- The program `lenP` returns the length `n`. -/
theorem lenP_run : lenP.run (p, ctxOf n cov Y) = n := by
  simp [lenP, rangeP, lengthFramedList_run]

/-- The program `countBelowProgram k` counts the covered positions below the output of `k`, capped at `n`. -/
theorem countBelowProgram_run (k : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB) :
    (countBelowProgram k).run (p, ctxOf n cov Y) =
      ((List.range (min (k.run (p, ctxOf n cov Y)) n)).filter fun q => decide (q ∈ cov)).length := by
  simp only [countBelowProgram, Program.comp_run, retainedFramedFilter_run, Program.fanout_run, framedPrefixRange_run,
    lengthFramedList_run, projectFirst_run, projectSecond_run]
  simp [rangeP, covProgram]

/-- The program `posR2Program` computes the position `kR2 n p`. -/
theorem posR2Program_run : posR2Program.run (p, ctxOf n cov Y) = kR2 n p := by
  simp [posR2Program, addP_run, lenP_run, posProgram, kR2]

/-- At a covered position below `n`, the program `posR3Program` computes the position `kR3`. -/
theorem posR3Program_run (hp : p < n) (hc : p ∈ cov) : posR3Program.run (p, ctxOf n cov Y) = kR3 (kcls cov Y) n p := by
  simp only [posR3Program, addP_run, lenP_run, countBelowProgram_run]
  rw [show posProgram.run (p, ctxOf n cov Y) = p from rfl, Nat.min_eq_left hp.le, kR3, rankK_kcls hp hc]
  ring

/-- At a covered position below `n`, the program `posR4Program` computes the position `kR4`. -/
theorem posR4Program_run (hp : p < n) (hc : p ∈ cov) : posR4Program.run (p, ctxOf n cov Y) = kR4 (kcls cov Y) n p := by
  simp only [posR4Program, addP_run, lenP_run, countBelowProgram_run]
  rw [show posProgram.run (p, ctxOf n cov Y) = p from rfl, Nat.min_eq_left hp.le, Nat.min_self, kR4, rankK_kcls hp hc,
    length_idxK_zero]
  ring

/-- The program `posBraAP` computes the bra position `kBraA`. -/
theorem posBraAP_run (hp : p ∈ cov → p < n) : posBraAP.run (p, ctxOf n cov Y) = kBraA (kcls cov Y) n p := by
  rcases fin3_cases (kcls cov Y p) with hc | hc | hc
  · have hcov := kcls_eq_zero.mp hc
    rw [kBraA_of_zero hc, ← posR3Program_run n p cov Y (hp hcov) hcov]
    simp [posBraAP, iteProgram_run, inCovProgram_run, hcov]
  · obtain ⟨hcov, hY⟩ := kcls_eq_one.mp hc
    rw [kBraA_of_one hc, ← posR2Program_run n p cov Y]
    simp [posBraAP, iteProgram_run, inCovProgram_run, inWinProgram_run, hcov, hY]
  · obtain ⟨hcov, hY⟩ := kcls_eq_two.mp hc
    rw [kBraA_of_two hc]
    simp [posBraAP, iteProgram_run, inCovProgram_run, inWinProgram_run, hcov, hY, posProgram]

/-- The program `posBraBP` computes the bra position `kBraB`. -/
theorem posBraBP_run (hp : p ∈ cov → p < n) : posBraBP.run (p, ctxOf n cov Y) = kBraB (kcls cov Y) n p := by
  rcases fin3_cases (kcls cov Y p) with hc | hc | hc
  · have hcov := kcls_eq_zero.mp hc
    rw [kBraB_of_zero hc, ← posR4Program_run n p cov Y (hp hcov) hcov]
    simp [posBraBP, iteProgram_run, inCovProgram_run, hcov]
  · obtain ⟨hcov, hY⟩ := kcls_eq_one.mp hc
    rw [kBraB_of_one hc]
    simp [posBraBP, iteProgram_run, inCovProgram_run, inWinProgram_run, hcov, hY, posProgram]
  · obtain ⟨hcov, hY⟩ := kcls_eq_two.mp hc
    rw [kBraB_of_two hc, ← posR2Program_run n p cov Y]
    simp [posBraBP, iteProgram_run, inCovProgram_run, inWinProgram_run, hcov, hY]

/-- The program `twNoProgram` returns `false`. -/
theorem twNoProgram_run : twNoProgram.run (p, ctxOf n cov Y) = false := rfl

/-- The program `twWinProgram` decides whether the position is of class `1`, in the window and not covered. -/
theorem twWinProgram_run : twWinProgram.run (p, ctxOf n cov Y) = decide (kcls cov Y p = 1) := by
  rw [show decide (kcls cov Y p = 1) = (!decide (p ∈ cov) && decide (p ∈ Y)) by
    by_cases h1 : p ∈ cov <;> by_cases h2 : p ∈ Y <;> simp [kcls_eq_one, h1, h2]]
  by_cases h1 : p ∈ cov <;> simp [twWinProgram, iteProgram_run, inCovProgram_run, inWinProgram_run, twNoProgram_run, h1]

end Runs

/-! ### The covered letters of a word -/

/-- The entries of an enumerated word whose positions are covered are the entries at the covered positions of the
shifted range. -/
theorem enum_filter_snd {α : Type} (cov : List ℕ) : ∀ (w : List α) (k : ℕ),
    ((w.mapIdx fun i t => (i + k, t)).filter fun e => decide (e.1 ∈ cov)).map Prod.snd =
      ((List.range' k w.length).filter fun q => decide (q ∈ cov)).filterMap fun i => w[i - k]?
  | [], _ => rfl
  | t :: w, k => by
    have ih := enum_filter_snd cov w (k + 1)
    have hmap : List.mapIdx (fun i t => (i + 1 + k, t)) w = List.mapIdx (fun i t => (i + (k + 1), t)) w := by
      congr 1
      funext i t
      congr 1
      omega
    have hrest : (((List.range' (k + 1) w.length).filter fun q => decide (q ∈ cov)).filterMap
        fun i => (t :: w)[i - k]?) =
        ((List.range' (k + 1) w.length).filter fun q => decide (q ∈ cov)).filterMap fun i => w[i - (k + 1)]? := by
      refine List.filterMap_congr rfl fun i hi => ?_
      have hi' := List.mem_range'_1.mp (List.mem_filter.mp hi).1
      rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
    rw [List.mapIdx_cons, List.length_cons, List.range'_succ, List.filter_cons, List.filter_cons, Nat.zero_add,
      hmap]
    by_cases hk : k ∈ cov
    · simp only [hk, decide_true, ↓reduceIte, List.map_cons, List.filterMap_cons, Nat.sub_self,
        List.getElem?_cons_zero]
      rw [ih, hrest]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih, hrest]

/-- **The covered letters of a word** are the letters at the covered positions, read off the enumerated word. -/
theorem selW_eq_enum {S : SiteAlphabet} (cov Y : List ℕ) {n : ℕ} (w : List (Fin S.types)) (hw : w.length = n) :
    ((w.mapIdx fun i t => (i, t)).filter fun e => decide (e.1 ∈ cov)).map Prod.snd = selW (kcls cov Y) n 0 w := by
  have h := enum_filter_snd cov w 0
  simp only [Nat.add_zero, Nat.sub_zero] at h
  rw [h, ← List.range_eq_range', hw]
  unfold selW idxK
  congr 1
  exact List.filter_congr fun q _ => by simp [kcls_eq_zero]

/-! ### Placing the blocks with the class data -/

section Place

variable {L' : ExactFieldPresentation} {S : SiteAlphabet} (sp : SpinorList L' S)

/-- The positions of a block with the class data attached. -/
def posAttachC : Program (Block sp.size × (List ℕ × (List ℕ × List ℕ))) (List (ℕ × (List ℕ × (List ℕ × List ℕ))))
    (prodBitEncoding (Doubling.blockBits sp.size) CtxB) (listBitEncoding PCB) :=
  (attachRetainedToFramedList NB CtxB).comp
    (((projectSecond (finBitEncoding sp.size) NL).comp (projectFirst (Doubling.blockBits sp.size) CtxB)).fanout
      (projectSecond (Doubling.blockBits sp.size) CtxB))

/-- **One block placed** by a position program and a twist program on the class data. -/
def placeOneC (pos : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB)
    (tw : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB) :
    Program (Block sp.size × (List ℕ × (List ℕ × List ℕ))) (Block (twistSpinors sp).size)
      (prodBitEncoding (Doubling.blockBits sp.size) CtxB) (Doubling.blockBits (twistSpinors sp).size) :=
  let kOf := (projectFirst (finBitEncoding sp.size) NL).comp (projectFirst (Doubling.blockBits sp.size) CtxB)
  let bits := (mapFramedList tw).comp (posAttachC sp)
  ((tKeyProgram sp).comp (kOf.fanout bits)).fanout ((mapFramedList pos).comp (posAttachC sp))

/-- The program `placeOneC` places a block by the position and twist programs evaluated in the context. -/
theorem placeOneC_run (pos : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB)
    (tw : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB) (β : Block sp.size)
    (ctx : List ℕ × (List ℕ × List ℕ)) (h : β.2.length = (sp.sites β.1).length) :
    (placeOneC sp pos tw).run (β, ctx) =
      placeBlock sp (fun p => tw.run (p, ctx)) (fun p => pos.run (p, ctx)) β := by
  have e : (placeOneC sp pos tw).run (β, ctx) =
      ((tKeyProgram sp).run (β.1, (β.2.map fun p => (p, ctx)).map tw.run),
        (β.2.map fun p => (p, ctx)).map pos.run) := rfl
  rw [e, tKeyProgram_run sp _ _ (by simpa using h)]
  unfold placeBlock tKey
  simp only [List.map_map, List.length_map, h, ↓reduceDIte, Function.comp_def, Prod.mk.injEq, and_true]
  congr 1
  funext j
  have hj : j.val < β.2.length := lt_of_lt_of_eq j.2 h.symm
  simp [List.getElem?_eq_getElem hj]

/-- **A block list placed** by a position program and a twist program on the class data. -/
def placeListC (pos : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB)
    (tw : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB) :
    Program (List (Block sp.size) × (List ℕ × (List ℕ × List ℕ))) (List (Block (twistSpinors sp).size))
      (prodBitEncoding (listBitEncoding (Doubling.blockBits sp.size)) CtxB)
      (listBitEncoding (Doubling.blockBits (twistSpinors sp).size)) :=
  (mapFramedList (placeOneC sp pos tw)).comp (attachRetainedToFramedList (Doubling.blockBits sp.size) CtxB)

/-- The program `placeListC` places every block of a list by the position and twist programs. -/
theorem placeListC_run (pos : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB)
    (tw : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB) (bl : List (Block sp.size))
    (ctx : List ℕ × (List ℕ × List ℕ)) (h : ∀ β ∈ bl, β.2.length = (sp.sites β.1).length) :
    (placeListC sp pos tw).run (bl, ctx) =
      bl.map (placeBlock sp (fun p => tw.run (p, ctx)) (fun p => pos.run (p, ctx))) := by
  have e : (placeListC sp pos tw).run (bl, ctx) = (bl.map fun β => (β, ctx)).map (placeOneC sp pos tw).run := rfl
  rw [e, List.map_map]
  exact List.map_congr_left fun β hβ => placeOneC_run sp pos tw β ctx (h β hβ)

/-- Placing a block depends only on the twist function and on the position function at the positions of the block. -/
theorem placeBlock_congr {τ τ' : ℕ → Bool} {f f' : ℕ → ℕ} (β : Block sp.size) (hτ : ∀ p, τ p = τ' p)
    (hf : ∀ p ∈ β.2, f p = f' p) : placeBlock sp τ f β = placeBlock sp τ' f' β := by
  have e : τ = τ' := funext hτ
  subst e
  unfold placeBlock
  rw [List.map_congr_left hf]

/-! ### The input of the kernel test -/

set_option quotPrecheck false in
local notation "FT" => finBitEncoding S.types
set_option quotPrecheck false in
local notation "WB" => listBitEncoding (finBitEncoding S.types)
set_option quotPrecheck false in
local notation "BLm" => listBitEncoding (Doubling.blockBits sp.size)
set_option quotPrecheck false in
local notation "BLt" => listBitEncoding (Doubling.blockBits (twistSpinors sp).size)
set_option quotPrecheck false in
local notation "RB" => rawProductPairBits S sp.size
set_option quotPrecheck false in
local notation "KIB" =>
  prodBitEncoding (prodBitEncoding (rawProductPairBits S sp.size) (rawProductPairBits S sp.size)) NL

/-- The word of a pair. -/
def wordRP : Program (RawProductPair S sp.size) (List (Fin S.types)) RB WB :=
  projectFirst WB (prodBitEncoding BLm BLm)

/-- The trees of a pair. -/
def ketsRP : Program (RawProductPair S sp.size) (List (Block sp.size)) RB BLm :=
  (projectFirst BLm BLm).comp (projectSecond WB (prodBitEncoding BLm BLm))

/-- The caps of a pair. -/
def brasRP : Program (RawProductPair S sp.size) (List (Block sp.size)) RB BLm :=
  (projectSecond BLm BLm).comp (projectSecond WB (prodBitEncoding BLm BLm))

/-- The first pair. -/
def rawAK :
    Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (RawProductPair S sp.size) KIB RB :=
  (projectFirst RB RB).comp (projectFirst (prodBitEncoding RB RB) NL)

/-- The second pair. -/
def rawBK :
    Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (RawProductPair S sp.size) KIB RB :=
  (projectSecond RB RB).comp (projectFirst (prodBitEncoding RB RB) NL)

/-- The window. -/
def winK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List ℕ) KIB NL :=
  projectSecond (prodBitEncoding RB RB) NL

/-- The covered positions: the positions of the caps of the first pair. -/
def covK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List ℕ) KIB NL :=
  (flattenFramedList NB).comp ((mapFramedList (projectSecond (finBitEncoding sp.size) NL)).comp
    ((brasRP sp).comp (rawAK sp)))

/-- The positions below the length of the first word. -/
def rangeK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List ℕ) KIB NL :=
  (framedPrefixRange FT).comp (((lengthFramedList FT).comp ((wordRP sp).comp (rawAK sp))).fanout
    ((wordRP sp).comp (rawAK sp)))

/-- The class data. -/
def ctxK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List ℕ × (List ℕ × List ℕ))
    KIB CtxB :=
  (rangeK sp).fanout ((covK sp).fanout (winK sp))

/-- The covered letters of a word computed from the input. -/
def selK (w : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Fin S.types)) KIB WB) :
    Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Fin S.types)) KIB WB :=
  (mapFramedList (projectSecond NB FT)).comp
    ((retainedFramedFilter (prodBitEncoding NL WB) (prodBitEncoding NB FT)
      ((enumerateFramedList FT).comp (projectSecond NL WB))
      (memProgram.comp (((projectFirst NB FT).comp
        (projectSecond (prodBitEncoding NL WB) (prodBitEncoding NB FT))).fanout
        ((projectFirst NL WB).comp (projectFirst (prodBitEncoding NL WB) (prodBitEncoding NB FT)))))).comp
      ((covK sp).fanout w))

/-- The word of the kernel test. -/
def wordK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Fin S.types)) KIB WB :=
  (appendFramedList FT).comp (((appendFramedList FT).comp (((appendFramedList FT).comp
    (((wordRP sp).comp (rawAK sp)).fanout ((wordRP sp).comp (rawBK sp)))).fanout
      (selK sp ((wordRP sp).comp (rawAK sp))))).fanout (selK sp ((wordRP sp).comp (rawBK sp))))

/-- A block list of the input placed with the class data. -/
def placedK
    (bl : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Block sp.size)) KIB BLm)
    (pos : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB)
    (tw : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB) :
    Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Block (twistSpinors sp).size))
      KIB BLt :=
  (placeListC sp pos tw).comp (bl.fanout (ctxK sp))

/-- Four block lists side by side. -/
def app4K (a b c d : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ)
    (List (Block (twistSpinors sp).size)) KIB BLt) :
    Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Block (twistSpinors sp).size))
      KIB BLt :=
  (appendFramedList (Doubling.blockBits (twistSpinors sp).size)).comp
    (((appendFramedList (Doubling.blockBits (twistSpinors sp).size)).comp
      (((appendFramedList (Doubling.blockBits (twistSpinors sp).size)).comp (a.fanout b)).fanout c)).fanout d)

/-- The kets of the kernel test. -/
def ketsK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ)
    (List (Block (twistSpinors sp).size)) KIB BLt :=
  app4K sp (placedK sp ((ketsRP sp).comp (rawAK sp)) posProgram twNoProgram)
    (placedK sp ((brasRP sp).comp (rawBK sp)) posR4Program twNoProgram)
    (placedK sp ((brasRP sp).comp (rawAK sp)) posR3Program twNoProgram)
    (placedK sp ((ketsRP sp).comp (rawBK sp)) posR2Program twNoProgram)

/-- The bras of the kernel test. -/
def brasK : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ)
    (List (Block (twistSpinors sp).size)) KIB BLt :=
  app4K sp (placedK sp ((brasRP sp).comp (rawAK sp)) posProgram twNoProgram)
    (placedK sp ((ketsRP sp).comp (rawBK sp)) posBraBP twWinProgram)
    (placedK sp ((ketsRP sp).comp (rawAK sp)) posBraAP twNoProgram)
    (placedK sp ((brasRP sp).comp (rawBK sp)) posR2Program twNoProgram)

/-- **The input of the kernel test as a program** on the two pairs and the window. -/
def kernelRawProgram : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ)
    (RawProductPair S (twistSpinors sp).size) KIB (rawProductPairBits S (twistSpinors sp).size) :=
  (wordK sp).fanout ((ketsK sp).fanout (brasK sp))

section Run

variable (raw raw' : RawProductPair S sp.size) (Y : List ℕ)

/-- The context program returns the length, the covered positions of the caps of the first pair, and the window. -/
theorem ctxK_run : (ctxK sp).run ((raw, raw'), Y) = ctxOf raw.1.length (Overlap.positions raw.2.2) Y := by
  simp only [ctxK, rangeK, covK, Program.comp_run, Program.fanout_run, framedPrefixRange_run, lengthFramedList_run,
    flattenFramedList_run, mapFramedList_run, Nat.min_self]
  rfl

/-- The program `selK` selects the sites of the computed word at a class of positions. -/
theorem selK_run
    (w : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ) (List (Fin S.types)) KIB WB)
    (hw : (w.run ((raw, raw'), Y)).length = raw.1.length) :
    (selK sp w).run ((raw, raw'), Y) =
      selW (kcls (Overlap.positions raw.2.2) Y) raw.1.length 0 (w.run ((raw, raw'), Y)) := by
  rw [← selW_eq_enum (Overlap.positions raw.2.2) Y _ hw]
  simp only [selK, covK, Program.comp_run, Program.fanout_run, retainedFramedFilter_run, enumerateFramedList_run,
    mapFramedList_run, flattenFramedList_run, projectFirst_run, projectSecond_run, memProgram_run]
  rfl

/-- The program `placedK` places every computed block by the position and twist programs in the context of the pair.
-/
theorem placedK_run (bl : Program ((RawProductPair S sp.size × RawProductPair S sp.size) × List ℕ)
      (List (Block sp.size)) KIB BLm)
    (pos : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ PCB NB)
    (tw : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) Bool PCB BB)
    (h : ∀ β ∈ bl.run ((raw, raw'), Y), β.2.length = (sp.sites β.1).length) :
    (placedK sp bl pos tw).run ((raw, raw'), Y) = (bl.run ((raw, raw'), Y)).map (placeBlock sp
      (fun p => tw.run (p, ctxOf raw.1.length (Overlap.positions raw.2.2) Y))
      (fun p => pos.run (p, ctxOf raw.1.length (Overlap.positions raw.2.2) Y))) := by
  have e : (placedK sp bl pos tw).run ((raw, raw'), Y) =
      (placeListC sp pos tw).run (bl.run ((raw, raw'), Y), (ctxK sp).run ((raw, raw'), Y)) := rfl
  rw [e, ctxK_run, placeListC_run sp pos tw _ _ h]

/-- **The program of the input of the kernel test computes it** on pairs whose second word has the length of the
first, whose blocks have as many positions as sites, and whose caps of the second pair lie on the covered positions of
the first, below its length. -/
theorem kernelRawProgram_run (hlen : raw'.1.length = raw.1.length)
    (hcov : ∀ p ∈ Overlap.positions raw.2.2, p < raw.1.length)
    (hsub : ∀ p ∈ Overlap.positions raw'.2.2, p ∈ Overlap.positions raw.2.2)
    (hsites : ∀ β ∈ raw.2.1 ++ raw.2.2 ++ raw'.2.1 ++ raw'.2.2, β.2.length = (sp.sites β.1).length) :
    (kernelRawProgram sp).run ((raw, raw'), Y) = kernelRaw sp (kcls (Overlap.positions raw.2.2) Y) raw raw' := by
  have s1 : ∀ β ∈ raw.2.1, β.2.length = (sp.sites β.1).length := fun β hβ => hsites β (by simp [hβ])
  have s2 : ∀ β ∈ raw.2.2, β.2.length = (sp.sites β.1).length := fun β hβ => hsites β (by simp [hβ])
  have s3 : ∀ β ∈ raw'.2.1, β.2.length = (sp.sites β.1).length := fun β hβ => hsites β (by simp [hβ])
  have s4 : ∀ β ∈ raw'.2.2, β.2.length = (sp.sites β.1).length := fun β hβ => hsites β (by simp [hβ])
  have mem : ∀ {bl : List (Block sp.size)} {β : Block sp.size} {p : ℕ}, β ∈ bl → p ∈ β.2 → p ∈ Overlap.positions bl :=
    fun hβ hp => List.mem_flatMap.mpr ⟨_, hβ, hp⟩
  have hword : (wordK sp).run ((raw, raw'), Y) = kernelWord (kcls (Overlap.positions raw.2.2) Y) raw.1 raw'.1 := by
    have e : (wordK sp).run ((raw, raw'), Y) = raw.1 ++ raw'.1 ++
        (selK sp ((wordRP sp).comp (rawAK sp))).run ((raw, raw'), Y) ++
          (selK sp ((wordRP sp).comp (rawBK sp))).run ((raw, raw'), Y) := rfl
    rw [e, selK_run sp raw raw' Y _ rfl, selK_run sp raw raw' Y _ hlen]
    rfl
  have hkets : (ketsK sp).run ((raw, raw'), Y) =
      raw.2.1.map (placeBlock sp (fun _ => false) id) ++
        raw'.2.2.map (placeBlock sp (fun _ => false) (kR4 (kcls (Overlap.positions raw.2.2) Y) raw.1.length)) ++
        raw.2.2.map (placeBlock sp (fun _ => false) (kR3 (kcls (Overlap.positions raw.2.2) Y) raw.1.length)) ++
        raw'.2.1.map (placeBlock sp (fun _ => false) (kR2 raw.1.length)) := by
    have e : (ketsK sp).run ((raw, raw'), Y) =
        (placedK sp ((ketsRP sp).comp (rawAK sp)) posProgram twNoProgram).run ((raw, raw'), Y) ++
          (placedK sp ((brasRP sp).comp (rawBK sp)) posR4Program twNoProgram).run ((raw, raw'), Y) ++
          (placedK sp ((brasRP sp).comp (rawAK sp)) posR3Program twNoProgram).run ((raw, raw'), Y) ++
          (placedK sp ((ketsRP sp).comp (rawBK sp)) posR2Program twNoProgram).run ((raw, raw'), Y) := rfl
    rw [e, placedK_run sp raw raw' Y _ _ _ s1, placedK_run sp raw raw' Y _ _ _ s4,
      placedK_run sp raw raw' Y _ _ _ s2, placedK_run sp raw raw' Y _ _ _ s3]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
    · exact List.map_congr_left fun β _ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p _ => rfl
    · exact List.map_congr_left fun β hβ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p hp =>
        posR4Program_run _ p _ _ (hcov p (hsub p (mem hβ hp))) (hsub p (mem hβ hp))
    · exact List.map_congr_left fun β hβ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p hp =>
        posR3Program_run _ p _ _ (hcov p (mem hβ hp)) (mem hβ hp)
    · exact List.map_congr_left fun β _ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p _ =>
        posR2Program_run _ p _ _
  have hbras : (brasK sp).run ((raw, raw'), Y) =
      raw.2.2.map (placeBlock sp (fun _ => false) id) ++
        raw'.2.1.map (placeBlock sp (fun p => decide (kcls (Overlap.positions raw.2.2) Y p = 1))
          (kBraB (kcls (Overlap.positions raw.2.2) Y) raw.1.length)) ++
        raw.2.1.map (placeBlock sp (fun _ => false) (kBraA (kcls (Overlap.positions raw.2.2) Y) raw.1.length)) ++
        raw'.2.2.map (placeBlock sp (fun _ => false) (kR2 raw.1.length)) := by
    have e : (brasK sp).run ((raw, raw'), Y) =
        (placedK sp ((brasRP sp).comp (rawAK sp)) posProgram twNoProgram).run ((raw, raw'), Y) ++
          (placedK sp ((ketsRP sp).comp (rawBK sp)) posBraBP twWinProgram).run ((raw, raw'), Y) ++
          (placedK sp ((ketsRP sp).comp (rawAK sp)) posBraAP twNoProgram).run ((raw, raw'), Y) ++
          (placedK sp ((brasRP sp).comp (rawBK sp)) posR2Program twNoProgram).run ((raw, raw'), Y) := rfl
    rw [e, placedK_run sp raw raw' Y _ _ _ s2, placedK_run sp raw raw' Y _ _ _ s3,
      placedK_run sp raw raw' Y _ _ _ s1, placedK_run sp raw raw' Y _ _ _ s4]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
    · exact List.map_congr_left fun β _ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p _ => rfl
    · exact List.map_congr_left fun β _ => placeBlock_congr sp β (fun p => twWinProgram_run _ p _ _) fun p _ =>
        posBraBP_run _ p _ _ fun hc => hcov p hc
    · exact List.map_congr_left fun β _ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p _ =>
        posBraAP_run _ p _ _ fun hc => hcov p hc
    · exact List.map_congr_left fun β _ => placeBlock_congr sp β (fun p => twNoProgram_run _ p _ _) fun p _ =>
        posR2Program_run _ p _ _
  show ((wordK sp).run ((raw, raw'), Y), ((ketsK sp).run ((raw, raw'), Y), (brasK sp).run ((raw, raw'), Y))) = _
  rw [hword, hkets, hbras]
  rfl

end Run

end Place

end KernelLists

end SymPlGH.Evaluation.Odd.Record
