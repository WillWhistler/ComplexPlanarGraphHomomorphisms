module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledEntryAt
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelKeys
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Evaluation.Summation.Labelling

/-!
# The comparison and the test of a step of the labelled prefix states

Lemmas 17.26 and 12.8 (including the cap rule).

* **A step of the cap rule with labelled templates** (`CapStepL`): the raw positions of its key, the template of the
  comparison, read at two tuples, and the template of the next norm.
* **The comparison of a step** (`stepSameL`): the two tuples agree at the raw positions, and the comparison template,
  summed over the exterior labels, is nonzero (`stepSameL_run`). **The test of a step** (`stepKeepL`): the template of
  the next norm, read at the tuple twice and summed over the exterior labels, is nonzero (`stepKeepL_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement LabelProp

namespace Strand

section Agree

variable {D : ℕ} [NeZero D]

/-- The test that two tuples agree at a raw position. -/
def agreeAtProgram : Program ((List (Fin D) × List (Fin D)) × ℕ) Bool
    (prodBitEncoding (tuplesBits D) natBitEncoding) boolBitEncoding := by
  let zs := projectFirst (tuplesBits D) natBitEncoding
  let p := projectSecond (tuplesBits D) natBitEncoding
  let a := (projectFirst (listBitEncoding (finBitEncoding D)) (listBitEncoding (finBitEncoding D))).comp zs
  let b := (projectSecond (listBitEncoding (finBitEncoding D)) (listBitEncoding (finBitEncoding D))).comp zs
  let atA := (selectFramedListGetD (finBitEncoding D) 0).comp (p.fanout a)
  let atB := (selectFramedListGetD (finBitEncoding D) 0).comp (p.fanout b)
  exact (ofFiniteDomain (prodBitEncoding (finBitEncoding D) (finBitEncoding D)) boolBitEncoding
    (fun q : Fin D × Fin D => decide (q.1 = q.2))).comp (atA.fanout atB)

/-- The agreement program decides whether two configurations agree at a position. -/
theorem agreeAtProgram_run (z : List (Fin D) × List (Fin D)) (p : ℕ) :
    agreeAtProgram.run (z, p) = decide (z.1.getD p 0 = z.2.getD p 0) := by
  simp [agreeAtProgram, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- **The test that two tuples agree at a list of raw positions.** -/
def agreeAllProgram : Program (List ℕ × (List (Fin D) × List (Fin D))) Bool
    (prodBitEncoding (listBitEncoding natBitEncoding) (tuplesBits D)) boolBitEncoding :=
  allBoolFramedListProgram.comp ((retainedWordRow (agreeAtProgram (D := D))).comp
    (swapProduct (listBitEncoding natBitEncoding) (tuplesBits D)))

/-- The agreement program decides whether two configurations agree at all listed positions. -/
theorem agreeAllProgram_run (ps : List ℕ) (z : List (Fin D) × List (Fin D)) :
    agreeAllProgram.run (ps, z) = true ↔ ∀ p ∈ ps, z.1.getD p 0 = z.2.getD p 0 := by
  rw [agreeAllProgram, Program.comp_run, Program.comp_run, allBoolFramedListProgram_eq_true_iff]
  simp [swapProduct_run, agreeAtProgram_run]

end Agree

section Steps

variable {m R D nA nC nJ : ℕ} [NeZero D]
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (T : Fin m → Matrix (Fin d) (Fin d) L.K)

/-- **A step of the cap rule with labelled templates**: the raw positions of its key, the template of the comparison,
read at two tuples, and the template of the next norm. -/
abbrev CapStepL (m R nA nC : ℕ) := List ℕ × List (RefEntryL m R nA nC) × List (RefEntryL m R nA nC)

/-- Bits of a step. -/
abbrev capStepLBits (m R nA nC : ℕ) : BitEncoding (CapStepL m R nA nC) :=
  prodBitEncoding (listBitEncoding natBitEncoding)
    (prodBitEncoding (listBitEncoding (refEntryLBits m R nA nC)) (listBitEncoding (refEntryLBits m R nA nC)))

open Classical in
/-- **The nonzero test of the strand value of a labelled template, summed over the exterior labels.** -/
def refSumNonzeroProgramL :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) Bool
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC))) boolBitEncoding :=
  lessThan.comp ((constant _ natBitEncoding 0).fanout
    (L.toValueCodecPresentation.fieldNonzeroFlagProgram.comp (refValueSumProgramL tabP L par T)))

set_option backward.isDefEq.respectTransparency false in
/-- The nonzero test program decides whether the reference sum is nonzero. -/
theorem refSumNonzeroProgramL_run (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    (refSumNonzeroProgramL tabP L par T).run (z, P) = true ↔
      ∑ j : Fin nJ, (strandValueProgram L par T).run (P.map (instantiateRefL (tabOfProgramAt tabP j) z)) ≠ 0 := by
  classical
  unfold refSumNonzeroProgramL
  simp only [Program.comp_run, Program.fanout_run, constant_run, lessThan_run, refValueSumProgramL_run,
    SymPlGH.Statement.Presentation.fieldNonzeroFlagProgram_run]
  split_ifs with h <;> simp [h]

/-- **The comparison of a step**: the two tuples agree at the raw positions of the key, and the comparison template,
summed over the exterior labels, is nonzero. -/
def stepSameL : Program (CapStepL m R nA nC × (List (Fin D) × List (Fin D))) Bool
    (prodBitEncoding (capStepLBits m R nA nC)
      (prodBitEncoding (SymPlGH.Evaluation.Summation.wordBits D) (SymPlGH.Evaluation.Summation.wordBits D)))
    boolBitEncoding := by
  let e := projectFirst (capStepLBits m R nA nC) (tuplesBits D)
  let z := projectSecond (capStepLBits m R nA nC) (tuplesBits D)
  let ps := (projectFirst (listBitEncoding natBitEncoding) _).comp e
  let cmp := (projectFirst (listBitEncoding (refEntryLBits m R nA nC)) _).comp
    ((projectSecond (listBitEncoding natBitEncoding) _).comp e)
  exact andBoolProgram.comp ((agreeAllProgram.comp (ps.fanout z)).fanout
    ((refSumNonzeroProgramL tabP L par T).comp (z.fanout cmp)))

/-- **The test of a step**: the template of the next norm, read at the tuple twice and summed over the exterior
labels, is nonzero. -/
def stepKeepL : Program (CapStepL m R nA nC × List (Fin D)) Bool
    (prodBitEncoding (capStepLBits m R nA nC) (SymPlGH.Evaluation.Summation.wordBits D)) boolBitEncoding := by
  let e := projectFirst (capStepLBits m R nA nC) (SymPlGH.Evaluation.Summation.wordBits D)
  let a := projectSecond (capStepLBits m R nA nC) (SymPlGH.Evaluation.Summation.wordBits D)
  let nrm := (projectSecond (listBitEncoding (refEntryLBits m R nA nC)) _).comp
    ((projectSecond (listBitEncoding natBitEncoding) _).comp e)
  exact (refSumNonzeroProgramL tabP L par T).comp ((a.fanout a).fanout nrm)

set_option backward.isDefEq.respectTransparency false in
/-- The same-step test returns `true` iff the configurations agree at the step positions and the
    labelled value sum of the step's program, instantiated at `(a, b)`, is nonzero. -/
theorem stepSameL_run (e : CapStepL m R nA nC) (a b : List (Fin D)) :
    (stepSameL tabP L par T).run (e, (a, b)) = true ↔
      (∀ p ∈ e.1, a.getD p 0 = b.getD p 0) ∧
        ∑ j : Fin nJ, (strandValueProgram L par T).run (e.2.1.map (instantiateRefL (tabOfProgramAt tabP j) (a, b))) ≠
          0 := by
  have h1 := agreeAllProgram_run e.1 (a, b)
  have h2 := refSumNonzeroProgramL_run tabP L par T (a, b) e.2.1
  simp only [stepSameL, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andBoolProgram_run, Bool.and_eq_true]
  rw [h1, h2]

set_option backward.isDefEq.respectTransparency false in
/-- The keep-step test holds iff the labelled value sum is nonzero. -/
theorem stepKeepL_run (e : CapStepL m R nA nC) (a : List (Fin D)) :
    (stepKeepL tabP L par T).run (e, a) = true ↔
      ∑ j : Fin nJ, (strandValueProgram L par T).run (e.2.2.map (instantiateRefL (tabOfProgramAt tabP j) (a, a))) ≠
        0 := by
  rw [← refSumNonzeroProgramL_run]
  simp [stepKeepL]

end Steps

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
