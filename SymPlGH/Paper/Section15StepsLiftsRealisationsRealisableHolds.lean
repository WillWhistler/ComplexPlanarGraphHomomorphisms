module

public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStatement
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations

/-!
# Section 15.11, Lemma 15.46 ((10b) Realisations): the realisations are realisable, proved

Every string of fine classes has a lift at the place (Lemma 15.43(iv): `lifts_exist_of_placeLift` with the
construction of the lift at the place, `placeLift_exists_shore`), so the realisability clause of Lemma 15.46 holds.

* `realisations_realisable_holds`: Lemma 15.46, the realisability clause, as printed.
* `Corner.bothSides_realisations_realisable`: the same at the passages `bothSidesFP` of Lemma 15.39.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts) (N : ℕ)
  {d : FineCodeData M.X S.charts.right S.charts.left} {pc : CodeFamily.Tup (shoreFamily M) (listR (N + 1)) → ℂ}

/-- **Lemma 15.46 ((10b) Realisations), the realisations are realisable**, proved. -/
theorem realisations_realisable_holds
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) (listR (N + 1)) (shoreFineWires M d) pc T) :
    realisations_realisable_statement M N FPc := by
  intro hl hr xfer roots conj keep positive hpc h39 hSH
  cases N with
  | zero =>
    obtain ⟨l, r, hlr, hrr, -⟩ := hpc
    have hl1 := l.isLt
    have hr1 := r.isLt
    obtain rfl : l = r := Fin.ext (by omega)
    exact absurd (hlr.symm.trans hrr) (by decide)
  | succ n =>
    exact realisations_realisable_of_lifts M (n + 1) FPc
      (lifts_exist_of_placeLift xfer conj keep h39 (placeLift_exists_shore hpc (strLiftLaws_of_isPlace hpc))).2
      xfer roots conj keep positive hpc h39 hSH

end General

section Concrete

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))
  {N : ℕ} {pc : (shoreFamily M).Tup (listR (N + 1)) → ℂ} (hpc : IsPlace M (listR (N + 1)) pc)

namespace Corner

include hR hC in
/-- **Lemma 15.46, the realisations are realisable**, at the passages `bothSidesFP` of Lemma 15.39: there are realisable
readouts of the strings, forming a family of readouts, whose realisations of the lifts of the strings and of the
objects of grade zero are realisable. -/
theorem bothSides_realisations_realisable :
    ∃ (J : Readout M d (listR (N + 1))) (ν : List FineLetter → ℝ),
      StringReadout (bothSidesFP M xfer roots conj keep positive d (listR (N + 1)) hpc) J ν ∧ ReadoutRealisable M N J ∧
      (∀ (L : List FineLetter) (Yw : LiftedString
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d (listR (N + 1)) hpc (padded T)) L),
        PassagesRealised Yw (wordLen L) (realOfString J Yw) (ν L)) ∧
      ∀ (X : GradeZeroRange M d (listR (N + 1)) pc
          (fun T => bothSidesFP M xfer roots conj keep positive d (listR (N + 1)) hpc (padded T))) (Y : Lifted X),
        PassagesRealised Y (wordLen X.word) (realOf J Y) (ν X.word) :=
  realisations_realisable_of_lifts M N (bothSidesFP M xfer roots conj keep positive d (listR (N + 1)) hpc)
    (bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc).2 xfer roots conj keep positive hpc
    (finePasses39_bothSides M xfer roots conj keep positive d hR hC (listR (N + 1)) hpc)
    (bothSidesFP_seedHost M xfer roots conj keep positive d (listR (N + 1)) hpc)

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
