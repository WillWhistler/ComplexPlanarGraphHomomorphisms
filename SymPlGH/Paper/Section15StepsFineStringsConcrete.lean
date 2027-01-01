module

public import SymPlGH.Paper.Section15StepsFineStringsBetweenLegs
public import SymPlGH.Paper.Section15StepsFineStringsFusion
public import SymPlGH.Paper.Section15StepsFineStringsPlaces

/-!
# Section 15.11, Lemma 15.55 ((10k) Single wires and the lifts of grade zero), at the passages of Lemma 15.39

* `Corner.gradeZeroFine_places`: **Lemma 15.55**, (K1)–(K6), for an object of grade zero lifted at a place, the single
  wires lifted at any places and read through their realisations (Lemma 15.46).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Concrete

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

include lxfer in
/-- **Lemma 15.55 ((10k) Single wires and the lifts of grade zero)** at the passages of Lemma 15.39: for an object of
grade zero lifted at a place, (K1)–(K6) hold, the single wires being lifted at any places with their realisations of
Lemma 15.46. -/
theorem gradeZeroFine_places {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : gradeZeroFine_places_statement M xfer roots conj keep positive d hpc Y := by
  obtain ⟨k1, k2⟩ := fineStrings_rules M lxfer xfer roots conj keep positive d hpc Y
  obtain ⟨k3, k4⟩ := fineStrings_passed M lxfer xfer roots conj keep positive d hpc Y
  exact ⟨k1, k2, k3, k4, fun b Pw P2 U μl Pil hprod hμ hPil => lifted_fusion Pw P2 U μl Pil hpc hprod hμ hPil,
    fun F y hF hy v => fineString_betweenLegs M lxfer xfer roots conj keep positive d hpc Y F y hF hy v⟩

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
