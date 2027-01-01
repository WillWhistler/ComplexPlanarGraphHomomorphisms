module

public import SymPlGH.Paper.Section15StepsCapsUncutLift
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Host

/-!
# Section 15.11, Lemma 15.52 ((10h)) at the passages of Lemma 15.39

* `Corner.bothSides_capsUncut`: **Lemma 15.52** for the passages `bothSidesFP` of Lemma 15.39 at a place.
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

namespace Corner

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
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.52 ((10h) The caps of a leg, uncut)** at the passages of Lemma 15.39: with the caps of the leg, uncut,
commuting with the passages of the fine classes of rows and of columns, (15.hostplaces) for both, and (L3) for the
lifts of the single wires. -/
theorem bothSides_capsUncut {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (hrows : CapsUncutRows M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T))
    (hcols : CapsUncutCols M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T))
    (hHR : HostPlacesRows M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T))
    (hHC : HostPlacesCols M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T))
    (hL3 : ∀ (b : Bool)
      (Pw : LiftedString (FP := fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T))
        [(b, false)]), rule_L3_string Pw (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T)) :
    capsUncut_statement (FP := fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T))
      (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
    obtain ⟨lnum, rnum, hsl, hsr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hsr] at hsl; exact Bool.noConfusion hsl
    refine ⟨N - 1, ?_⟩
    have h1 := lnum.isLt
    have h2 := rnum.isLt
    have : (lnum : ℕ) ≠ rnum := fun e => hne (Fin.ext e)
    omega
  exact capsUncut hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) hrows hcols
    hHR hHC hL3

end Corner

end SymPlGH.Paper.Section15Steps
