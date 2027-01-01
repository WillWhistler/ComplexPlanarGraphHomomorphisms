module

public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsHolds
public import SymPlGH.Paper.Section15StepsLiftsLiftedVectorExists

/-!
# Section 15.11: Lemma 15.46 for ranges and the lifted units at the passages of Lemma 15.39

At a place `p_c`, for the passages `bothSidesFP` of the fine classes of both sides through the strings returning to
the place (Lemma 15.39):

* `bothSides_realisation_range`: Lemma 15.46 for the range of a projection on a string, at the readouts of the place;
* `bothSides_liftedString_unit`, `bothSides_liftedObject_unit`: the lifts of `𝟙` on a string and of `ι^* 𝟙` on an
  object of grade zero (Lemma 15.43, (L2)).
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
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.46 for the range of a projection on a string**, at the passages of Lemma 15.39 and the readouts of the
place. -/
theorem bothSides_realisation_range
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) X.word)
    (il : Matrix Yw.Λ.L Y.Λ.L ℂ) :
    realisation_range_statement (bothSidesFP M xfer roots conj keep positive d sort hpc) Y Yw il
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) :=
  realisation_range_holds M xfer roots conj keep d sort
    (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Y Yw il

include hR hC in
/-- **The lift of `𝟙` on a string** (Lemma 15.43, (L2)), at the passages of Lemma 15.39. -/
theorem bothSides_liftedString_unit {L : List FineLetter}
    (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L) :
    ∃ u, IsLiftedVector Yw (fun _ => 1) u :=
  liftedString_unit_exists hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Yw

include hR hC in
/-- **The lift of `ι^* 𝟙` on an object of grade zero** (Lemma 15.43, (L2)), at the passages of Lemma 15.39. -/
theorem bothSides_liftedObject_unit
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : ∃ u, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u :=
  liftedObject_unit_exists xfer conj keep hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Y

end Corner

end SymPlGH.Paper.Section15Steps
