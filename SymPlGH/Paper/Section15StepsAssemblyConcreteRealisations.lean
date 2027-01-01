module

public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15StepsLiftsStringRealisationsAtPlaces

/-!
# Section 15.11: the lifts and their realisations at the passages of Lemma 15.39

At a place `p_c`, for the passages `bothSidesFP` of the fine classes of both sides through the strings returning to
the place (Lemma 15.39):

* `bothSides_lifts_exist`: every object of grade zero and every string of fine classes has a lift at the place
  (Lemma 15.43(iv));
* `bothSides_realisation_string`: the lifts of the strings have realisations read out of the strings, multiplicative
  under juxtaposition, carrying the lifted unit to a positive multiple of the realised units (Lemma 15.46).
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
  (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

namespace Corner

include hR hC in
/-- **Lemma 15.43(iv), the lifts exist**, at the passages of Lemma 15.39: every object of grade zero and every string
of fine classes has a lift at the place with its passages through every string of legs. -/
theorem bothSides_lifts_exist :
    (∀ X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)),
      Nonempty (Lifted X)) ∧
    ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L) := by
  rcases N with _ | n
  · obtain ⟨l, r, hl, hr, -⟩ := hpc
    have hl1 := l.isLt
    have hr1 := r.isLt
    obtain rfl : l = r := Fin.ext (by omega)
    exact absurd (hl.symm.trans hr) (by decide)
  · exact lifts_exist_of_placeLift xfer conj keep
      (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
      (placeLift_exists_shore hpc (strLiftLaws_of_isPlace hpc))

include hR hC in
/-- **Lemma 15.46 ((10b) Realisations), for strings**, at the passages of Lemma 15.39: the lifts of the strings of
fine classes have realisations read out of the strings, multiplicative under juxtaposition, which carry the lift of
the vector `𝟙` on every letter to a positive multiple of the product of the realised units. -/
theorem bothSides_realisation_string :
    ∃ (J : Readout M d sort) (ν : List FineLetter → ℝ),
      StringReadout (bothSidesFP M xfer roots conj keep positive d sort hpc) J ν :=
  realisation_string_holds M xfer roots conj keep d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)
    hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
    (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc)

end Corner

end SymPlGH.Paper.Section15Steps
