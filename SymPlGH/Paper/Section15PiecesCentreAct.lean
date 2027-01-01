module

public import SymPlGH.Paper.Section15PiecesLabelsThrough
public import SymPlGH.Paper.Section15CentreInPairsLaws

/-!
# Lemma 15.17(a): the centre acts through its insertion into `J`

The centre acts on a wire through the action `ρ_J` of `J` read through the lift of its left insertion `f(z) ∝ z ⊗ u`
(CA5), a homomorphism of the products, units and Frobenius forms (`centreLeftMap`). With the numbering adjoined its
labels act by orthogonal projections that add up to `1` and commute with the two actions of `𝒩`
(`partC_centre_project`), and they commute with the projections of the labels of `J` and of the grades
(`partC_centre_commute`).

Paper: Lemma 15.17(a); Lemma 15.68; (CA3), (CA5).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open SymPlGH.Paper.Section15 (LabelProjections labelProjections_of)
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- **The lift of the left insertion of the centre into `J`.** -/
def centreJLift :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (centreWithProduct M xfer roots conj keep positive d hpc).code.H ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := (centreWithProduct M xfer roots conj keep positive d hpc).B)
    (B' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B)
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc))).choose

theorem centreJLift_isLift :
    IsLiftOf (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      (centreLeftMap M xfer roots conj keep positive d hpc) (centreJLift M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := (centreWithProduct M xfer roots conj keep positive d hpc).B)
    (B' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B)
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc))).choose_spec

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρZ" => actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (centreJLift M xfer roots conj keep positive d hpc) ρJ

/-- **Lemma 15.17(a) for the centre**: for a dagger action `ρ_J` of `J` on a carrier of the family, natural for the
passages of every code of the family, the centre acts through `ρ_J` read through the lift of its left insertion by a
dagger action, and with the numbering adjoined its labels act by orthogonal projections that add up to `1` and commute
with the two actions of `𝒩`. -/
theorem partC_centre_project (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    (V : (Fp).Carrier Y)
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (natJ : ∀ t, PassReaderNatural (V.pass t) ((Fp).T t (Sum.inr (Sum.inr (Sum.inr true)))) (placeSlice ρJ))
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) :
    (centreWithProduct M xfer roots conj keep positive d hpc).code.PlaceAction (ρZ) ∧
      LabelProjections R (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) V :=
  partC_through_project M xfer roots conj keep positive d hpc lxfer (Sum.inr (Sum.inl ()))
    (centreLeftMap M xfer roots conj keep positive d hpc) (centreJLift M xfer roots conj keep positive d hpc)
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)) (centreJLift_isLift M xfer roots conj keep positive d hpc)
    centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob V hJ natJ Cs R

/-- **The projections of the labels of the centre commute with those of the grades** (Lemma 15.17(a)). -/
theorem partC_centre_grade_commute (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) (b : Bool)
    (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X (Sum.inr (Sum.inl b))) :
    R.openedProj (Sum.inr (Sum.inl b)) (actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
        (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
        (gradeJLift M xfer roots conj keep positive d hpc b) ρJ) y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
      R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x *
        R.openedProj (Sum.inr (Sum.inl b)) (actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
          (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
          (gradeJLift M xfer roots conj keep positive d hpc b) ρJ) y := by
  obtain ⟨hm, hu, hfrob⟩ := neutralEval_laws (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).u
    (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true).leftUnit (fineZero d b)
  exact partC_through_commute M xfer roots conj keep positive d hpc lxfer (Sum.inr (Sum.inl ())) (Sum.inl b)
    (centreLeftMap M xfer roots conj keep positive d hpc) (centreJLift M xfer roots conj keep positive d hpc)
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)) (centreJLift_isLift M xfer roots conj keep positive d hpc)
    centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
    _ (gradeJLift M xfer roots conj keep positive d hpc b)
    (gradeMap_F0 M xfer roots conj keep positive d hpc b (pairLoopsWithProduct M xfer roots conj keep positive d hpc true))
    (gradeJLift_isLift M xfer roots conj keep positive d hpc b) hm hu hfrob hJ Cs R x y

/-- **The projections of the labels of the centre commute with those of `J`** (Lemma 15.17(a)). -/
theorem partC_centre_J_commute (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k)
    (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) :
    R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
      R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ y := by
  have e := actionThrough_one (K := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code) ρJ
  have h := partC_through_commute M xfer roots conj keep positive d hpc lxfer (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
    (centreLeftMap M xfer roots conj keep positive d hpc) (centreJLift M xfer roots conj keep positive d hpc)
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)) (centreJLift_isLift M xfer roots conj keep positive d hpc)
    centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
    1 1 ⟨1, one_ne_zero, by rw [one_smul]; exact F0Map_one _⟩ (isLiftOf_one_lift _)
    (by rw [Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul _) (by rw [Matrix.conjTranspose_one]) hJ Cs R x y
  rw [e] at h
  exact h

end SymPlGH.Paper.Section15Steps
