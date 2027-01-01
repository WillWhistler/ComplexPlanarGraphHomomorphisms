module

public import SymPlGH.Paper.Section15PiecesChartSummandRightForms
public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesChartDomain1572

/-!
# The two opened centre projections on a piece

The right centre insertion has the same Frobenius compatibility as the left.
Consequently both readers give self-adjoint projections and commute with the
opened action of the labels of the pairs of loops.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Comm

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρZ" => actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (centreRightLift M xfer roots conj keep positive d hpc) ρJ

/-- The projections of the right centre labels commute with the projections of the labels of the pairs. -/
theorem partC_centre_right_J_commute (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k)
    (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) :
    R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
      R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ y := by
  have e := actionThrough_one (K := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code) ρJ
  have h := partC_through_commute M xfer roots conj keep positive d hpc lxfer (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
    (centreRightMap M xfer roots conj keep positive d hpc) (centreRightLift M xfer roots conj keep positive d hpc)
    (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)) (centreRightLift_isLift M xfer roots conj keep positive d hpc)
    centreRightMap_mul centreRightMap_unit centreRightMap_frob
    1 1 ⟨1, one_ne_zero, by rw [one_smul]; exact F0Map_one _⟩ (isLiftOf_one_lift _)
    (by rw [Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul _) (by rw [Matrix.conjTranspose_one]) hJ Cs R x y
  rw [e] at h
  exact h

end Comm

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc
local notation "JW" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true
local notation "ρ" => pieceAction M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
local notation "ρ₁" => actionThrough (K := (ZW).code) (K' := (JW).code)
  (centreJLift M xfer roots conj keep positive d hpc) (ρ)
set_option quotPrecheck false in
local notation "ρ₂" => actionThrough (K := (ZW).code) (K' := (JW).code)
  (centreRightLift M xfer roots conj keep positive d hpc) (ρ)

/-- Self-adjointness of the opened left centre projection. -/
theorem chart_centre_first_herm (i : Cs.X centreSortJ) :
    (R.openedProj centreSortJ (ρ₁) i)ᴴ = R.openedProj centreSortJ (ρ₁) i := by
  have hZ : ((Fp).code centreSortJ).PlaceAction (ρ₁) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW))
      (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  exact R.openedProj_conjTranspose hZ i

/-- Self-adjointness of the opened right centre projection. -/
theorem chart_centre_second_herm (i : Cs.X centreSortJ) :
    (R.openedProj centreSortJ (ρ₂) i)ᴴ = R.openedProj centreSortJ (ρ₂) i := by
  have hZ : ((Fp).code centreSortJ).PlaceAction (ρ₂) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW))
      (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      (centreRightLift_isLift M xfer roots conj keep positive d hpc)
      centreRightMap_mul centreRightMap_unit centreRightMap_frob
  exact R.openedProj_conjTranspose hZ i

end SymPlGH.Paper.Section15Steps
