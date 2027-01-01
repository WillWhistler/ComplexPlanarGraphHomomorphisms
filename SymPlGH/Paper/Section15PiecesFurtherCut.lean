module

public import SymPlGH.Paper.Section15PiecesCentreSelector
public import SymPlGH.Paper.Section15NumberingCentralScalar
public import SymPlGH.Paper.Section15Lemma1570Printed

/-!
# Lemma 15.17(b): a further cut by a summand agrees with the piece on every simple summand of `𝒩` that it meets

At the seven-wire family with one numbering adjoined, a piece is the range of the projection `Θ_j` of a numbered label
of `J` ("their ranges are the pieces", Lemma 15.68); the further cut of the piece by the label `x` of the centre is
`P_x Θ_j`, `P_x` the projection of the centre acting through `ρ_J` read through the lift of its insertion. On the
range of `Θ_j` the projection `P_x` acts as the multiplication by the central one-leg selector
(`centreLabel_selector_eq`, `centreJointSelector_central`), and a central element is a scalar on every simple summand
(`NumberingAlgebra.furtherCut_minimal`): for every minimal central projection `k` of `𝒩` either `(k ⊗ 1) P_x Θ_j = 0`
or `(k ⊗ 1) P_x Θ_j = (k ⊗ 1) Θ_j` (`partC_furtherCut`).

Paper: Lemma 15.17(b) ("a further cut by a summand agrees with the piece on every simple summand of `𝒩` that it
meets").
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
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- A vector whose left and right multiplications of `𝒩` agree, in the coordinates of the slot frame, is central. -/
theorem frobNumbering_central_of {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {Cs : F.Coords} {k : ℕ} (R : Cs.FrameResolution k) {g : Fin k → ℂ}
    (h : leftMulM R.toSlotFrame.mul g = rightMulM R.toSlotFrame.mul g) :
    (frobNumberingAlgebra R).IsCentralElem g := fun a => by
  have e : (frobNumberingAlgebra R).nlmul g = (frobNumberingAlgebra R).nrmul g := h
  rw [← NumberingAlgebra.nlmul_mulVec, e, NumberingAlgebra.nrmul_mulVec]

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
  (centreJLift M xfer roots conj keep positive d hpc) ρJ

/-- **Lemma 15.17(b), the further cut**: at every numbering of the seven-wire family, for a dagger action `ρ_J` of `J`,
a numbered label `j` of `J` (the piece `Θ_j`), a numbered label `x` of the centre and a minimal central projection `k`
of `𝒩`: if the further cut `P_x Θ_j` meets the simple summand `k`, it agrees there with the piece. -/
theorem partC_furtherCut (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {n : ℕ} (R : Cs.FrameResolution n) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ()))))
    (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) {k : Fin n → ℂ} (hk : (frobNumberingAlgebra R).IsCentralProj k)
    (hmin : ∀ k', (frobNumberingAlgebra R).IsCentralProj k' → (frobNumberingAlgebra R).Le k' k → k' = 0 ∨ k' = k)
    (hne : ((frobNumberingAlgebra R).nlmul k ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ j) ≠ 0) :
    ((frobNumberingAlgebra R).nlmul k ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ j) =
      ((frobNumberingAlgebra R).nlmul k ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ j := by
  have hc := centreJointSelector_central M xfer roots conj keep positive d hpc lxfer Cs R x j
  have hsel := centreLabel_selector_eq M xfer roots conj keep positive d hpc lxfer hJ Cs R x j
  rw [← hc] at hsel
  have hcomm := partC_centre_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R x j
  have hZ : ((Fp).code (Sum.inr (Sum.inr (Sum.inl ())))).PlaceAction (ρZ) :=
    bundleCode_placeAction_through hJ (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  have hPZ : R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x *
      R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x = R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x := by
    rw [R.openedProj_mul hZ, if_pos rfl]
  exact NumberingAlgebra.furtherCut_minimal (frobNumberingAlgebra_laws R) (frobNumbering_central_of R hc) hk hmin
    hsel hcomm.symm hPZ hne

end SymPlGH.Paper.Section15Steps
