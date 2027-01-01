module

public import SymPlGH.Paper.Section15PiecesFurtherCut
public import SymPlGH.Paper.Section15BundlesLabelsActPlace
public import SymPlGH.Paper.Section15Pieces

/-!
# Lemma 15.17 at the seven-wire family of Lemma 15.67

The family of the coarse label wires and the bundles of the label wires of the grades of the two sides, of the centre,
of `J` and of `J′` (`jointFamily lxfer (partCFamily …)`), with one numbering of the whole family adjoined. A piece is the
range of the projection `Θ_j` of a numbered label of `J` ("their ranges are the pieces", Lemma 15.68), with its two
end projections in `𝒩`.

* `lemma_15_17_commute_cut`: at every numbering, for the action `υ_J` of `J` on the doubled wire, the projections of the
  numbered labels of the grades of the two sides, of the centre and of `J` commute pairwise (clause (a)), and a further
  cut of a piece by a label of the centre agrees with the piece on every simple summand of `𝒩` that it meets
  (clause (b)); and in signed coordinates the algebra of a piece is the graded matrix algebra (clause (c)).

Paper: Lemma 15.17.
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
local notation "υJ" => bundlePairAct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρG" b:max => actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (gradeJLift M xfer roots conj keep positive d hpc b) υJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρZ" => actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (centreJLift M xfer roots conj keep positive d hpc) υJ

/-- **Lemma 15.17, the commutation of the numbered labels, the further cut and the signed coordinates**, at the
seven-wire family: at every numbering (coordinates `Cs` and a resolution `R` of the regular frame of the family), for
the action `υ_J` of `J` on the doubled wire, the grades of each side acting through the lift of evaluation at the
neutral label and the centre through the lift of its insertion:
(a) the projections of the numbered labels of the grades of the two sides commute with each other and with those of
`J`, and those of the centre commute with those of the grades and of `J`;
(b) for a piece `Θ_j` (the range of the projection of the numbered label `j` of `J`), a numbered label `x` of the centre
and a minimal central projection `k` of `𝒩`, the further cut `P_x Θ_j`, where it meets `k`, agrees there with the
piece;
(c) in signed coordinates the algebra of a piece is `End(ℂ^(p|q))`, passages are read as the super flip and the trace
of a projection is its rank (`pieces_c`). -/
theorem lemma_15_17_commute_cut (lxfer : LocalToFine D period M.X hl hr) (Cs : (Fp).Coords) {n : ℕ}
    (R : Cs.FrameResolution n) :
    -- (a) the numbered projections commute
    ((∀ (x : Cs.X (Sum.inr (Sum.inl true))) (y : Cs.X (Sum.inr (Sum.inl false))),
      R.openedProj (Sum.inr (Sum.inl false)) (ρG false) y * R.openedProj (Sum.inr (Sum.inl true)) (ρG true) x =
        R.openedProj (Sum.inr (Sum.inl true)) (ρG true) x * R.openedProj (Sum.inr (Sum.inl false)) (ρG false) y) ∧
    (∀ (b : Bool) (x : Cs.X (Sum.inr (Sum.inl b))) (y : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))),
      R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ y * R.openedProj (Sum.inr (Sum.inl b)) (ρG b) x =
        R.openedProj (Sum.inr (Sum.inl b)) (ρG b) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ y) ∧
    (∀ (b : Bool) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X (Sum.inr (Sum.inl b))),
      R.openedProj (Sum.inr (Sum.inl b)) (ρG b) y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
        R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inl b)) (ρG b) y) ∧
    (∀ (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))),
      R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
        R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ y)) ∧
    -- (b) the further cut
    (∀ (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) (k : Fin n → ℂ),
      (frobNumberingAlgebra R).IsCentralProj k →
      (∀ k', (frobNumberingAlgebra R).IsCentralProj k' → (frobNumberingAlgebra R).Le k' k → k' = 0 ∨ k' = k) →
      ((frobNumberingAlgebra R).nlmul k ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          (R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ j) ≠ 0 →
      ((frobNumberingAlgebra R).nlmul k ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          (R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ j) =
        ((frobNumberingAlgebra R).nlmul k ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) υJ j) ∧
    -- (c) signed coordinates
    type_of% @SymPlGH.Paper.Section15.pieces_c := by
  have hJ := bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true
  obtain ⟨c1, c2⟩ := partC_labels_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R
  exact ⟨⟨c1, c2, fun b x y => partC_centre_grade_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R b x y,
    fun x y => partC_centre_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R x y⟩,
    fun x j k hk hmin hne => partC_furtherCut M xfer roots conj keep positive d hpc lxfer hJ Cs R x j hk hmin hne,
    @SymPlGH.Paper.Section15.pieces_c⟩

end SymPlGH.Paper.Section15Steps
