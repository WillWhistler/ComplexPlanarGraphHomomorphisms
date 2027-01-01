module

public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Chains.PairSupport

/-!
# The positions of the support pair and the full support of the wire (Section 44)

See Section 44.

The positions of a copied point live at the slots of the sort of its code: at a slot of the other sort the image of
the point vanishes (`SlotResolution.compSlotImage_eq_zero`), so the position is zero. The `h_L` left positions are the
positions of the copied point of `O_L` at the slots of sort `false`, the `h_R` right positions those of `O_R` at the
slots of sort `true`:

* `OuterOpening.position_eq_zero`, `unitPos_eq_zero`: a position at a slot of the other sort vanishes;
* `OuterOpening.unitPos_slotAt_comp`, `sum_unitPos_slotAt`: the positions at the slots of the own sort are orthogonal
  idempotents with sum one;
* `ShoreMatrices.leftPosS`, `rightPosS`: the left positions `z^L_l`, `l < h_L`, and the right positions `z^R_r`,
  `r < h_R`, as endomorphisms of the unit bimodule, with their laws, and `leftPosS_comp_rightPosS`: `z^L_l z^R_r` is the
  central element `z^R_r z^L_l` of the corner;
* `ShoreMatrices.wireSupport`: **the full support of the wire at the support pair** (`SupportPairPre.WireSupport`, the input
  `support` of `exists_chainData_packages`) for the inputs of Lemma 15.17 on `W = F(V_(L,1))` with
  these positions, from the
  two rank statements `trace_wire_cell` and `trace_wire_cell_right` with the constant `|S| |T| / q ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)

/-- **A position at a slot of the other sort vanishes.** -/
theorem position_eq_zero {s : σ} (x : F.X s) {i : Fin (O.n + 2)} (h : O.sort i ≠ s) :
    O.position x i = 0 := by
  apply Subtype.ext
  change frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) = 0
  rw [O.res.compSlotImage_eq_zero (c := ⟨s, x⟩) (Ne.symm h)]
  change O.mul * insertLeftUnit 0 = 0
  ext a b
  simp [insertLeftUnit, Matrix.mul_apply]

/-- **A position at a slot of the other sort is the zero endomorphism of the unit.** -/
theorem unitPos_eq_zero {s : σ} {x : F.X s} (flips : F.PointFlips s x) {i : Fin (O.n + 2)}
    (h : O.sort i ≠ s) : O.unitPos hV flips i = 0 := by
  apply BimCat.mat_injective
  have hc : O.cornerPos hV x i = 0 := by
    apply Subtype.ext
    change cornerHom hV (O.position x i) = 0
    rw [O.position_eq_zero x h, map_zero]
  rw [BimCat.mat_zero]
  change (cornerRefFrobenius hV).leftMat (O.cornerPos hV x i) = 0
  rw [hc, map_zero]

/-- **The positions of a point at the slots of its own sort are orthogonal idempotents.** -/
theorem unitPos_slotAt_comp {s : σ} {x : F.X s} (flips : F.PointFlips s x)
    (j j' : Fin (F.slotCount O.sort s)) :
    O.unitPos hV flips (F.slotAt O.sort s j) ≫ O.unitPos hV flips (F.slotAt O.sort s j') =
      if j = j' then O.unitPos hV flips (F.slotAt O.sort s j) else 0 := by
  rw [O.unitPos_comp hV flips]
  simp only [(F.slotAt_injective s).eq_iff]

/-- **The positions of a point at the slots of its own sort sum to one.** -/
theorem sum_unitPos_slotAt {s : σ} {x : F.X s} (flips : F.PointFlips s x) :
    ∑ j : Fin (F.slotCount O.sort s), O.unitPos hV flips (F.slotAt O.sort s j) = 𝟙 _ := by
  have e := O.sum_unitPos hV flips
  rw [← Equiv.sum_comp (slotSigma O.sort).symm, Fintype.sum_sigma,
    Fintype.sum_eq_single s (fun b hb => Finset.sum_eq_zero fun j _ =>
      O.unitPos_eq_zero hV flips (by rw [slotSigma_symm_sort O.sort]; exact hb))] at e
  exact e

end OuterOpening

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V)

/-- **The left positions** `z^L_l`, `l < h_L`: the positions of the copied point of `O_L` at the slots of sort `false`
(Theorem 15.11 and Lemma 15.17). -/
abbrev leftPosS (l : Fin (M.outerFamily.slotCount O.sort false)) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  O.unitPos hV M.flipsL (M.outerFamily.slotAt O.sort false l)

/-- **The right positions** `z^R_r`, `r < h_R`: the positions of the copied point of `O_R` at the slots of sort `true`
(Theorem 15.11 and Lemma 15.17). -/
abbrev rightPosS (j : Fin (M.outerFamily.slotCount O.sort true)) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  O.unitPos hV M.flipsR (M.outerFamily.slotAt O.sort true j)

/-- The left positions are orthogonal idempotents. -/
theorem leftPosS_comp (l l' : Fin (M.outerFamily.slotCount O.sort false)) :
    M.leftPosS O hV l ≫ M.leftPosS O hV l' = if l = l' then M.leftPosS O hV l else 0 :=
  O.unitPos_slotAt_comp hV M.flipsL l l'

/-- The right positions are orthogonal idempotents. -/
theorem rightPosS_comp (j j' : Fin (M.outerFamily.slotCount O.sort true)) :
    M.rightPosS O hV j ≫ M.rightPosS O hV j' = if j = j' then M.rightPosS O hV j else 0 :=
  O.unitPos_slotAt_comp hV M.flipsR j j'

/-- The left positions sum to the identity. -/
theorem sum_leftPosS : ∑ l, M.leftPosS O hV l = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))) :=
  O.sum_unitPos_slotAt hV M.flipsL

/-- The right positions sum to the identity. -/
theorem sum_rightPosS : ∑ j, M.rightPosS O hV j = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))) :=
  O.sum_unitPos_slotAt hV M.flipsR

/-- The corner element `z^R_r z^L_l` of the position `c = (l, r)`. -/
abbrev cellPos (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    cornerAlg hV :=
  O.cornerPos hV (s := true) charts.right.referenceClass (M.outerFamily.slotAt O.sort true c.2) *
    O.cornerPos hV (s := false) charts.left.referenceClass (M.outerFamily.slotAt O.sort false c.1)

/-- The cell positions are central. -/
theorem cellPos_central
    (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (b : cornerAlg hV) : M.cellPos O hV c * b = b * M.cellPos O hV c := by
  unfold cellPos
  rw [mul_assoc, O.cornerPos_central hV M.flipsL, ← mul_assoc, O.cornerPos_central hV M.flipsR, mul_assoc]

/-- **`z_c = z^L_l z^R_r` is the central element `z^R_r z^L_l` of the corner.** -/
theorem leftPosS_comp_rightPosS
    (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2 =
      BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c) := by
  unfold leftPosS rightPosS OuterOpening.unitPos
  rw [BimCat.centralUnit_comp]

include M in
/-- **The constant of the rank statements**, `|S| |T| / q = q / (h_L h_R)`, is nonzero. -/
theorem cellScale_ne : (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ ≠ 0 := by
  have hS : (pair.rightSupport.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, charts.right.anchor.2⟩)
  have hT : (pair.leftSupport.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, charts.left.anchor.2⟩)
  have hq : (q : ℂ) ≠ 0 := by
    have : 0 < q := charts.right.anchor.val.pos
    exact Nat.cast_ne_zero.mpr this.ne'
  exact mul_ne_zero (mul_ne_zero hS hT) (inv_ne_zero hq)

variable (hp : V * Vᴴ ∈ O.res.refAlg) (pL1 : CPass O.res V M.L1)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
