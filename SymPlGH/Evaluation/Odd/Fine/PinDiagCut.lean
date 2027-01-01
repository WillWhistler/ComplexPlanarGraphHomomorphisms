module

public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices
public import SymPlGH.Evaluation.Odd.Opened.Cable
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# Readings of a cut by a closed arrow inside a word, block by block (Section 15)

Lemma 15.16 (the probes are cut by the position of their own code), Lemma 15.17
(the reading at the last pair of slots: left and right tensor rules).

* `leftUnitor_diag_rtensor`: the left action of a closed arrow reading as a diagonal `diag z ⊗ 1` reads as `diag z ⊗ 1`;
* `pointBlock_ltensorMat_diag`: through a magic passage `c` the left tensor rule of `diag z ⊗ 1` has the block
  `(Σ_A z_A u_(A x)) ⊗ 1` at `x`;
* `cablePass_two_block`: the blocks of the cable of two passages are the products of their blocks;
* `cablePass_two_term`: for a weight `z` supported on one point `a` of the first factor, the products
  `u_(A x)ᴴ u_(B y)` with `z_A z_B ≠ 0` vanish when `x` and `y` differ in the first factor;
* `pointBlock_conjMid_orth`: the blocks at `x` and `y` of `(1 ⊗ N) (rtensor (ltensor c (diag z ⊗ 1))) (1 ⊗ N')` are
  orthogonal when the weighted sums `Σ_A z_A u_(A x)` are, for `Nᴴ N = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The left action of a closed arrow reading as a diagonal reads as the diagonal.** -/
theorem leftUnitor_diag_rtensor (z : X → ℂ) :
    (((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat Y : Matrix Y (Unit × Y) ℂ))ᴴ)ᴴ *
        rtensorMat (Matrix.diagonal z ⊗ₖ (1 : Matrix Unit Unit ℂ)) Y *
      ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat Y : Matrix Y (Unit × Y) ℂ))ᴴ =
      Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [Matrix.conjTranspose_conjTranspose]
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply, rtensorMat,
    Fintype.univ_unit, Finset.sum_singleton]
  by_cases h1 : x = x' <;> by_cases h4 : y = y' <;> simp_all [Finset.sum_ite_eq, eq_comm]

/-- The block at a point of `diag z ⊗ 1` is `z_x • 1`. -/
theorem pointBlock_diag_kron (z : X → ℂ) (x : X) :
    pointBlock x (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ)) = z x • (1 : Matrix Y Y ℂ) := by
  ext a b
  simp [pointBlock, Matrix.kroneckerMap_apply, Matrix.smul_apply]

/-- **The left tensor rule of a diagonal through a magic passage, block by block.** -/
theorem pointBlock_ltensorMat_diag {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    (z : X → ℂ) (x : X) :
    pointBlock x (ltensorMat c (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (∑ A, z A • passageBlock c A x) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  have hg : ∀ (a a' : X) (u w : Y), a ≠ a' → (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ)) (a, u) (a', w) = 0 :=
    fun a a' u w h => by simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ h]
  rw [pointBlock_ltensorMat_of_magic hc hg]
  ext ⟨a, u⟩ ⟨b, w⟩
  simp only [pointBlock_diag_kron, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  ring

/-- **The blocks of the cable of two passages are the products of their blocks.** -/
theorem cablePass_two_block {C : Fin 2 → Type} (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (A x : ∀ i, C i) :
    passageBlock (Opened.cablePass P) A x = passageBlock (P 0) (A 0) (x 0) * passageBlock (P 1) (A 1) (x 1) := by
  rw [Opened.passageBlock_cablePass, Opened.cableBlocks_succ, Opened.cableBlocks_succ]
  simp [Opened.cableBlocks]

/-- **Products of blocks of a cable of two magic passages across different first points vanish** for weights
supported on one point of the first factor. -/
theorem cablePass_two_term {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (h0 : CheckerboardBlockProjections (P 0))
    (h1 : CheckerboardBlockProjections (P 1)) {A B x y : ∀ i, C i} (hAB : A 0 = B 0) (hxy : x 0 ≠ y 0) :
    (passageBlock (Opened.cablePass P) A x)ᴴ * passageBlock (Opened.cablePass P) B y = 0 := by
  rw [cablePass_two_block, cablePass_two_block, Matrix.conjTranspose_mul, (h0.hermitian (A 0) (x 0)).eq,
    (h1.hermitian (A 1) (x 1)).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock (P 0) (A 0) (x 0)), hAB,
    h0.rowProduct (B 0) (x 0) (y 0), ite_eq_right hxy]
  simp only [Matrix.zero_mul, Matrix.mul_zero]

/-- **Weighted sums of blocks of a cable of two magic passages are orthogonal across different first points**, for a
weight whose support has one first point. -/
theorem cablePass_two_weighted_orth {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (h0 : CheckerboardBlockProjections (P 0))
    (h1 : CheckerboardBlockProjections (P 1)) (z : (∀ i, C i) → ℂ)
    (hz : ∀ A B, z A ≠ 0 → z B ≠ 0 → A 0 = B 0) {x y : ∀ i, C i} (hxy : x 0 ≠ y 0) :
    (∑ A, z A • passageBlock (Opened.cablePass P) A x)ᴴ * (∑ B, z B • passageBlock (Opened.cablePass P) B y) = 0 := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  by_cases hA : z A = 0
  · simp [hA]
  by_cases hB : z B = 0
  · simp [hB]
  simp [cablePass_two_term P h0 h1 (hz A B hA hB) hxy]

end SymPlGH.Evaluation.Odd.Fine
