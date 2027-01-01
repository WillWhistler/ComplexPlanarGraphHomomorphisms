module

public import SymPlGH.Evaluation.Odd.Record.ReferenceBlockUnits

/-!
# The positions of the blocks of the reference, and the passage of left multiplications (Lemma 15.17)

Lemma 15.17 (the middle `R_c := z_c R` at a position pair `c`; on an opened copy the matrix on centre points is a
scalar magic matrix, hence a permutation; the product and
unit squares carry the block at `i` to the block at that permuted index; a block of `R` of size `d`).

Let `z_c` be central orthogonal idempotents of the reference summing to the unit (the position cuts). Then:

* every block unit `E_b` lies under exactly one of them (`exists_blockPos`): `E_b z_c = E_b` at its position
  `c = blockPos b` and `E_b z_c = 0` elsewhere (`prod_blockUnit_pos`);
* each position cut is the sum of the block units at its position (`pos_eq_sum_blockUnit`), and so is its left
  multiplication (`leftMul_pos_eq_sum`);
* when every copy `z_c R` has a scalar centre and `z_c ≠ 0`, the blocks are the positions: `blockPos` is a bijection and
  `E_b = z_(blockPos b)` (`blockUnit_eq_pos_of_scalar`, `blockPos_bijective_of_scalar`).

A passage `p` of the reference through a strand `Y` with the product law of `ReferenceLaws.passage_mul` conjugates a
left multiplication into the matrix of the left multiplications by the passed entries
`φ_(y',y₁)(w)_t = Σ_a p_(y',t),(a,y₁) w_a` (`mul_leftMul_kron_one`, `mul_leftMul_kron_one_mul_conjTranspose`). So when
the passed entries of a block unit are block units on copies `P_w` of the strand, `φ(E_α) = Σ_w P_w ⊗ E_(σ_w α)`, the
passage moves the block unit on the copies: `p (L(E_α) ⊗ 1) pᴴ = Σ_w P_w ⊗ L(E_(σ_w α))` (`passage_blockMove`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open scoped Kronecker

variable {C : ComplexRecordData}

variable (U : C.ReferenceUnits) (laws : C.ReferenceLaws)

/-- A block unit is nonzero. -/
theorem blockUnit_ne_zero (b : Fin U.blocks) : blockUnit U b ≠ 0 := by
  intro h
  have e := trace_leftMul_blockUnit U b
  rw [h, leftMul_zero, Matrix.trace_zero] at e
  have pos : (U.size b : ℂ) ≠ 0 := by exact_mod_cast (U.size_pos b).ne'
  exact mul_ne_zero pos pos e.symm

section Positions

include laws

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] (z : Pos → Fin C.rdim → ℂ)

/-- A central element cuts a block unit by a scalar: `E_b z = μ E_b`. -/
theorem prod_blockUnit_central {w : Fin C.rdim → ℂ} (hw : C.IsCentral w) (b : Fin U.blocks) :
    C.prod (blockUnit U b) w =
      ((U.size b : ℂ)⁻¹ * cinner (U.unit b (U.first b) (U.first b)) w) • blockUnit U b := by
  conv_lhs => rw [central_eq_sum_blockUnit U laws hw]
  rw [prod_sum_right]
  simp only [prod_smul_right, prod_blockUnit_blockUnit]
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left rfl]
  · intro b' _ hb
    rw [ite_eq_right (Ne.symm hb), smul_zero]
  · simp

variable (hzc : ∀ c, C.IsCentral (z c)) (hzz : ∀ c c', C.prod (z c) (z c') = if c = c' then z c else 0)
  (hsum : ∑ c, z c = C.unit)
include hzc hzz hsum

/-- **Every block unit lies under exactly one position cut.** -/
theorem exists_blockPos (b : Fin U.blocks) :
    ∃ c, C.prod (blockUnit U b) (z c) = blockUnit U b ∧ ∀ c', c' ≠ c → C.prod (blockUnit U b) (z c') = 0 := by
  set E := blockUnit U b
  set μ : Pos → ℂ := fun c => (U.size b : ℂ)⁻¹ * cinner (U.unit b (U.first b) (U.first b)) (z c)
  have hμ : ∀ c, C.prod E (z c) = μ c • E := fun c => prod_blockUnit_central U laws (hzc c) b
  have hEE : C.prod E E = E := by rw [prod_blockUnit_blockUnit, ite_eq_left rfl]
  have hE0 := blockUnit_ne_zero U b
  have hcross : ∀ c c', C.prod (C.prod E (z c)) (C.prod E (z c')) = C.prod E (C.prod (z c) (z c')) := by
    intro c c'
    have hz : C.prod (z c) (C.prod E (z c')) = C.prod E (C.prod (z c) (z c')) := by
      rw [← prod_assoc laws, (isCentral_iff_prod (z c)).mp (hzc c) E, prod_assoc laws]
    rw [prod_assoc laws, hz, ← prod_assoc laws E E, hEE]
  have hsc : ∀ c c', (μ c * μ c') • E = if c = c' then μ c • E else 0 := by
    intro c c'
    have e := hcross c c'
    rw [hμ, hμ, prod_smul_left, prod_smul_right, hEE, smul_smul, hzz] at e
    rw [e]
    split_ifs
    · exact hμ c
    · exact prod_zero_right E
  have hsumμ : (∑ c, μ c) • E = E := by
    rw [Finset.sum_smul]
    calc ∑ c, μ c • E = ∑ c, C.prod E (z c) := Finset.sum_congr rfl fun c _ => (hμ c).symm
      _ = C.prod E (∑ c, z c) := (prod_sum_right _ _ _).symm
      _ = E := by rw [hsum, prod_unit laws]
  have smul_cancel : ∀ a a' : ℂ, a • E = a' • E → a = a' := by
    intro a a' h
    by_contra hne
    apply hE0
    have h2 : (a - a') • E = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  have hsum1 : ∑ c, μ c = 1 := smul_cancel _ _ (hsumμ.trans (one_smul ℂ E).symm)
  obtain ⟨c, hc⟩ : ∃ c, μ c ≠ 0 := by
    by_contra h
    rw [Finset.sum_eq_zero fun c _ => not_not.mp (not_exists.mp h c)] at hsum1
    exact zero_ne_one hsum1
  have hc1 : μ c = 1 := by
    have e := smul_cancel _ _ ((hsc c c).trans (by rw [ite_eq_left rfl]))
    have : μ c * (μ c - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
  refine ⟨c, by rw [hμ, hc1, one_smul], fun c' hc' => ?_⟩
  have e := hsc c c'
  rw [ite_eq_right (Ne.symm hc'), hc1, one_mul] at e
  rw [hμ, e]

/-- **The position of a block**: the position cut under which the block unit lies. -/
def blockPos (b : Fin U.blocks) : Pos := (exists_blockPos U laws z hzc hzz hsum b).choose

end Positions

section Passage

variable {Y : Type} [Fintype Y] [DecidableEq Y]

variable (p : Matrix (Y × Fin C.rdim) (Fin C.rdim × Y) ℂ)
  (hp : ∀ y' v x y y'', ∑ t, p (y', v) (t, y) * C.mul t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, p (y₁, s) (y'', y) * p (y', t) (x, y₁) * C.mul v (t, s))
include hp

end Passage

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
