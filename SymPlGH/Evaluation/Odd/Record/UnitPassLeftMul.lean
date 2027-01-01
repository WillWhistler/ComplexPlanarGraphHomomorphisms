module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
/-!
# An element passing a passage as a unit passes it by left multiplication (Lemma 13.19)

Lemma 13.19 (the passages of the regular frame are natural for its product).

For a passage `p` of an algebra with product `m` through a carrier, natural for the product (the product law
`p (m ⊗ 1) = (1 ⊗ m)(p ⊗ 1)(1 ⊗ p)`), an element `g` that `p` passes as a unit, `p (g ⊗ 1) = 1 ⊗ g`, passes `p` by its
left multiplication: `p (L_g ⊗ 1) = (1 ⊗ L_g) p` (`leftMulM_passNatural_of_unit`). With
`carrierPass_positionSum`, the sums of the images of the points at their positions pass the carriers by left
multiplication (`FrameResolution.carrierPass_leftMulM_positionSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open scoped Kronecker Matrix

section Generic

variable {K Y : Type} [Fintype K] [Fintype Y] [DecidableEq Y]

/-- **An element passing a passage as a unit passes it by left multiplication, in entries**:
`∑_t p(y', v; t, y) L_g(t, u) = ∑_t L_g(v, t) p(y', t; u, y)`. -/
theorem leftMulM_pass_of_unit_apply {p : Matrix (Y × K) (K × Y) ℂ} {m : Matrix K (K × K) ℂ}
    (hmul : MatrixPassNatural (successiveCablePassage p p) p m) {g : K → ℂ}
    (hg : MatrixPassNatural (unitCarrierPassage (H := Y)) p (vecCol g)) (y' : Y) (v u : K) (y : Y) :
    ∑ t, p (y', v) (t, y) * leftMulM m g t u = ∑ t, leftMulM m g v t * p (y', t) (u, y) := by
  have hu' : ∀ (y₁ : Y) (t : K), ∑ a, g a * p (y', t) (a, y₁) = if y' = y₁ then g t else 0 := fun y₁ t =>
    passNatural_unit_apply hg y' t y₁
  calc ∑ t, p (y', v) (t, y) * leftMulM m g t u
      = ∑ a, g a * ∑ t, p (y', v) (t, y) * m t (a, u) := by
        simp only [leftMulM, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, g a * ∑ y₁, ∑ s, ∑ t, p (y₁, s) (u, y) * p (y', t) (a, y₁) * m v (t, s) := by
        simp only [passNatural_successive_apply hmul y' v _ y u]
    _ = ∑ y₁, ∑ s, ∑ t, p (y₁, s) (u, y) * m v (t, s) * ∑ a, g a * p (y', t) (a, y₁) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, ∑ t, p (y', s) (u, y) * m v (t, s) * g t := by
        rw [Finset.sum_eq_single y']
        · simp only [hu', ite_true]
        · intro b _ hb
          simp only [hu', Ne.symm hb, ite_false, mul_zero, Finset.sum_const_zero]
        · intro h
          exact absurd (Finset.mem_univ y') h
    _ = ∑ t, leftMulM m g v t * p (y', t) (u, y) := by
        simp only [leftMulM, Matrix.of_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- **An element passing a passage as a unit passes it by left multiplication**: `p (L_g ⊗ 1) = (1 ⊗ L_g) p`. -/
theorem leftMulM_passNatural_of_unit {p : Matrix (Y × K) (K × Y) ℂ} {m : Matrix K (K × K) ℂ}
    (hmul : MatrixPassNatural (successiveCablePassage p p) p m) {g : K → ℂ}
    (hg : MatrixPassNatural (unitCarrierPassage (H := Y)) p (vecCol g)) :
    MatrixPassNatural p p (leftMulM m g) := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨u, y⟩
  have hl : (p * (leftMulM m g ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (u, y) =
      ∑ t, p (y', v) (t, y) * leftMulM m g t u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hr : (((1 : Matrix Y Y ℂ) ⊗ₖ leftMulM m g) * p) (y', v) (u, y) =
      ∑ t, leftMulM m g v t * p (y', t) (u, y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hl, hr]
  exact leftMulM_pass_of_unit_apply hmul hg y' v u y

end Generic

section FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

end FrameResolution

end SymPlGH.Evaluation.Odd.Record
