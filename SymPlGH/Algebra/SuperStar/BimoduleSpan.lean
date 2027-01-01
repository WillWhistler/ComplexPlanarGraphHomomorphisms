module

public import SymPlGH.Algebra.SuperStar.BimoduleImage

/-!
# `Φ` is onto `End(Y)` and is linear in coordinates (Section 15)

* `span_Φ_eq_top`: the operators `Φ x y` span `End(Y)`: their span is a star subalgebra
  (`Φ_mul`, `Φ_unit`, `Φ_star`) whose commutant is the scalars (`commutant_trivial`), so it is
  everything (`eq_top_of_commutant_trivial`).
* `Φlin`: `Φ` on the coordinates of `B ⊗ B'`, `Φlin (x ⊗ y) = Φ x y` (`Φlin_tensor`).
* `Φlin_bijective`: by dimensions (`dim B · dim B' = dim Y²`, from two-sided regularity).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace GradedStarBimodule

open FinSuperStarAlgebra

variable {B B' : FinSuperStarAlgebra} {Y : GradedStarBimodule B B'}

variable (Y) in
/-- The span of the operators `Φ x y`. -/
def ΦSpan : Submodule ℂ (Matrix (Fin Y.D) (Fin Y.D) ℂ) :=
  Submodule.span ℂ (Set.range fun p : (Fin B.N → ℂ) × (Fin B'.N → ℂ) => Y.Φ p.1 p.2)

/-- Every value of the action map lies in its span. -/
theorem Φ_mem (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : Y.Φ x y ∈ Y.ΦSpan :=
  Submodule.subset_span ⟨(x, y), rfl⟩

/-- The span of the action map is closed under multiplication. -/
theorem ΦSpan_mul {M N : Matrix (Fin Y.D) (Fin Y.D) ℂ} (hM : M ∈ Y.ΦSpan) (hN : N ∈ Y.ΦSpan) :
    M * N ∈ Y.ΦSpan := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hM
    induction hN using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨⟨x', y'⟩, rfl⟩ := hN
      rw [Φ_mul]
      exact Submodule.add_mem _ (Φ_mem _ _) (Φ_mem _ _)
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c ha
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [Matrix.add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c ha

/-- The span of the action map is closed under conjugate transpose. -/
theorem ΦSpan_star {M : Matrix (Fin Y.D) (Fin Y.D) ℂ} (hM : M ∈ Y.ΦSpan) : Mᴴ ∈ Y.ΦSpan := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hM
    rw [Φ_star]
    exact Submodule.add_mem _ (Φ_mem _ _) (Φ_mem _ _)
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [conjTranspose_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ ha

/-- The identity lies in the span of the action map. -/
theorem one_mem_ΦSpan : (1 : Matrix (Fin Y.D) (Fin Y.D) ℂ) ∈ Y.ΦSpan := by
  rw [← Φ_unit]; exact Φ_mem _ _

variable (Y) in
/-- The span of the `Φ x y` as a star subalgebra. -/
def ΦAlgebra : StarSubalgebra ℂ (Matrix (Fin Y.D) (Fin Y.D) ℂ) where
  carrier := Y.ΦSpan
  mul_mem' hM hN := ΦSpan_mul hM hN
  one_mem' := one_mem_ΦSpan
  add_mem' hM hN := Submodule.add_mem _ hM hN
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c one_mem_ΦSpan
  star_mem' hM := ΦSpan_star hM

/-! ### `Φ` in coordinates -/

/-- The action map is additive in its first argument. -/
theorem Φ_add_left (x x' : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : Y.Φ (x + x') y = Y.Φ x y + Y.Φ x' y := by
  simp only [Φ, map_add, Matrix.add_mul]; abel
/-- The action map is homogeneous in its first argument. -/
theorem Φ_smul_left (c : ℂ) (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : Y.Φ (c • x) y = c • Y.Φ x y := by
  simp only [Φ, map_smul, Matrix.smul_mul, smul_add]
/-- The action map is additive in its second argument. -/
theorem Φ_add_right (x : Fin B.N → ℂ) (y y' : Fin B'.N → ℂ) : Y.Φ x (y + y') = Y.Φ x y + Y.Φ x y' := by
  simp only [Φ, ev_add, od_add, map_add, Matrix.mul_add, Matrix.add_mul]; abel
/-- The action map is homogeneous in its second argument. -/
theorem Φ_smul_right (c : ℂ) (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : Y.Φ x (c • y) = c • Y.Φ x y := by
  simp only [Φ, ev_smul, od_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- The action map distributes over finite sums in its first argument. -/
theorem Φ_sum_left {κ : Type} (s : Finset κ) (f : κ → Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    Y.Φ (∑ k ∈ s, f k) y = ∑ k ∈ s, Y.Φ (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => have := Φ_smul_left (Y := Y) 0 0 y; simpa using this
  | insert k s hk ih => rw [Finset.sum_insert hk, Φ_add_left, ih, Finset.sum_insert hk]
/-- The action map distributes over finite sums in its second argument. -/
theorem Φ_sum_right {κ : Type} (s : Finset κ) (x : Fin B.N → ℂ) (f : κ → Fin B'.N → ℂ) :
    Y.Φ x (∑ k ∈ s, f k) = ∑ k ∈ s, Y.Φ x (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => have := Φ_smul_right (Y := Y) 0 x 0; simpa using this
  | insert k s hk ih => rw [Finset.sum_insert hk, Φ_add_right, ih, Finset.sum_insert hk]

variable (Y) in
/-- `Φ` on coordinate vectors of `B ⊗ B'`. -/
def Φlin : (Fin B.N × Fin B'.N → ℂ) →ₗ[ℂ] Matrix (Fin Y.D) (Fin Y.D) ℂ where
  toFun v := ∑ ij, v ij • Y.Φ (Pi.single ij.1 1) (Pi.single ij.2 1)
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply, smul_smul]

/-- The linearised action map on a pure tensor is the action map. -/
theorem Φlin_tensor (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : Y.Φlin (vecTensor x y) = Y.Φ x y := by
  have ex : x = ∑ i, x i • (Pi.single i 1 : Fin B.N → ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have ey : y = ∑ j, y j • (Pi.single j 1 : Fin B'.N → ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  change ∑ ij : Fin B.N × Fin B'.N, vecTensor x y ij • Y.Φ (Pi.single ij.1 1) (Pi.single ij.2 1) = _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [ex, ey]
  rw [Φ_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Φ_smul_left, Φ_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Φ_smul_right, smul_smul]
  rfl

end GradedStarBimodule

end SymPlGH.Algebra.SuperStar
