module

public import SymPlGH.Algebra.SuperStar.BimoduleSpan

/-!
# `Φ` is unitary for the trace forms (Section 15)

* `gprod`: the graded product of `B` with the super-opposite of `B'` on coordinates,
  `Φlin (gprod x y x' y') = Φ x y · Φ x' y'` (`Φlin_gprod`).
* `Htr`: the product trace `τ ⊗ τ'`; it is a trace for `gprod` (`Htr_gprod_comm`).
* `Htr_eq`: since `Φlin` is an isomorphism onto `End(Y)`, `τ ⊗ τ'` is a multiple of `Tr ∘ Φlin`
  (`exists_trace_eq`); the multiple is one when `τ(1) τ'(1) = dim Y`.
* `gram_Φ`: `Tr((Φ x y)ᴴ Φ x' y') = ⟨x, x'⟩ ⟨y, y'⟩`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- The inner product is additive in its first argument. -/
theorem inner_add_left {n : Type} [Fintype n] (a b c : n → ℂ) :
    inner (a + b) c = inner a c + inner b c := by
  simp [inner, star_add, add_dotProduct]

end FinSuperStarAlgebra

namespace GradedStarBimodule

open FinSuperStarAlgebra

variable {B B' : FinSuperStarAlgebra} {Y : GradedStarBimodule B B'}

variable (B B') in
/-- The graded product of `B` with the super-opposite of `B'`, on coordinates. -/
def gprod (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) (x' : Fin B.N → ℂ) (y' : Fin B'.N → ℂ) :
    Fin B.N × Fin B'.N → ℂ :=
  vecTensor (B.mul x x') (B'.mul y' (B'.ev y)) +
    vecTensor (B.mul x (B.γ *ᵥ x')) (B'.mul (B'.γ *ᵥ y') (B'.od y))

variable (B B') in
/-- The product trace `τ ⊗ τ'`. -/
def Htr : (Fin B.N × Fin B'.N → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ ij, star (B.u ij.1) * star (B'.u ij.2) * v ij
  map_add' v w := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end GradedStarBimodule

end SymPlGH.Algebra.SuperStar
