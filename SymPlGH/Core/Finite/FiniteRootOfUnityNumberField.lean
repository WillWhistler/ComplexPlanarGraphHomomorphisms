module

public import Mathlib

/-!
# Finitely many root-of-unity values in a number field

The roots of unity in a fixed number field form a finite group. The
proof uses finiteness of algebraic integers with bounded conjugates.
-/

@[expose] public section

namespace SymPlGH
namespace UnitEquation

variable (K : Type*) [Field K] [NumberField K]

/-- The finite-order elements of a fixed number field form a finite set. -/
theorem finite_rootOfUnity_values :
    {x : K | IsOfFinOrder x}.Finite := by
  apply (NumberField.Embeddings.finite_of_norm_le K ℂ 1).subset
  intro x hx
  obtain ⟨n, hn, hpow⟩ := hx.exists_pow_eq_one
  constructor
  · apply IsIntegral.of_pow hn
    simpa [hpow] using (isIntegral_one : IsIntegral ℤ (1 : K))
  · intro φ
    exact le_of_eq ((φ.toMonoidHom.isOfFinOrder hx).norm_eq_one)

/-- One positive integer annihilates every root of unity in the fixed
number field. -/
theorem exists_uniform_rootOfUnity_exponent :
    ∃ N : ℕ, 0 < N ∧ ∀ x : K, IsOfFinOrder x → x ^ N = 1 := by
  classical
  let s : Finset K := (finite_rootOfUnity_values K).toFinset
  refine ⟨∏ x ∈ s, orderOf x, ?_, ?_⟩
  · apply Finset.prod_pos
    intro x hx
    exact ((finite_rootOfUnity_values K).mem_toFinset.mp hx).orderOf_pos
  · intro x hx
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Finset.dvd_prod_of_mem (fun y : K => orderOf y)
      ((finite_rootOfUnity_values K).mem_toFinset.mpr hx)

end UnitEquation
end SymPlGH
