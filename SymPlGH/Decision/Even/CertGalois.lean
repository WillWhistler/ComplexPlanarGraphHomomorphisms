module

public import Mathlib
public import SymPlGH.Decision.Arithmetic.CycField

/-!
# Embeddings twisting a primitive root of unity

The even sentence pins the entries of the Hadamard table only as powers of an unknown `z` with
`z ^ 2 ^ (t - 1) = -1`, so `z` is a primitive `2 ^ t`-th root of unity, a Galois conjugate of
`ζ_{2^t}`. The cyclic datum reads its entries through an embedding of its field into `ℂ`; this file
gives, for every primitive root `z`, an embedding of the field that sends each element read as `ζ ^ m`
to `z ^ m` (`exists_embedding_twist`): the embedding `ℚ(ζ) → ℂ` with `ζ ↦ z` extends to the
compositum of `ℚ(ζ)` and the image of the field, since `ℂ` is algebraically closed.
-/

@[expose] public section

namespace SymPlGH.Decision.Even.Cert

open Polynomial IntermediateField

export SymPlGH.Decision.Arithmetic (aeval_minpoly_zeta)

/-- An embedding of `ℚ(ζ)` sending `ζ` to `z`. -/
noncomputable def zetaEmb {n : ℕ} (hn : 0 < n) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ n) (hz : IsPrimitiveRoot z n) :
    ℚ⟮ζ⟯ →ₐ[ℚ] ℂ :=
  (adjoin.powerBasis (hζ.isIntegral hn).tower_top).lift z (by
    rw [adjoin.powerBasis_gen, minpoly_gen]
    exact aeval_minpoly_zeta hn hζ hz)

/-- The embedding `zetaEmb` sends the generator `ζ` to `z`. -/
theorem zetaEmb_gen {n : ℕ} (hn : 0 < n) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ n) (hz : IsPrimitiveRoot z n) :
    zetaEmb hn hζ hz (AdjoinSimple.gen ℚ ζ) = z := by
  unfold zetaEmb
  rw [← adjoin.powerBasis_gen (hζ.isIntegral hn).tower_top]
  exact PowerBasis.lift_gen _ _ _

set_option synthInstance.maxHeartbeats 60000 in
/-- **An embedding twisting a primitive root**: for a field algebraic over `ℚ` with an embedding `e₀` into
`ℂ` and a primitive `n`-th root `z`, some embedding sends every element mapped by `e₀` to `ζ^m` to `z^m`. -/
theorem exists_embedding_twist {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (e₀ : K →ₐ[ℚ] ℂ)
    {n : ℕ} (hn : 0 < n) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ n) (hz : IsPrimitiveRoot z n) :
    ∃ ι : K →+* ℂ, ∀ a (m : ℕ), e₀ a = ζ ^ m → ι a = z ^ m := by
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range e₀ ∪ {ζ})
  let F : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have hle : F ≤ E := IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  have hE : Algebra.IsAlgebraic ℚ E := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro x (⟨a, rfl⟩ | hx)
    · exact (Algebra.IsAlgebraic.isAlgebraic a).isIntegral.map e₀
    · rw [Set.mem_singleton_iff.1 hx]; exact (hζ.isIntegral hn).tower_top
  let φ := zetaEmb hn hζ hz
  let _ : Algebra F E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun r => rfl
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : Module.IsTorsionFree F E := inferInstance
  have : Module.IsTorsionFree F ℂ := inferInstance
  let ψ : E →ₐ[F] ℂ := IsAlgClosed.lift
  let κ : K →+* E := (e₀.codRestrict E.toSubalgebra fun a => IntermediateField.subset_adjoin _ _
    (Set.mem_union_left _ ⟨a, rfl⟩)).toRingHom
  refine ⟨ψ.toRingHom.comp κ, fun a m ha => ?_⟩
  have hκ : κ a = algebraMap F E (AdjoinSimple.gen ℚ ζ ^ m) := by
    apply Subtype.ext
    show e₀ a = _
    rw [ha]
    rfl
  simp only [RingHom.comp_apply, hκ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  show φ (AdjoinSimple.gen ℚ ζ ^ m) = z ^ m
  rw [map_pow, zetaEmb_gen]

end SymPlGH.Decision.Even.Cert
