module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# Site matrices along ring maps

Lemma 15.24 (the realization over `L′` and its reading in `ℂ`).

The structure tensors of the sites have entries `0`, `1` and `±1`, so every ring map carries them to the same tensors
over the target, and it carries tensor products of site matrices to tensor products (`ringHom_sgn`,
`map_siteKron_ringHom`, `map_siteMul_ringHom`, `map_siteUnit_ringHom`, `map_siteSwap_ringHom`,
`map_parityOp_ringHom`, `map_siteTrace_ringHom`); a ring map carrying one conjugation to another carries adjoints
to adjoints (`map_siteAdj_ringHom`). The rational site matrices are fixed by every conjugation
(`siteAdj_map_algebraMap`), and their rational multiples are cast entrywise (`map_ratSmul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit siteTrace parityOp sgn)

variable {𝕜 𝕜' : Type} [Field 𝕜] [Field 𝕜'] {F : Type} [FunLike F 𝕜 𝕜'] [RingHomClass F 𝕜 𝕜'] (f : F)
  {S : Overlap.SiteAlphabet}

/-- Ring homomorphisms preserve signs. -/
theorem ringHom_sgn (e : ZMod 2) : f (sgn 𝕜 e) = sgn 𝕜' e := by
  unfold sgn
  split_ifs <;> simp

/-- Ring homomorphisms commute with site Kronecker products. -/
theorem map_siteKron_ringHom {X Y X' Y' : List (Fin S.types)} (A : SiteMatrix 𝕜 S X Y) (B : SiteMatrix 𝕜 S X' Y') :
    (siteKron A B).map f = siteKron (A.map f) (B.map f) := by
  ext y x
  simp [siteKron, Matrix.kroneckerMap_apply]

/-- Ring homomorphisms preserve the site product. -/
theorem map_siteMul_ringHom (t : Fin S.types) : (siteMul (𝕜 := 𝕜) (S := S) t).map f = siteMul t := by
  ext y x
  simp only [siteMul, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Ring homomorphisms preserve the site unit. -/
theorem map_siteUnit_ringHom (t : Fin S.types) : (siteUnit (𝕜 := 𝕜) (S := S) t).map f = siteUnit t := by
  ext y x
  simp only [siteUnit, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Ring homomorphisms preserve the site swap. -/
theorem map_siteSwap_ringHom (t t' : Fin S.types) : (siteSwap (𝕜 := 𝕜) (S := S) t t').map f = siteSwap t t' := by
  ext y x
  simp only [siteSwap, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [ringHom_sgn]

/-- Ring homomorphisms preserve the parity operator. -/
theorem map_parityOp_ringHom (X : List (Fin S.types)) : (parityOp (𝕜 := 𝕜) (S := S) X).map f = parityOp X := by
  ext y x
  simp only [parityOp, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [ringHom_sgn]

/-- Ring homomorphisms preserve the site trace. -/
theorem map_siteTrace_ringHom (t : Fin S.types) : (siteTrace (𝕜 := 𝕜) (S := S) t).map f = siteTrace t := by
  ext y x
  simp only [siteTrace, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [RingHomClass F 𝕜 𝕜'] in
/-- A ring map carrying one conjugation to another carries adjoints of site matrices to adjoints. -/
theorem map_siteAdj_ringHom (σ : 𝕜 →+* 𝕜) (σ' : 𝕜' →+* 𝕜') (hσ : ∀ z, f (σ z) = σ' (f z))
    {X Y : List (Fin S.types)} (M : SiteMatrix 𝕜 S X Y) : (siteAdj σ M).map f = siteAdj σ' (M.map f) := by
  ext y x
  simp [siteAdj, hσ]

/-- The rational site matrices are fixed by every conjugation: the adjoint of a cast is the cast of the transpose. -/
theorem siteAdj_map_algebraMap [Algebra ℚ 𝕜] (σ : 𝕜 →+* 𝕜) {X Y : List (Fin S.types)} (M : SiteMatrix ℚ S X Y) :
    siteAdj σ (M.map (algebraMap ℚ 𝕜)) = M.transpose.map (algebraMap ℚ 𝕜) := by
  ext y x
  simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply]
  rw [eq_ratCast (algebraMap ℚ 𝕜), map_ratCast]

/-- Mapping a rational multiple by the algebra map is the rational multiple of the image. -/
theorem map_ratSmul [Algebra ℚ 𝕜] {m n : Type} (q : ℚ) (M : Matrix m n ℚ) :
    (q • M).map (algebraMap ℚ 𝕜) = (q : 𝕜) • M.map (algebraMap ℚ 𝕜) := by
  ext y x
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul,
    eq_ratCast (algebraMap ℚ 𝕜) q]

end SymPlGH.Evaluation.Odd.Record
