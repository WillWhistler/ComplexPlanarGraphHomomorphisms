module

public import SymPlGH.Core.SplitBlockKrausColumns

/-!
# A rank-one anchor in a split block algebra

If a nonzero rank-one projection belongs to a block algebra
with scalar multiplicity factors, its occupied block must have
multiplicity one.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {A : Type*} [DecidableEq A] (d m : A → ℕ)

/-- A single nonzero coefficient of the anchor selects a block
whose multiplicity is one. -/
theorem exists_multiplicity_one_of_rankOne_mem_split
    (eta : SplitBlockCarrier d m → ℂ) (live : eta ≠ 0)
    (B : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ)
    (anchor : Matrix.vecMulVec eta (star eta) =
      Matrix.blockDiagonal' (fun a => B a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ))) :
    ∃ a, m a = 1 := by
  obtain ⟨⟨a,i,u⟩,present⟩ : ∃ x, eta x ≠ 0 := by
    by_contra! allZero
    exact live (funext allZero)
  have diag (v : Fin (m a)) : eta ⟨a,i,v⟩ * star (eta ⟨a,i,v⟩) = B a i i := by
    have h := congrArg (fun M : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
      M ⟨a,i,v⟩ ⟨a,i,v⟩) anchor
    simpa only [Matrix.vecMulVec_apply,Pi.star_apply,Matrix.blockDiagonal'_apply_eq,
      Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one] using h
  have nonzero : B a i i ≠ 0 := (diag u) ▸ mul_ne_zero present (star_ne_zero.mpr present)
  have only (v : Fin (m a)) : v = u := by
    by_contra different
    have h := congrArg (fun M : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
      M ⟨a,i,v⟩ ⟨a,i,u⟩) anchor
    have vanishing : eta ⟨a,i,v⟩ * star (eta ⟨a,i,u⟩) = 0 := by
      simpa only [Matrix.vecMulVec_apply,Pi.star_apply,Matrix.blockDiagonal'_apply_eq,
        Matrix.kronecker_apply,Matrix.one_apply_ne different,mul_zero] using h
    have hz := (mul_eq_zero.mp vanishing).resolve_right (star_ne_zero.mpr present)
    exact nonzero ((diag v).symm.trans (by rw [hz,zero_mul]))
  exact ⟨a, (Fintype.card_fin (m a)).symm.trans (Fintype.card_eq_one_iff.mpr ⟨u,only⟩)⟩

end SymPlGH
