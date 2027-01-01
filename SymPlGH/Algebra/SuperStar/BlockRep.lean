module

public import SymPlGH.Algebra.SuperStar.CentreColumn
public import SymPlGH.Algebra.SuperStar.StarCorner

/-!
# A block of a special finite `*`-superalgebra with a given column, acting through a representation (Lemma 15.17)

See Lemma 15.17.

Let `A` be a finite `*`-superalgebra with special product (`m mᴴ = 1`) whose column `m (1 ⊗ sep) mᴴ` is `d⁻¹ · 1`
(Lemma 15.17).

* `EvenBlocks.k_eq_of_column`: **every block of `A` has dimension `d`** (the column is the right multiplication by
  `∑_l k_l⁻¹ z_l`);
* `EvenBlocks.exists_eq_z`: a minimal nonzero even central projection is one of the blocks `z_l`;
* `exists_blockRep`: for a minimal nonzero even central self-adjoint projection `z` of `A` and a multiplicative
  `*`-representation `ρ` of `A`, the corner `z A` is a graded-simple finite `*`-superalgebra of dimension `d` with the
  multiplicative `*`-representation `x ↦ ρ(V x)` (`V` an isometry onto `z A`) of unit `ρ(z)`, even for every operator
  `Γ` for which `ρ` is even.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped Kronecker

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- The product of two even central idempotents is idempotent. -/
theorem mul_idem_of_evenCentral {s t : Fin A.N → ℂ} (hs : A.EvenCentral s) (hss : A.mul s s = s)
    (htt : A.mul t t = t) : A.mul (A.mul s t) (A.mul s t) = A.mul s t := by
  have e1 : A.mul t (A.mul s t) = A.mul s t := by
    rw [← mul_assoc', hs.2 t, mul_assoc', htt]
  rw [mul_assoc' s t, e1, ← mul_assoc', hss]

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- The products of a block with the blocks. -/
theorem sum_k_mul_z (l : Fin Z.r) :
    ∑ j, ((Z.k j : ℂ))⁻¹ • A.mul (A.mul (Z.z l) (Z.z j)) (Z.z j) = ((Z.k l : ℂ))⁻¹ • Z.z l := by
  rw [Finset.sum_eq_single l]
  · rw [Z.idem, Z.idem]
  · intro j _ hj
    rw [Z.orth]
    simp only [Ne.symm hj, ite_false, zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- **A column `d⁻¹ · 1` makes every block of dimension `d`** (Lemma 15.17). -/
theorem k_eq_of_column (hsp : A.m * A.mᴴ = 1) {d : ℕ}
    (hcol : A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((d : ℂ))⁻¹ • 1) (l : Fin Z.r) :
    Z.k l = d := by
  have h := congrArg (· *ᵥ Z.z l) hcol
  rw [← mulVec_mulVec, ← mulVec_mulVec, Z.one_sep_mH hsp, mulVec_sum, smul_mulVec, one_mulVec] at h
  simp only [mulVec_smul] at h
  have h' : ((Z.k l : ℂ))⁻¹ • Z.z l = ((d : ℂ))⁻¹ • Z.z l := by
    rw [← Z.sum_k_mul_z l]
    exact h
  have e : (((Z.k l : ℂ))⁻¹ - ((d : ℂ))⁻¹) • Z.z l = 0 := by rw [sub_smul, h', sub_self]
  have hk := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (Z.ne l))
  exact_mod_cast inv_inj.mp hk

/-- **A minimal nonzero even central projection is a block.** -/
theorem exists_eq_z {z : Fin A.N → ℂ} (hz : A.EvenCentral z) (hzz : A.mul z z = z) (hz0 : z ≠ 0)
    (hmin : ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e z = e → e = 0 ∨ e = z) :
    ∃ l, z = Z.z l := by
  by_contra hno'
  have hno : ∀ l, z ≠ Z.z l := fun l h => hno' ⟨l, h⟩
  have hzero : ∀ l, A.mul (Z.z l) z = 0 := fun l => by
    rcases hmin (A.mul (Z.z l) z) (evenCentral_mul (Z.central l) hz)
      (mul_idem_of_evenCentral (Z.central l) (Z.idem l) hzz)
      (by rw [mul_assoc', hzz]) with h | h
    · exact h
    · exfalso
      -- z z_l = z, so z = z_l z_l-part: z is below z_l, and z_l is minimal among the blocks
      obtain ⟨c, hc⟩ := Z.span z hz
      have hzl : A.mul (Z.z l) z = c l • Z.z l := by
        rw [hc, mul_sum]
        rw [Finset.sum_eq_single l]
        · rw [mul_smul, Z.idem]
        · intro j _ hj
          rw [mul_smul, Z.orth]
          simp only [Ne.symm hj, ite_false, smul_zero]
        · intro hl
          exact absurd (Finset.mem_univ l) hl
      have hcl : c l * c l = c l := by
        have e1 : A.mul (A.mul (Z.z l) z) (A.mul (Z.z l) z) = A.mul (Z.z l) z := by
          rw [h, hzz]
        rw [hzl, smul_mul, mul_smul, Z.idem, smul_smul] at e1
        have e2 : (c l * c l - c l) • Z.z l = 0 := by rw [sub_smul, e1, sub_self]
        rcases smul_eq_zero.mp e2 with e3 | e3
        · exact sub_eq_zero.mp e3
        · exact absurd e3 (Z.ne l)
      have hcl1 : c l = 1 := by
        rcases mul_eq_zero.mp (show c l * (c l - 1) = 0 by linear_combination hcl) with e | e
        · exfalso
          rw [h, e, zero_smul] at hzl
          exact hz0 hzl
        · exact sub_eq_zero.mp e
      rw [h, hcl1, one_smul] at hzl
      exact hno l hzl
  apply hz0
  rw [← one_mul' z, ← Z.sum, sum_mul]
  exact Finset.sum_eq_zero fun l _ => hzero l

end EvenBlocks

/-- **A block of a special algebra with column `d⁻¹ · 1`, acting through a representation** (Lemma 15.17): for a
minimal nonzero even central self-adjoint projection `z` and a multiplicative `*`-representation `ρ`, there is a
graded-simple finite `*`-superalgebra of dimension `d` (the corner `z A`) with a multiplicative `*`-representation of
unit `ρ z` (`x ↦ ρ(V x)`), even for every operator for which `ρ` is even. -/
theorem exists_blockRep (hsp : A.m * A.mᴴ = 1) {d : ℕ}
    (hcol : A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((d : ℂ))⁻¹ • 1)
    {n : Type} [Fintype n] [DecidableEq n] (ρ : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ)
    (mul : ∀ x y, ρ (A.mul x y) = ρ x * ρ y) (star : ∀ x, ρ (A.sstar x) = (ρ x)ᴴ) {z : Fin A.N → ℂ}
    (hz : A.EvenCentral z) (hzz : A.mul z z = z) (hzs : A.sstar z = z) (hz0 : z ≠ 0)
    (hmin : ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e z = e → e = 0 ∨ e = z) :
    ∃ (B : FinSuperStarAlgebra) (_ : B.GradedSimple) (_ : B.N = d) (ρ' : (Fin B.N → ℂ) →ₗ[ℂ] Matrix n n ℂ),
      (∀ x y, ρ' (B.mul x y) = ρ' x * ρ' y) ∧ (∀ x, ρ' (B.sstar x) = (ρ' x)ᴴ) ∧ ρ' B.u = ρ z ∧
        ∀ Γ : Matrix n n ℂ, (∀ x, Γ * ρ x * Γ = ρ (A.γ *ᵥ x)) → ∀ x, Γ * ρ' x * Γ = ρ' (B.γ *ᵥ x) := by
  obtain ⟨Z⟩ := nonempty_evenBlocks A
  obtain ⟨l, rfl⟩ := Z.exists_eq_z hz hzz hz0 hmin
  have hV1 := Z.iso l
  have hV2 := Z.range l
  have hN : (corner hz hzz hzs hV1 hV2).N = d := by
    rw [corner_N]
    exact Z.k_eq_of_column hsp hcol l
  let ρ' : (Fin (Z.k l) → ℂ) →ₗ[ℂ] Matrix n n ℂ := ρ ∘ₗ Matrix.toLin' (Z.V l)
  have hρ' : ∀ x, ρ' x = ρ (Z.V l *ᵥ x) := fun x => rfl
  refine ⟨corner hz hzz hzs hV1 hV2, corner_gradedSimple hz hzz hzs hV1 hV2 hmin, hN, ρ', ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hρ', hρ', hρ', ← mul]
    exact congrArg ρ (corner_mul hz hzz hzs hV1 hV2 x y)
  · intro x
    rw [hρ', hρ', ← star]
    exact congrArg ρ (corner_st_eq hz hzz hzs hV1 hV2 x)
  · rw [hρ']
    exact congrArg ρ (corner_u_eq hz hzz hzs hV1 hV2)
  · intro Γ hΓ x
    rw [hρ', hρ', hΓ]
    exact congrArg ρ (corner_γ_eq hz hzz hzs hV1 hV2 x).symm

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
