module

public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The uniform atom of a split expectation
-/

@[expose] public section

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I T)

/-- The commutant projection reads the unique atom carrying the
uniform line. The scale is the original colour count divided
by that atom's own rank. -/
theorem commutantChannel_mulVec_uniformAtom (root : Fin D.blockCount)
    (one : ∀ a, D.multiplicity a = 1)
    (line : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) :
    D.commutantChannel *ᵥ (1 : I × I → ℂ) =
      ((Fintype.card I : ℂ) / (D.size root : ℂ)) • entries (D.codeAtom root) := by
  let X : Matrix I I ℂ := Matrix.of fun i j => (D.commutantChannel *ᵥ (1 : I × I → ℂ)) (i,j)
  have fixed : D.commutantChannel *ᵥ entries X = entries X := by
    change D.commutantChannel *ᵥ (D.commutantChannel *ᵥ 1) = D.commutantChannel *ᵥ 1
    rw [Matrix.mulVec_mulVec,D.commutantChannel_idempotent.eq]
  obtain ⟨c,sum⟩ := D.coefficients_of_code_fixed one X fixed
  have rowSum (a : Fin D.blockCount) : (∑ p : I × I, D.codeAtom a p.1 p.2) =
      if a = root then (Fintype.card I : ℂ) else 0 := by
    rw [Fintype.sum_prod_type]
    have row (i : I) : (∑ j, D.codeAtom a i j) = (D.codeAtom a *ᵥ (1 : I → ℂ)) i := by
      simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
    simp_rw [row,line]
    split_ifs <;> simp
  have overlap (a : Fin D.blockCount) : (D.codeAtom a * X).trace =
      if a = root then (Fintype.card I : ℂ) else 0 := by
    calc
      _ = star (entries (D.codeAtom a)) ⬝ᵥ entries X := by
        rw [Matrix.trace]
        simp only [dotProduct,Fintype.sum_prod_type,Matrix.diag,Matrix.mul_apply,Pi.star_apply,entries]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        have transposed := congrArg (fun A : Matrix I I ℂ => A i j) (D.codeAtom_hermitian a).eq
        change star (D.codeAtom a j i) = D.codeAtom a i j at transposed
        rw [transposed]
      _ = star (star (1 : I × I → ℂ) ⬝ᵥ D.commutantChannel *ᵥ entries (D.codeAtom a)) :=
        (D.commutantChannel_hermitian.star_dotProduct_mulVec_comm _ _).symm
      _ = star (∑ p : I × I, D.codeAtom a p.1 p.2) := by
        rw [D.commutantChannel_fixes_atom]
        simp only [star_one,dotProduct,Pi.one_apply,one_mul,entries]
      _ = _ := by rw [rowSum]; split_ifs <;> simp
  have coeff (a : Fin D.blockCount) : c a * (D.size a : ℂ) =
      if a = root then (Fintype.card I : ℂ) else 0 := by
    have read := overlap a
    rw [sum,Matrix.mul_sum,Matrix.trace_sum,Finset.sum_eq_single a] at read
    · rw [Matrix.mul_smul,D.codeAtom_mul,ite_eq_left rfl,Matrix.trace_smul,
        D.codeAtom_trace,one,mul_one,smul_eq_mul] at read
      exact read
    · intro b _ different
      simp only [Matrix.mul_smul,D.codeAtom_mul,ite_eq_right (Ne.symm different),smul_zero,Matrix.trace_zero]
    · simp
  have h (a : Fin D.blockCount) : c a =
      if a = root then (Fintype.card I : ℂ) / (D.size root : ℂ) else 0 := by
    have live : (D.size a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.size_pos a).ne'
    by_cases same : a = root
    · subst a
      rw [ite_eq_left rfl]
      exact (eq_div_iff live).mpr ((coeff root).trans (ite_eq_left rfl))
    · rw [ite_eq_right same]
      exact (mul_eq_zero.mp ((coeff a).trans (ite_eq_right same))).resolve_right live
  change entries X = _
  rw [sum,Finset.sum_eq_single root]
  · rw [h,ite_eq_left rfl]
    rfl
  · intro a _ different
    rw [h,ite_eq_right different,zero_smul]
  · simp

end SymPlGH.SplitExpectationModel
