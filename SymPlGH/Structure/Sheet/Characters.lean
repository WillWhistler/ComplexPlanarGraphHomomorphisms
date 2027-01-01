module

public import SymPlGH.Structure.Rectangular.Separation

/-!
# One integer character nonzero at finitely many nontorsion elements

Lemma 25.2: the separating linear form on the free exponent
vectors. In a finitely generated commutative group, for finitely many
nontorsion elements there is one homomorphism to `ℤ` that is nonzero at
each of them. From one character per element
(`exists_integerCharacter_of_nontorsion`) the combination `f ^ N * ψ` with
`N` larger than every value of `ψ` keeps the earlier values nonzero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open SymPlGH.Structure.Rectangular

/-- For a finite set of elements of infinite order in a finitely generated commutative group, some
    integer character moves all of them. -/
theorem exists_integerCharacter_of_finset {G : Type} [CommGroup G] [Group.FG G] [DecidableEq G]
    (S : Finset G) (free : ∀ x ∈ S, ¬ IsOfFinOrder x) :
    ∃ f : G →* Multiplicative ℤ, ∀ x ∈ S, f x ≠ 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S notMem ih =>
      obtain ⟨f, hf⟩ := ih fun x hx => free x (Finset.mem_insert_of_mem hx)
      obtain ⟨ψ, hψ⟩ := exists_integerCharacter_of_nontorsion a (free a (Finset.mem_insert_self a S))
      let N : ℕ := 1 + ∑ x ∈ insert a S, (Multiplicative.toAdd (ψ x)).natAbs
      have bound : ∀ x ∈ insert a S, (Multiplicative.toAdd (ψ x)).natAbs < N := by
        intro x hx
        have := Finset.single_le_sum (f := fun x => (Multiplicative.toAdd (ψ x)).natAbs)
          (fun _ _ => Nat.zero_le _) hx
        omega
      refine ⟨f ^ N * ψ, fun x hx => ?_⟩
      intro h
      have additive : (N : ℤ) * Multiplicative.toAdd (f x) + Multiplicative.toAdd (ψ x) = 0 := by
        have := congrArg Multiplicative.toAdd h
        simpa [MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_pow, toAdd_mul] using this
      have small := bound x hx
      by_cases zero : Multiplicative.toAdd (f x) = 0
      · rw [zero, mul_zero, zero_add] at additive
        rcases Finset.mem_insert.mp hx with rfl | hS
        · exact hψ (Multiplicative.toAdd.injective (by simpa using additive))
        · exact hf x hS (Multiplicative.toAdd.injective (by simpa using zero))
      · have : (N : ℤ) ≤ |(N : ℤ) * Multiplicative.toAdd (f x)| := by
          rw [abs_mul, Nat.abs_cast]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Int.one_le_abs zero)
        have eq : |(N : ℤ) * Multiplicative.toAdd (f x)| = |Multiplicative.toAdd (ψ x)| := by
          rw [show (N : ℤ) * Multiplicative.toAdd (f x) = -Multiplicative.toAdd (ψ x) by
            linarith, abs_neg]
        rw [eq, Int.abs_eq_natAbs] at this
        omega

end SymPlGH.Structure
