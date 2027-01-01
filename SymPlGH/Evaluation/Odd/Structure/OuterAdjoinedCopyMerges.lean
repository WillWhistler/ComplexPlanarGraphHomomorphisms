module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCableNatural

/-!
# Cables of the frame with the pairs over copies of the old cable (Lemma 15.17)

See Lemma 15.17.

The cable `Old′` of the frame with the pairs is the direct sum over the merges `m_c` of copies `Old c` of the old
cable, one for each summand, `Old′ (1 ⊗ (m_c ⊗ 1)) = ((m_c ⊗ 1) ⊗ 1) Old c`:

* `cable_back_of_merges_copies`: the adjoint merge laws, from the merge laws at all the summands, the merges being
  isometries with orthogonal ranges summing to the identity;
* `cable_natural_of_merges_copies`: **the cable `Old′` is natural for `Σ_c (m_c ⊗ 1) J_c (m_c ⊗ 1)ᴴ`** when each copy
  `Old c` is natural for `J_c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Copies

variable {T T' Y X : Type*} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

/-- **The adjoint merge laws for copies of the old cable**: if the maps `m_c` are isometries with orthogonal ranges
summing to the identity and a cable `Old′` carries every `m_c ⊗ 1` to the copy `Old c`, then every copy `Old c`
carries `(m_c ⊗ 1)ᴴ` back to `Old′`. -/
theorem cable_back_of_merges_copies {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Old : ι → Matrix ((T × Y) × X) (X × (T × Y)) ℂ) (Old' : Matrix ((T' × Y) × X) (X × (T' × Y)) ℂ)
    (m : ι → Matrix T' T ℂ) (orth : ∀ c c', (m c)ᴴ * m c' = if c = c' then 1 else 0)
    (sum : ∑ c, m c * (m c)ᴴ = 1)
    (merge : ∀ c, Old' * ((1 : Matrix X X ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((m c ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) * Old c) (c : ι) :
    Old c * ((1 : Matrix X X ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) =
      ((m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Old' := by
  have hsum : ∑ c', (m c' ⊗ₖ (1 : Matrix Y Y ℂ)) * (m c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = 1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← Fine.sum_kronecker_one, sum, Matrix.one_kronecker_one]
  have horth : ∀ c', (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (m c' ⊗ₖ (1 : Matrix Y Y ℂ)) = if c = c' then 1 else 0 := by
    intro c'
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, orth]
    split_ifs
    · exact Matrix.one_kronecker_one
    · exact Matrix.zero_kronecker _
  have one_kron_mul : ∀ (A : Matrix (T' × Y) (T × Y) ℂ) (B : Matrix (T × Y) (T' × Y) ℂ),
      (1 : Matrix X X ℂ) ⊗ₖ (A * B) = ((1 : Matrix X X ℂ) ⊗ₖ A) * ((1 : Matrix X X ℂ) ⊗ₖ B) := fun A B => by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have kron_one_mul : ∀ (A : Matrix (T × Y) (T' × Y) ℂ) (B : Matrix (T' × Y) (T × Y) ℂ),
      (A ⊗ₖ (1 : Matrix X X ℂ)) * (B ⊗ₖ (1 : Matrix X X ℂ)) = (A * B) ⊗ₖ (1 : Matrix X X ℂ) := fun A B => by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  symm
  calc ((m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Old'
      = ((m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Old' *
          ((1 : Matrix X X ℂ) ⊗ₖ ∑ c', (m c' ⊗ₖ (1 : Matrix Y Y ℂ)) * (m c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) := by
        rw [hsum, Matrix.one_kronecker_one, Matrix.mul_one]
    _ = ∑ c', (((m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (m c' ⊗ₖ (1 : Matrix Y Y ℂ))) ⊗ₖ (1 : Matrix X X ℂ)) * Old c' *
          ((1 : Matrix X X ℂ) ⊗ₖ (m c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) := by
        rw [SymPlGH.Decision.Even.one_kronecker_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [one_kron_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Old', merge c', ← Matrix.mul_assoc, kron_one_mul]
    _ = Old c * ((1 : Matrix X X ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) := by
        simp only [horth]
        rw [Finset.sum_eq_single c]
        · rw [ite_eq_left rfl, Matrix.one_kronecker_one, Matrix.one_mul]
        · intro b _ hb
          rw [ite_eq_right (Ne.symm hb), Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_mul]
        · intro h
          exact absurd (Finset.mem_univ c) h

/-- **The cable of the frame with the pairs over copies of the old cable is natural for the sum of the merged maps**
(Lemma 15.17): when every copy `Old c` is natural for `J_c`, `Old′` is natural for `Σ_c (m_c ⊗ 1) J_c (m_c ⊗ 1)ᴴ`. -/
theorem cable_natural_of_merges_copies {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Old : ι → Matrix ((T × Y) × X) (X × (T × Y)) ℂ) (Old' : Matrix ((T' × Y) × X) (X × (T' × Y)) ℂ)
    (m : ι → Matrix T' T ℂ) (orth : ∀ c c', (m c)ᴴ * m c' = if c = c' then 1 else 0)
    (sum : ∑ c, m c * (m c)ᴴ = 1)
    (merge : ∀ c, Old' * ((1 : Matrix X X ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((m c ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) * Old c)
    (J : ι → Matrix (T × Y) (T × Y) ℂ)
    (rule : ∀ c, Old c * ((1 : Matrix X X ℂ) ⊗ₖ J c) = (J c ⊗ₖ (1 : Matrix X X ℂ)) * Old c) :
    Old' * ((1 : Matrix X X ℂ) ⊗ₖ
        ∑ c, (m c ⊗ₖ (1 : Matrix Y Y ℂ)) * J c * (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) =
      ((∑ c, (m c ⊗ₖ (1 : Matrix Y Y ℂ)) * J c * (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * Old' := by
  rw [SymPlGH.Decision.Even.one_kronecker_sum, Fine.sum_kronecker_one, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun c _ =>
    cable_natural_merged_of_adjoint (Old c) Old' (m c ⊗ₖ (1 : Matrix Y Y ℂ)) (merge c)
      (cable_back_of_merges_copies Old Old' m orth sum merge c) (J c) (rule c)

end Copies

end SymPlGH.Evaluation.Odd
