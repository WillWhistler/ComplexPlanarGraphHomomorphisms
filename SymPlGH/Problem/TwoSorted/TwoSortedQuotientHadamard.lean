module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionClassRowGram
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Hadamard descent through uniform phase classes

A rectangular block with equally sized column classes, unit phases
within each class, unit entries and orthogonal rows descends to a
complex Hadamard matrix on the quotient classes. The class count and
width are explicit hypotheses. The theorem is the final abstract
linear-algebra step.
-/

@[expose] public section

open scoped Classical BigOperators

namespace SymPlGH.TwoSorted

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

/-- Reindex a square representative block whose entries are unitary
and whose rows have the Hadamard Gram matrix. -/
theorem hadamard_of_reindexed_rowGram
    (e : B ≃ A) (Λ : A → B → ℂ)
    (hunit : ∀ i j, Λ i j ∈ unitary ℂ)
    (hrow : ∀ i k,
      (∑ j : B, Λ i j * star (Λ k j)) =
        (Fintype.card A : ℂ) * (if i = k then 1 else 0))
    (hcard : 0 < Fintype.card A) :
    Matrix.IsHadamard (fun i j : A => Λ i (e.symm j)) := by
  let M : Matrix A A ℂ := fun i j => Λ i (e.symm j)
  have hn : (Fintype.card A : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hcard
  apply Matrix.IsHadamard.of_mul_conjTranspose
    (A := M) ?_ ?_ (IsRegular.of_ne_zero hn)
  · intro i j
    exact hunit i (e.symm j)
  · ext i k
    change (M * M.conjTranspose) i k =
      ((Fintype.card A : ℂ) • (1 : Matrix A A ℂ)) i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    calc
      (∑ j : A, Λ i (e.symm j) * star (Λ k (e.symm j))) =
          ∑ j : B, Λ i j * star (Λ k j) := by
            apply Fintype.sum_equiv e.symm
            intro j
            rfl
      _ = _ := hrow i k

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

variable {X Y : Type*} [DecidableEq X] [Fintype Y] (T : Finset X)

/-- Uniform unit phases and row orthogonality give a complex Hadamard
matrix after choosing a bijection between quotient classes and rows. -/
theorem classPhase_quotientHadamard
    (S : Setoid Y) (n : ℕ)
    (hcard : ∀ c : Quotient S,
      Fintype.card {y : Y // Quotient.mk S y = c} = n)
    (hquot : Fintype.card (Quotient S) = T.card)
    (hwidth : n * T.card = Fintype.card Y)
    (hq : 0 < Fintype.card Y)
    (K : X → Y → ℂ) (ω : Y → ℂ)
    (hω : ∀ y, ω y * star (ω y) = 1)
    (hK : ∀ (x : T) y,
      K x.1 y = K x.1 (Quotient.out (Quotient.mk S y)) * ω y)
    (hunit : ∀ (x : T) (c : Quotient S),
      K x.1 (Quotient.out c) ∈ unitary ℂ)
    (horth : ∀ x x' : T,
      (∑ y : Y, K x.1 y * star (K x'.1 y)) =
        (Fintype.card Y : ℂ) * (if x = x' then 1 else 0)) :
    let e : Quotient S ≃ T :=
      Fintype.equivOfCardEq (by simpa using hquot)
    Matrix.IsHadamard
      (fun x j : T => K x.1 (Quotient.out (e.symm j))) := by
  have hn0 : n ≠ 0 := by
    intro hz
    rw [hz] at hwidth
    simp at hwidth
    exact (Nat.ne_of_gt hq) hwidth.symm
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have ht : 0 < T.card := by
    by_contra hz
    have ht0 := Nat.eq_zero_of_not_pos hz
    rw [ht0] at hwidth
    simp at hwidth
    exact (Nat.ne_of_gt hq) hwidth.symm
  let e : Quotient S ≃ T :=
    Fintype.equivOfCardEq (by simpa using hquot)
  change Matrix.IsHadamard
    (fun x j : T => K x.1 (Quotient.out (e.symm j)))
  apply hadamard_of_reindexed_rowGram e
    (fun x c => K x.1 (Quotient.out c)) hunit ?_ (by simpa using ht)
  intro x x'
  have hsum := classPhase_rowGram S n hcard
    (fun r : T => fun y => K r.1 y)
    (fun r c => K r.1 (Quotient.out c)) ω hω hK x x'
  have hcalc :
      (n : ℂ) * (∑ c : Quotient S,
        K x.1 (Quotient.out c) * star (K x'.1 (Quotient.out c))) =
      (n : ℂ) * ((T.card : ℂ) *
        (if x = x' then 1 else 0)) := by
    calc
      _ = ∑ y : Y, K x.1 y * star (K x'.1 y) := hsum.symm
      _ = (Fintype.card Y : ℂ) *
          (if x = x' then 1 else 0) := horth x x'
      _ = (n : ℂ) * ((T.card : ℂ) *
          (if x = x' then 1 else 0)) := by
        have hcast : (Fintype.card Y : ℂ) =
            (n : ℂ) * (T.card : ℂ) := by
          exact_mod_cast hwidth.symm
        rw [hcast]
        ring
  simpa only [Fintype.card_coe] using mul_left_cancel₀ hn hcalc

end SymPlGH.TwoSorted
