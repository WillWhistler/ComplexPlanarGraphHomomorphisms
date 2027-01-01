module

public import Mathlib.GroupTheory.Perm.Fin
public import SymPlGH.Core.GaussianSelectedModeOrder
public import SymPlGH.Core.GaussianRawModeWordPhase
public import SymPlGH.Core.GaussianLocalModeInterleaving
/-!
# Permutation signs from mode-word inversions

The Pfaffian reindexing theorem uses the sign of a finite
permutation. The public Koszul and physical word calculations use a
binary inversion phase. This module identifies those two signs for
the literal list of images of a permutation. It is the algebraic
interface for the occupied physical-to-vertex chart permutation.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement.OddInversions
open SymPlGH.Core
open scoped Classical

/-- The binary phase sign of a sum is the product of the signs. -/
theorem binaryPhaseSign_finset_sum
    {K α : Type} [Field K] [DecidableEq α]
    (s : Finset α) (bits : α → ZMod 2) :
    binaryPhaseSign (K := K) (∑ i ∈ s, bits i) =
      ∏ i ∈ s, binaryPhaseSign (K := K) (bits i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      rw [binaryPhaseSign_add, ih]

/-- The exact mode-word inversion phase of a finite permutation. -/
theorem permModeWord_phase_eq_Ioi
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    listOddPhase (fun _ : Fin n => true) Fin.val
        (List.ofFn fun i : Fin n => σ i) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        if σ i > σ j then (1 : ZMod 2) else 0 := by
  let word := List.ofFn fun i : Fin n => σ i
  let E : Fin word.length ≃ Fin n :=
    finCongr (List.length_ofFn (f := fun i : Fin n => σ i))
  have hget (i : Fin word.length) : word.get i = σ (E i) := by
    unfold word
    rw [List.get_ofFn]
    apply congrArg σ
    apply Fin.ext
    rfl
  unfold listOddPhase
  simp only [true_and]
  change (∑ i : Fin word.length,
      ∑ j : Fin word.length,
        if i < j ∧ (word.get i).val > (word.get j).val
        then (1 : ZMod 2) else 0) = _
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ (σ i).val > (σ j).val
          then (1 : ZMod 2) else 0 := by
      apply Fintype.sum_equiv E
      intro i
      apply Fintype.sum_equiv E
      intro j
      rw [hget, hget]
      simp [E, finCongr]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (Finset.Ioi i : Finset (Fin n)) =
          Finset.univ.filter (i < ·) by ext j; simp]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j <;> simp [hij]

/-- The permutation sign is the scalar sign of its literal
inversion word; this includes zero- and one-mode cases. -/
theorem permSign_eq_binaryPhaseSign_modeWord
    {K : Type} [Field K]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((σ.sign : ℤ) : K) =
      binaryPhaseSign (K := K)
        (listOddPhase (fun _ : Fin n => true) Fin.val
          (List.ofFn fun i : Fin n => σ i)) := by
  rw [permModeWord_phase_eq_Ioi]
  rw [binaryPhaseSign_sum]
  simp_rw [binaryPhaseSign_finset_sum]
  rw [σ.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hne : σ i ≠ σ j :=
    fun h => (ne_of_lt hij) (σ.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [hlt, not_lt_of_ge (le_of_lt hlt)]
  · simp [hgt, not_lt_of_ge (le_of_lt hgt)]

end SymPlGH.Core.Gaussian
