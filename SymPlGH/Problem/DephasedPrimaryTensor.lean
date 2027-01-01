module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeClasses
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Coprime power factors of a dephased core

The two power tables of a root-of-unity core recover the original
entry by multiplication. In a dephased table proportional rows and
columns of each power table are equal. Joint class coordinates
therefore give a tensor factorization over the same field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- Choose the two coprime CRT powers. The first exponent kills the
second period and the second kills the first period. -/
theorem exists_coprime_phase_powers (first second : ℕ) (coprime : first.Coprime second) :
    ∃ eFirst eSecond : ℕ, second ∣ eFirst ∧ first ∣ eSecond ∧
      eFirst + eSecond ≡ 1 [MOD first * second] := by
  let a := Nat.chineseRemainder coprime 1 0
  let b := Nat.chineseRemainder coprime 0 1
  refine ⟨a.val, b.val, Nat.modEq_zero_iff_dvd.mp a.property.2,
    Nat.modEq_zero_iff_dvd.mp b.property.1, ?_⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp
    ⟨by simpa using a.property.1.add b.property.1,
      by simpa using a.property.2.add b.property.2⟩

private theorem coprime_power_period {K : Type} [Monoid K] {first second e : ℕ}
    (x : K) (period : x ^ (first * second) = 1) (divides : second ∣ e) :
    (x ^ e) ^ first = 1 := by
  have hm : first * second ∣ e * first := by
    rw [mul_comm e first]
    exact Nat.mul_dvd_mul_left _ divides
  rw [← pow_mul, pow_eq_pow_of_modEq (Nat.modEq_zero_iff_dvd.mpr hm) period, pow_zero]

private theorem row_eq_of_anchor_ones
    {K : Type} [Field K] {r s : ℕ} (M : Fin r → Fin s → K)
    (j₀ : Fin s) (ones : ∀ i, M i j₀ = 1) (i i' : Fin r)
    (proportional : RectRowProportional M i i') (j : Fin s) : M i j = M i' j := by
  obtain ⟨a, _, row⟩ := proportional
  have anchor := row j₀
  simp only [ones, mul_one] at anchor
  simpa only [← anchor, one_mul] using row j

/-- A single power table factors through its row and column classes.
The supplied representatives are right inverses to the class maps. -/
theorem dephasedPower_entry_eq_classRepresentatives
    {K : Type} [Field K] {q : ℕ} {L R : Type}
    (H : Fin q → Fin q → K) (i₀ j₀ : Fin q)
    (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (exponent : ℕ)
    (row : Fin q → L) (col : Fin q → R) (rowRep : L → Fin q) (colRep : R → Fin q)
    (readRow : Function.RightInverse rowRep row) (readCol : Function.RightInverse colRep col)
    (rowProportional : ∀ i i', row i = row i' →
      RectRowProportional (fun x y => H x y ^ exponent) i i')
    (colProportional : ∀ j j', col j = col j' →
      RectColumnProportional (fun x y => H x y ^ exponent) j j')
    (i j : Fin q) :
    H i j ^ exponent = H (rowRep (row i)) (colRep (col j)) ^ exponent := by
  calc
    _ = H (rowRep (row i)) j ^ exponent :=
      row_eq_of_anchor_ones (fun x y => H x y ^ exponent) j₀
        (fun x => by simp [firstColumn x]) i (rowRep (row i))
        (rowProportional _ _ (readRow _).symm) j
    _ = _ :=
      row_eq_of_anchor_ones (fun y x => H x y ^ exponent) i₀
        (fun y => by simp [firstRow y]) j (colRep (col j))
        (colProportional _ _ (readCol _).symm) (rowRep (row i))

/-- Joint coordinates for the two power quotients determine an exact
tensor factorization. Its factors are dephased at the corresponding
anchors and retain separate entrywise periods. -/
theorem dephasedCore_tensor_of_powerClasses
    {K : Type} [Field K] {q m n : ℕ} (H : Fin q → Fin q → K)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (row : Fin q ≃ Fin m × Fin n) (col : Fin q ≃ Fin m × Fin n)
    (first second a b : ℕ) (period : ∀ i j, H i j ^ (first * second) = 1)
    (aDiv : second ∣ a) (bDiv : first ∣ b) (sumExp : a + b ≡ 1 [MOD first * second])
    (rowA : ∀ i j, (row i).1 = (row j).1 → RectRowProportional (fun x y => H x y ^ a) i j)
    (colA : ∀ i j, (col i).1 = (col j).1 → RectColumnProportional (fun x y => H x y ^ a) i j)
    (rowB : ∀ i j, (row i).2 = (row j).2 → RectRowProportional (fun x y => H x y ^ b) i j)
    (colB : ∀ i j, (col i).2 = (col j).2 → RectColumnProportional (fun x y => H x y ^ b) i j) :
    ∃ (A : Fin m → Fin m → K) (B : Fin n → Fin n → K),
      (∀ i j, H i j = A (row i).1 (col j).1 * B (row i).2 (col j).2) ∧
      (∀ i j, A i j ^ first = 1) ∧ (∀ i j, B i j ^ second = 1) ∧
      (∀ j, A (row i₀).1 j = 1) ∧ (∀ i, A i (col j₀).1 = 1) ∧
      (∀ j, B (row i₀).2 j = 1) ∧ (∀ i, B i (col j₀).2 = 1) := by
  let rowARep (i : Fin m) := row.symm (i, (row i₀).2)
  let colARep (j : Fin m) := col.symm (j, (col j₀).2)
  let rowBRep (i : Fin n) := row.symm ((row i₀).1, i)
  let colBRep (j : Fin n) := col.symm ((col j₀).1, j)
  have readA (i j : Fin q) : H i j ^ a = H (rowARep (row i).1) (colARep (col j).1) ^ a := by
    apply dephasedPower_entry_eq_classRepresentatives H i₀ j₀ firstRow firstColumn a
      (fun i => (row i).1) (fun j => (col j).1) rowARep colARep
      (fun i => by simp [rowARep]) (fun j => by simp [colARep]) rowA colA
  have readB (i j : Fin q) : H i j ^ b = H (rowBRep (row i).2) (colBRep (col j).2) ^ b := by
    apply dephasedPower_entry_eq_classRepresentatives H i₀ j₀ firstRow firstColumn b
      (fun i => (row i).2) (fun j => (col j).2) rowBRep colBRep
      (fun i => by simp [rowBRep]) (fun j => by simp [colBRep]) rowB colB
  refine ⟨fun i j => H (rowARep i) (colARep j) ^ a,
    fun i j => H (rowBRep i) (colBRep j) ^ b, ?_,
    fun i j => coprime_power_period _ (period _ _) aDiv,
    fun i j => coprime_power_period _ (by rw [mul_comm]; apply period) bDiv, ?_, ?_, ?_, ?_⟩
  · intro i j
    change H i j = H (rowARep (row i).1) (colARep (col j).1) ^ a *
      H (rowBRep (row i).2) (colBRep (col j).2) ^ b
    rw [← readA, ← readB, ← pow_add, pow_eq_pow_of_modEq sumExp (period i j), pow_one]
  · intro j
    simp [rowARep, firstRow]
  · intro i
    simp [colARep, firstColumn]
  · intro j
    simp [rowBRep, firstRow]
  · intro i
    simp [colBRep, firstColumn]

end SymPlGH.TwoSorted
