module

public import SymPlGH.Decision.Run.LiftRat
public import SymPlGH.Decision.Run.M1Power

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code of the integer lift

Lemma 20.5: the lift repeats each row `ν_x` times and each column
`ν'_y` times and divides the entries by the bases, `D(i, j) =
A(x, y) / (b_x b'_y)`. With the moduli of the entries the base of row `x` is
`b_x = ρ(x', 0) / ρ(0, 0)` for any row `x'` proportional to row `0` at the
level of `x` (`refRow`); in ordinary mode both ends use the row data.
`liftCode d k` lists the copies in increasing order of the original rows.
-/

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Structure

namespace Lift

/-- The transposed code. -/
def transC (c : SheetCode) : SheetCode :=
  (c.1, (c.cols, c.rows), c.vars,
    (List.range c.cols).map fun y => (List.range c.rows).map fun x => c.entry x y)

/-- The transposed moduli. -/
def transM (m : List (List (ℕ × ℕ))) (rows cols : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range cols).map fun y => (List.range rows).map fun x => modAt m x y

/-- A row proportional to row `0` at the level of `x`. -/
def refRow (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ) : ℕ :=
  ((List.range c.rows).find? fun x' =>
    M1.propB c x' 0 && M1.isE c (M1.levN c m x') (M1.levN c m x)).getD x

/-- The inverse base `ρ(0, 0) / ρ(x', 0)` of row `x`. -/
def wN (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ) : NumC :=
  (CP.int ((modAt m 0 0).1 * (modAt m (refRow c m x) 0).2),
    CP.int ((modAt m 0 0).2 * (modAt m (refRow c m x) 0).1))

/-- The row copies. -/
def rowsL (c : SheetCode) (m : List (List (ℕ × ℕ))) (k : ℕ) : List ℕ :=
  LiftRat.copyList m c.rows c.cols k

/-- The column copies (the row copies in ordinary mode). -/
def colsL (c : SheetCode) (m : List (List (ℕ × ℕ))) (k : ℕ) : List ℕ :=
  if c.1 then rowsL c m k else LiftRat.copyList (transM m c.rows c.cols) c.cols c.rows k

/-- The inverse base of a column (of a row in ordinary mode). -/
def wC (c : SheetCode) (m : List (List (ℕ × ℕ))) (y : ℕ) : NumC :=
  if c.1 then wN c m y else wN (transC c) (transM m c.rows c.cols) y

/-- **The code of the lift.** -/
def liftCode (d : SheetCode × List (List (ℕ × ℕ))) (k : ℕ) : SheetCode :=
  (d.1.1, ((rowsL d.1 d.2 k).length, (colsL d.1 d.2 k).length), d.1.vars,
    (rowsL d.1 d.2 k).map fun x => (colsL d.1 d.2 k).map fun y =>
      NumC.mul (NumC.mul (d.1.entry x y) (wN d.1 d.2 x)) (wC d.1 d.2 y))

/-- Every entry `(i, j)` in range of the lifted code is the original entry at the listed row and
    column, multiplied by the row weight `wN` and the column weight `wC`. -/
theorem liftCode_entry (d : SheetCode × List (List (ℕ × ℕ))) (k : ℕ) {i j : ℕ}
    (hi : i < (rowsL d.1 d.2 k).length) (hj : j < (colsL d.1 d.2 k).length) :
    (liftCode d k).entry i j = NumC.mul (NumC.mul (d.1.entry ((rowsL d.1 d.2 k)[i])
      ((colsL d.1 d.2 k)[j])) (wN d.1 d.2 ((rowsL d.1 d.2 k)[i]))) (wC d.1 d.2 ((colsL d.1 d.2 k)[j])) := by
  simp [SheetCode.entry, liftCode, List.getD_eq_getElem?_getD, hi, hj]

/-! ### Counting copies -/

/-- The count of `x` in the list repeating each `x'` `f x'` times is `f x` for `x < n` and zero
    otherwise. -/
theorem count_flatMap_range (f : ℕ → ℕ) (x : ℕ) : ∀ n : ℕ,
    ((List.range n).flatMap fun x' => List.replicate (f x') x').count x = if x < n then f x else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.count_append, count_flatMap_range f x n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
    by_cases h1 : x < n
    · have h2 : x < n + 1 := by omega
      have h3 : ¬ n = x := by omega
      simp [h1, h2, h3]
    · by_cases h4 : x = n
      · subst h4; simp
      · have h2 : ¬ x < n + 1 := by omega
        simp [h1, h2, Ne.symm h4]

/-- The number of copies of row `x` in the copy list is its multiplicity `nuOf`. -/
theorem count_copyList (m : List (List (ℕ × ℕ))) (rows cols k x : ℕ) (hx : x < rows) :
    (LiftRat.copyList m rows cols k).count x = LiftRat.nuOf m rows cols k x := by
  rw [LiftRat.copyList, count_flatMap_range, M1.iteT hx]

/-- Summing the indicator of `x` over the entries is the count of `x`. -/
theorem sum_ite_getElem (x : ℕ) : ∀ l : List ℕ,
    ∑ i : Fin l.length, (if l[i] = x then 1 else 0) = l.count x
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), (if (a :: l)[i] = x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    have e : ∀ i : Fin l.length, (a :: l)[(i.succ : Fin (l.length + 1))] = l[i] := fun i => rfl
    simp only [e]
    rw [sum_ite_getElem x l, List.count_cons]
    show (if a = x then 1 else 0) + _ = _
    by_cases h : a = x <;> simp [h, add_comm]

/-- The number of positions of a list holding `x` is the count of `x`. -/
theorem card_fibre_eq_count (l : List ℕ) (x : ℕ) :
    Fintype.card {i : Fin l.length // l[i] = x} = l.count x := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, sum_ite_getElem]

/-- Every entry of the copy list is a row index. -/
theorem mem_copyList_lt (m : List (List (ℕ × ℕ))) (rows cols k : ℕ) {x : ℕ}
    (hx : x ∈ LiftRat.copyList m rows cols k) : x < rows := by
  rw [LiftRat.copyList, List.mem_flatMap] at hx
  obtain ⟨x', hx', hmem⟩ := hx
  rw [(List.eq_of_mem_replicate hmem)]
  exact List.mem_range.1 hx'

/-! ### Values -/

/-- The described weight `wN c m x` is well defined, and its value is the inverse of the ratio of
    the moduli at the reference row of `x` and at the origin. -/
theorem val_wN (y : ℕ → ℝ) (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ)
    (h0 : 0 < (modAt m 0 0).2) (h1 : 0 < (modAt m (refRow c m x) 0).1) :
    NumC.Good y (wN c m x) ∧ NumC.val y (wN c m x) =
      ((LiftRat.qPair (modAt m (refRow c m x) 0) / LiftRat.qPair (modAt m 0 0) : ℚ) : ℂ)⁻¹ := by
  refine ⟨?_, ?_⟩
  · simp [NumC.Good, wN]; exact ⟨h0.ne', h1.ne'⟩
  · simp [NumC.val, wN, LiftRat.qPair]
    field_simp

/-- The search of `refRow` returns a row proportional to row `0` at the level of `x`. -/
theorem refRow_spec (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ)
    (hex : ∃ x' < c.rows, (M1.propB c x' 0 && M1.isE c (M1.levN c m x') (M1.levN c m x)) = true) :
    refRow c m x < c.rows ∧
      (M1.propB c (refRow c m x) 0 && M1.isE c (M1.levN c m (refRow c m x)) (M1.levN c m x)) = true := by
  unfold refRow
  cases h : (List.range c.rows).find? (fun x' =>
      M1.propB c x' 0 && M1.isE c (M1.levN c m x') (M1.levN c m x)) with
  | none =>
    exfalso
    obtain ⟨x', hx', hp⟩ := hex
    rw [List.find?_eq_none] at h
    exact h x' (List.mem_range.2 hx') hp
  | some r =>
    exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

end Lift

end SymPlGH.Decision.Run
