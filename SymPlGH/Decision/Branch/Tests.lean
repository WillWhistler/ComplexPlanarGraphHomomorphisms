module

public import SymPlGH.Decision.Run.SpecCert
public import SymPlGH.FiniteType.SheetAlgebra
public import SymPlGH.FiniteType.SortedCriterion
public import SymPlGH.FiniteType.ReturnTranspose
public import SymPlGH.Decision.Branch.PowerSums

/-!
# The branch tests on the numbers of a code

Lemma 45.1(a) (at core order one accept directly, and use the odd-moment tests. The branch depends on whether they
all vanish), Section 16 and Lemma 45.1(b). The tests read one shore of a sheet:
an array `e x j` of fractions (`m` colours on the shore, `k` on the other) in the described numbers
`ds`.

* `sameB`: two colours are twins (their rows are proportional), by the
  minors against the column `0`.
* `oneClassB`: every colour is a twin of the colour `0`.
* `oddVanishB`: for every colour `x₀` and every odd `n < 2m`, the sum of
  `e x 0 ^ n` over the twins `x` of `x₀` vanishes.

At any periodic lift of the denoted array these are, respectively, equality
of the classes (`sameB_iff`), order one (`oneClassB_iff`) and the vanishing
of every odd class moment `∑_{x ∈ C_a} βₓⁿ` (`oddVanishB_iff`). No period
of the phases is needed: the odd exponents below `2m` suffice
(`oddPowerSum_eq_zero`), and the column `0` contributes a nonzero factor
constant on each class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly
open scoped BigOperators

/-! ### The tests -/

/-- The sum of a list of fractions. -/
def sumC (l : List NumC) : NumC := l.foldr NumC.add (NumC.ofInt 0)

/-- The minors of two rows against the column `0`. -/
def sameAtoms (e : ℕ → ℕ → NumC) (k x x' : ℕ) : List Atom :=
  (List.range k).flatMap fun j =>
    eqAtoms (NumC.mul (e x j) (e x' 0)) (NumC.mul (e x' j) (e x 0))

/-- **Twins**: the rows `x`, `x'` are proportional. -/
def sameB (ds : List Iso) (e : ℕ → ℕ → NumC) (k x x' : ℕ) : Bool :=
  Spec.decideAt ds (sameAtoms e k x x')

/-- **Order one**: every colour is a twin of the colour `0`. -/
def oneClassB (ds : List Iso) (e : ℕ → ℕ → NumC) (m k : ℕ) : Bool :=
  (List.range m).all fun x => sameB ds e k x 0

/-- The class sum `∑_{x ~ x₀} e x 0 ^ n`. -/
def classMoment (ds : List Iso) (e : ℕ → ℕ → NumC) (m k x₀ n : ℕ) : NumC :=
  sumC (((List.range m).filter fun x => sameB ds e k x x₀).map fun x => NumC.npow (e x 0) n)

/-- The odd class sums below `2m`. -/
def oddMomentAtoms (ds : List Iso) (e : ℕ → ℕ → NumC) (m k : ℕ) : List Atom :=
  (List.range m).flatMap fun x₀ =>
    ((List.range (2 * m)).filter fun n => decide (n % 2 = 1)).flatMap fun n =>
      zeroAtoms (classMoment ds e m k x₀ n).1

/-- **All odd class moments vanish.** -/
def oddVanishB (ds : List Iso) (e : ℕ → ℕ → NumC) (m k : ℕ) : Bool :=
  Spec.decideAt ds (oddMomentAtoms ds e m k)

/-! ### List sums -/

/-- A sum of well-defined described numbers is well defined and its value is the sum of the values. -/
theorem sumC_spec (y : ℕ → ℝ) (l : List NumC) (h : ∀ a ∈ l, NumC.Good y a) :
    NumC.Good y (sumC l) ∧ NumC.val y (sumC l) = (l.map (NumC.val y)).sum := by
  induction l with
  | nil => exact ⟨NumC.good_ofInt y 0, by simp [sumC]⟩
  | cons a l ih =>
    obtain ⟨g, v⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ga := h a List.mem_cons_self
    refine ⟨NumC.good_add y ga g, ?_⟩
    change NumC.val y (NumC.add a (sumC l)) = _
    rw [NumC.val_add y ga g, v, List.map_cons, List.sum_cons]

/-- The sum of `f` over the numbers below `m` satisfying `p` is the sum over `Fin m` of `f x` where
    `p x`, and zero elsewhere. -/
theorem sum_filter_range (m : ℕ) (p : ℕ → Bool) (f : ℕ → ℂ) :
    (((List.range m).filter p).map f).sum = ∑ x : Fin m, if p x then f x else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    congr 1
    by_cases hp : p m <;> simp [hp]

/-! ### Semantics at a periodic lift -/

section Lift

variable {m k : ℕ} {D : Fin m → Fin k → ℂ} (P : PeriodicLift D)

/-- A periodic lift has a positive number of columns. -/
theorem cols_pos' (P : PeriodicLift D) : 0 < k := P.transpose.rows_pos

/-- Every row phase of a presentation is nonzero. -/
theorem rowPhase_ne (x : Fin m) : P.rowPhase x ≠ 0 := by
  obtain ⟨n, hn, h⟩ := P.rowPhase_torsion x; exact ne_zero_of_torsion hn h

/-- Every column phase of a presentation is nonzero. -/
theorem colPhase_ne (y : Fin k) : P.colPhase y ≠ 0 := by
  obtain ⟨n, hn, h⟩ := P.colPhase_torsion y; exact ne_zero_of_torsion hn h

/-- Every core entry of a presentation is nonzero. -/
theorem core_ne (a b : Fin P.order) : P.core a b ≠ 0 := by
  obtain ⟨n, hn, h⟩ := P.core_torsion a b; exact ne_zero_of_torsion hn h

/-- Every class of a presentation contains a row. -/
theorem exists_row (a : Fin P.order) : ∃ x, P.rowClass x = a := by
  by_contra h
  push Not at h
  have := P.row_card a
  have h0 : Fintype.card {x // P.rowClass x = a} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.1 x.2⟩
  have := P.rowSize_pos
  omega

/-- Every class of a presentation contains a column. -/
theorem exists_col (b : Fin P.order) : ∃ y, P.colClass y = b :=
  exists_row P.transpose b

/-- Proportional rows of a complex Hadamard core with torsion entries are equal. -/
theorem class_eq_of_prop {a a' : Fin P.order} (b₀ : Fin P.order)
    (h : ∀ b, P.core a b * P.core a' b₀ = P.core a' b * P.core a b₀) : a = a' := by
  by_contra hne
  have horth := P.core_orthogonal a a'
  simp only [hne, ↓reduceIte] at horth
  have hunit : ∀ b, P.core a' b * star (P.core a' b) = 1 := fun b => by
    obtain ⟨n, hn, hz⟩ := P.core_torsion a' b
    rw [mul_comm]; exact star_mul_self_of_torsion hn hz
  have key : P.core a' b₀ * ∑ b, P.core a b * star (P.core a' b) = P.core a b₀ * P.order := by
    rw [Finset.mul_sum]
    have : ∀ b, P.core a' b₀ * (P.core a b * star (P.core a' b)) = P.core a b₀ := fun b => by
      calc P.core a' b₀ * (P.core a b * star (P.core a' b))
          = (P.core a b * P.core a' b₀) * star (P.core a' b) := by ring
        _ = P.core a b₀ * (P.core a' b * star (P.core a' b)) := by rw [h b]; ring
        _ = P.core a b₀ := by rw [hunit b, mul_one]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [horth, mul_zero] at key
  have hn : (P.order : ℂ) ≠ 0 := by exact_mod_cast P.order_pos.ne'
  exact mul_ne_zero ((core_ne P) a b₀) hn key.symm

/-- **Twins at the lift**: the minors against one column vanish exactly when
the classes agree. -/
theorem minors_iff (x x' : Fin m) (j₀ : Fin k) :
    (∀ j, D x j * D x' j₀ = D x' j * D x j₀) ↔ P.rowClass x = P.rowClass x' := by
  have hfac : ∀ j, D x j * D x' j₀ - D x' j * D x j₀ =
      (P.scale * P.scale * P.rowPhase x * P.rowPhase x' * P.colPhase j * P.colPhase j₀) *
        (P.core (P.rowClass x) (P.colClass j) * P.core (P.rowClass x') (P.colClass j₀) -
          P.core (P.rowClass x') (P.colClass j) * P.core (P.rowClass x) (P.colClass j₀)) := by
    intro j; rw [P.entry, P.entry, P.entry, P.entry]; ring
  have hc : ∀ j, P.scale * P.scale * P.rowPhase x * P.rowPhase x' * P.colPhase j *
      P.colPhase j₀ ≠ 0 := fun j => by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero P.scale_ne_zero
      P.scale_ne_zero) (rowPhase_ne P x)) (rowPhase_ne P x')) (colPhase_ne P j)) (colPhase_ne P j₀)
  constructor
  · intro h
    refine (class_eq_of_prop P) (P.colClass j₀) fun b => ?_
    obtain ⟨j, rfl⟩ := (exists_col P) b
    have := hfac j
    rw [sub_eq_zero.mpr (h j)] at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left (hc j))
  · intro h j
    apply sub_eq_zero.mp
    rw [hfac j, h, sub_self, mul_zero]

variable {ds : List Iso} {L : List ℝ} (hL : List.Forall₂ Describes ds L) {e : ℕ → ℕ → NumC}
  (he : ∀ (x : Fin m) (j : Fin k), NumC.Good (envOf L) (e x j) ∧ D x j = NumC.val (envOf L) (e x j))

include hL he

/-- The Boolean test `sameB` passes exactly when the two rows lie in the same class. -/
theorem sameB_iff (x x' : Fin m) : sameB ds e k x x' = true ↔ P.rowClass x = P.rowClass x' := by
  have hk := (cols_pos' P)
  let j₀ : Fin k := ⟨0, hk⟩
  rw [sameB, Spec.decideAt_iff hL, ← (minors_iff P) x x' j₀]
  simp only [sameAtoms, List.mem_flatMap, List.mem_range]
  constructor
  · intro h j
    have hj := (holds_eqAtoms _ (NumC.good_mul _ (he x j).1 (he x' j₀).1)
      (NumC.good_mul _ (he x' j).1 (he x j₀).1)).1 fun t ht => h t ⟨j, j.isLt, ht⟩
    rw [NumC.val_mul, NumC.val_mul] at hj
    rw [(he x j).2, (he x' j₀).2, (he x' j).2, (he x j₀).2]
    exact hj
  · rintro h t ⟨j, hj, ht⟩
    have g := he x ⟨j, hj⟩
    refine (holds_eqAtoms _ (NumC.good_mul _ (he x ⟨j, hj⟩).1 (he x' j₀).1)
      (NumC.good_mul _ (he x' ⟨j, hj⟩).1 (he x j₀).1)).2 ?_ t ht
    rw [NumC.val_mul, NumC.val_mul, ← (he x ⟨j, hj⟩).2, ← (he x' j₀).2, ← (he x' ⟨j, hj⟩).2,
      ← (he x j₀).2]
    exact h ⟨j, hj⟩

/-- **Order one** on the code. -/
theorem oneClassB_iff : oneClassB ds e m k = true ↔ P.order = 1 := by
  have hm := P.rows_pos
  let x₀ : Fin m := ⟨0, hm⟩
  rw [oneClassB, List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro h
    have hall : ∀ a, a = P.rowClass x₀ := fun a => by
      obtain ⟨x, rfl⟩ := (exists_row P) a
      exact (sameB_iff P hL he x x₀).1 (h x x.isLt)
    have hc : Fintype.card (Fin P.order) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
    rw [Fintype.card_fin] at hc
    have := P.order_pos
    omega
  · intro h x hx
    refine (sameB_iff P hL he ⟨x, hx⟩ x₀).2 ?_
    exact Fin.ext (by have := (P.rowClass ⟨x, hx⟩).isLt; have := (P.rowClass x₀).isLt; omega)

/-- The class moment `W_a(n) = ∑_{x ∈ C_a} βₓⁿ` of the row shore. -/
def rowMoment (a : Fin P.order) (n : ℕ) : ℂ :=
  ∑ x, if P.rowClass x = a then P.rowPhase x ^ n else 0

omit hL he in
/-- All odd row moments vanish. -/
def OddRowMomentsVanish : Prop := ∀ a n, Odd n → rowMoment P a n = 0

/-- The class moment number is well defined, and its value is `(κ · colPhase y₀ · core(class x₀,
    class y₀))^n` times the `n`-th row moment of the lift at the class of `x₀`, where `y₀` is
    column `0`. -/
theorem classMoment_spec (x₀ : Fin m) (n : ℕ) :
    NumC.Good (envOf L) (classMoment ds e m k x₀ n) ∧
      NumC.val (envOf L) (classMoment ds e m k x₀ n) =
        (P.scale * P.colPhase ⟨0, (cols_pos' P)⟩ *
          P.core (P.rowClass x₀) (P.colClass ⟨0, (cols_pos' P)⟩)) ^ n *
          rowMoment P (P.rowClass x₀) n := by
  have hk := (cols_pos' P)
  let j₀ : Fin k := ⟨0, hk⟩
  have hgood : ∀ a ∈ ((List.range m).filter fun x => sameB ds e k x x₀).map
      (fun x => NumC.npow (e x 0) n), NumC.Good (envOf L) a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hx' := List.mem_range.mp (List.mem_filter.mp hx).1
    exact NumC.good_npow _ (he ⟨x, hx'⟩ j₀).1 n
  obtain ⟨g, v⟩ := sumC_spec (envOf L) _ hgood
  refine ⟨g, ?_⟩
  rw [classMoment, v, List.map_map, sum_filter_range, rowMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs := sameB_iff P hL he x x₀
  by_cases hc : P.rowClass x = P.rowClass x₀
  · simp only [hs.2 hc, hc, ↓reduceIte]
    simp only [Function.comp_apply, NumC.val_npow]
    rw [← (he x j₀).2, P.entry, hc, ← mul_pow]
    congr 1; ring
  · have hn : ¬ sameB ds e k x x₀ = true := fun h => hc (hs.1 h)
    simp only [hn, hc, Bool.false_eq_true, ↓reduceIte, mul_zero]

/-- **The odd-moment test on the code** (for Lemma 45.1). -/
theorem oddVanishB_iff : oddVanishB ds e m k = true ↔ OddRowMomentsVanish P := by
  have hk := (cols_pos' P)
  let j₀ : Fin k := ⟨0, hk⟩
  have hfac : ∀ a, P.scale * P.colPhase j₀ * P.core a (P.colClass j₀) ≠ 0 := fun a =>
    mul_ne_zero (mul_ne_zero P.scale_ne_zero ((colPhase_ne P) j₀)) ((core_ne P) _ _)
  rw [oddVanishB, Spec.decideAt_iff hL]
  simp only [oddMomentAtoms, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  have step : (∀ t, (∃ x₀ < m, ∃ n, (n < 2 * m ∧ n % 2 = 1) ∧ t ∈ zeroAtoms
      (classMoment ds e m k x₀ n).1) → Atom.Holds (envOf L) t) ↔
      ∀ a : Fin P.order, ∀ n, Odd n → n < 2 * m → rowMoment P a n = 0 := by
    constructor
    · intro h a n hn hn2
      obtain ⟨x₀, rfl⟩ := (exists_row P) a
      have hz := (holds_zeroAtoms_val _ (classMoment_spec P hL he x₀ n).1).1
        fun t ht => h t ⟨x₀, x₀.isLt, n, ⟨hn2, Nat.odd_iff.mp hn⟩, ht⟩
      rw [(classMoment_spec P hL he x₀ n).2] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (hfac _))
    · rintro h t ⟨x₀, hx₀, n, ⟨hn2, hn⟩, ht⟩
      refine (holds_zeroAtoms_val _ (classMoment_spec P hL he ⟨x₀, hx₀⟩ n).1).2 ?_ t ht
      rw [(classMoment_spec P hL he ⟨x₀, hx₀⟩ n).2, h _ n (Nat.odd_iff.mpr hn) hn2, mul_zero]
  rw [step]
  constructor
  · intro h a n hn
    have hsub : ∀ n, rowMoment P a n = ∑ x : {x // P.rowClass x = a}, P.rowPhase x.1 ^ n := by
      intro n
      rw [rowMoment, ← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun x => by simp) _
    rw [hsub]
    refine oddPowerSum_eq_zero (fun x : {x // P.rowClass x = a} => P.rowPhase x.1) ?_ hn
    intro n hn hlt
    rw [← hsub]
    refine h a n hn (lt_of_lt_of_le hlt ?_)
    have := Fintype.card_subtype_le (fun x : Fin m => P.rowClass x = a)
    simp only [Fintype.card_fin] at this
    omega
  · intro h a n hn _
    exact h a n hn

end Lift

end SymPlGH.Decision.Branch
