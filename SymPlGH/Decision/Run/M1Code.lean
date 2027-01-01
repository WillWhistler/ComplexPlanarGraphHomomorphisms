module

public import SymPlGH.Decision.Run.M1Math
public import SymPlGH.Decision.Run.SpecModuli
public import SymPlGH.Decision.Run.Quant
public import SymPlGH.Util.SharedFacts

/-!
# The class data of a specialized code

See Lemmas 18.4, 45.3 and 17.29. On a sheet code
with the moduli of its entries (`DenotesM`), the data of the class tests are computed exactly:

* `propB`: proportionality of two rows, by minors;
* `repN`: the least proportional row, `rowRep` of `Lift/Tests`;
* `levN`: the level `∑_y ρ_{xy}²` as a fraction;
* `phN`: the phase `A x 0 ρ_{m 0} / (A m 0 ρ_{x 0})` of Section 20;
* `profN n x x''`: the profile coefficient of `x` at residue `n` and at the
  level of `x''`.

`Table c L A` says that the entries of the code are the values of `A` at the
described numbers `L`; under it each computed object has its value
(`propB_iff`, `repN_eq`, `val_levN`, `val_phN`, `val_profN`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure

namespace M1

/-! ### Computed data -/

/-- The fraction `0`. -/
def zeroN : NumC := (CP.int 0, CP.int 1)

/-- The fraction `a / b` of a pair of naturals. -/
def ofPair (p : ℕ × ℕ) : NumC := (CP.int p.1, CP.int p.2)

/-- The sum of a list of fractions. -/
def sumN (l : List NumC) : NumC := l.foldl NumC.add zeroN

/-- Row `x` of a code. -/
def rowN (c : SheetCode) (x : ℕ) : List NumC := (List.range c.cols).map (c.entry x)

/-- Proportionality of two rows, by minors. -/
def propB (c : SheetCode) (x x' : ℕ) : Bool :=
  Spec.decideAt c.vars (minorAtoms (rowN c x) (rowN c x'))

/-- The least row proportional to `x`. -/
def repN (c : SheetCode) (x : ℕ) : ℕ := ((List.range c.rows).find? (propB c x)).getD x

/-- The level of row `x`. -/
def levN (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ) : NumC :=
  sumN ((List.range c.cols).map fun y => NumC.npow (ofPair (modAt m x y)) 2)

/-- The phase of row `x`. -/
def phN (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ) : NumC :=
  NumC.mul (NumC.mul (c.entry x 0) (ofPair (modAt m (repN c x) 0)))
    (NumC.inv (NumC.mul (c.entry (repN c x) 0) (ofPair (modAt m x 0))))

/-- Equality of two fractions at the described numbers. -/
def isE (c : SheetCode) (a b : NumC) : Bool := Spec.decideAt c.vars (eqAtoms a b)

/-- The profile coefficient of `x` at residue `n` and at the level of `x''`. -/
def profN (c : SheetCode) (m : List (List (ℕ × ℕ))) (n x x'' : ℕ) : NumC :=
  sumN ((List.range c.rows).map fun x' =>
    if propB c x' x && isE c (levN c m x') (levN c m x'') then NumC.npow (phN c m x') n else zeroN)

/-! ### Conditionals -/

/-- An `if` with a true condition is its first branch. -/
alias iteT := SymPlGH.Shared.ite_of

/-- An `if` with a false condition is its second branch. -/
alias iteF := SymPlGH.Shared.ite_of_not

/-- A dependent `if` with a true condition is its first branch. -/
theorem dite_t {α : Sort*} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬ p → α) :
    (if h' : p then a h' else b h') = a h := by
  simp [h]

/-! ### Values -/

section Values

variable (y : ℕ → ℝ)

/-- The described zero has value zero. -/
@[simp] theorem val_zeroN : NumC.val y zeroN = 0 := by simp [zeroN, NumC.val]

/-- The described zero is well defined. -/
theorem good_zeroN : NumC.Good y zeroN := by simp [NumC.Good, zeroN]

/-- The described rational of a pair `(a, b)` has value `a / b`. -/
theorem val_ofPair (p : ℕ × ℕ) : NumC.val y (ofPair p) = (p.1 : ℂ) / p.2 := by
  simp [ofPair, NumC.val]

/-- The described rational of a pair with positive denominator is well defined. -/
theorem good_ofPair {p : ℕ × ℕ} (h : 0 < p.2) : NumC.Good y (ofPair p) := by
  simp [NumC.Good, ofPair]; omega

/-- A sum of well-defined described numbers is well defined with the sum of the values. -/
theorem sumN_spec (l : List NumC) (h : ∀ a ∈ l, NumC.Good y a) :
    NumC.Good y (sumN l) ∧ NumC.val y (sumN l) = (l.map (NumC.val y)).sum := by
  have key : ∀ (l : List NumC) (acc : NumC), NumC.Good y acc → (∀ a ∈ l, NumC.Good y a) →
      NumC.Good y (l.foldl NumC.add acc) ∧
        NumC.val y (l.foldl NumC.add acc) = NumC.val y acc + (l.map (NumC.val y)).sum := by
    intro l
    induction l with
    | nil => intro acc g _; simp [g]
    | cons a l ih =>
      intro acc g h
      rw [List.foldl_cons]
      obtain ⟨g', v'⟩ := ih (NumC.add acc a) (NumC.good_add y g (h a (by simp)))
        fun b hb => h b (by simp [hb])
      refine ⟨g', ?_⟩
      rw [v', NumC.val_add y g (h a (by simp)), List.map_cons, List.sum_cons, add_assoc]
  obtain ⟨g, v⟩ := key l zeroN (good_zeroN y) h
  exact ⟨g, by rw [sumN, v, val_zeroN, zero_add]⟩

/-- The sum of `g` over `List.range n` is the sum over `Finset.range n`. -/
theorem list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range g n,
      Finset.sum_range_succ]
    simp

/-- A sum of well-defined described numbers over `i < n` is well defined with the sum of the
    values. -/
theorem sumN_range (n : ℕ) (f : ℕ → NumC) (h : ∀ i < n, NumC.Good y (f i)) :
    NumC.Good y (sumN ((List.range n).map f)) ∧
      NumC.val y (sumN ((List.range n).map f)) = ∑ i : Fin n, NumC.val y (f i) := by
  obtain ⟨g, v⟩ := sumN_spec y _ (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact h i (List.mem_range.1 hi))
  refine ⟨g, ?_⟩
  rw [v, List.map_map, Fin.sum_univ_eq_sum_range (fun i => NumC.val y (f i))]
  exact list_sum_range _ _

end Values

/-! ### Semantics -/

/-- The entries of the code are the values of `A` at the described numbers `L`. -/
def Table (c : SheetCode) (L : List ℝ) (A : Fin c.rows → Fin c.cols → ℂ) : Prop :=
  ∀ (x : Fin c.rows) (y : Fin c.cols),
    NumC.Good (envOf L) (c.entry x y) ∧ A x y = NumC.val (envOf L) (c.entry x y)

/-- The moduli of the entries. -/
def Moduli (c : SheetCode) (m : List (List (ℕ × ℕ))) (A : Fin c.rows → Fin c.cols → ℂ) : Prop :=
  ∀ (x : Fin c.rows) (y : Fin c.cols), 0 < (modAt m x y).1 ∧ 0 < (modAt m x y).2 ∧
    ‖A x y‖ = ((modAt m x y).1 : ℝ) / (modAt m x y).2

/-- If `k` is the least number satisfying `p`, searching `range n` for `k < n` finds `k`. -/
theorem find?_range_eq (p : ℕ → Bool) (k : ℕ) (hk : p k = true) (hmin : ∀ j < k, p j = false) :
    ∀ n, k < n → (List.range n).find? p = some k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [find?_range_eq p k hk hmin n h']; rfl
    · rw [List.find?_eq_none.2 (fun j hj => by rw [hmin j (List.mem_range.1 hj)]; simp)]
      simp [hk]

section Sem

variable {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
  {A : Fin c.rows → Fin c.cols → ℂ}
  (hL : List.Forall₂ Describes c.vars L) (hT : Table c L A) (hM : Moduli c m A)
  (hz : ∀ x y, A x y ≠ 0) (hc : 0 < c.cols)

include hL in
/-- The equality test of two well-defined described numbers passes exactly when their values are
    equal. -/
theorem isE_iff {a b : NumC} (ga : NumC.Good (envOf L) a) (gb : NumC.Good (envOf L) b) :
    isE c a b = true ↔ NumC.val (envOf L) a = NumC.val (envOf L) b := by
  rw [isE, Spec.decideAt_iff hL, holds_eqAtoms _ ga gb]

/-- The row list of a code has its entries. -/
theorem rowN_getD (x : Fin c.rows) {i : ℕ} (hi : i < c.cols) :
    (rowN c x).getD i (CP.int 0, CP.int 1) = c.entry x i := by
  simp [rowN, List.getD_eq_getElem?_getD, hi]

include hL hT hz hc in
/-- **Proportionality by minors** on the code. -/
theorem propB_iff (x x' : Fin c.rows) : propB c x x' = true ↔ RowsProportional A x x' := by
  have hu : ∀ (x : Fin c.rows), ∀ a ∈ rowN c x, NumC.Good (envOf L) a := by
    intro x a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact (hT x ⟨i, List.mem_range.1 hi⟩).1
  rw [propB, Spec.decideAt_iff hL, holds_minorAtoms _ _ _ (hu x) (hu x') (by simp [rowN]),
    rowsProportional_iff_minors A x x' ⟨⟨0, hc⟩, hz _ _⟩ ⟨⟨0, hc⟩, hz _ _⟩]
  have hlen : (rowN c x).length = c.cols := by simp [rowN]
  rw [hlen]
  constructor
  · intro h y y'
    have := h y y.isLt y' y'.isLt
    rw [rowN_getD x y.isLt, rowN_getD x' y'.isLt, rowN_getD x y'.isLt,
      rowN_getD x' y.isLt] at this
    rw [(hT x y).2, (hT x' y').2, (hT x y').2, (hT x' y).2]
    exact this
  · intro h i hi j hj
    rw [rowN_getD x hi, rowN_getD x' hj, rowN_getD x hj, rowN_getD x' hi]
    have := h ⟨i, hi⟩ ⟨j, hj⟩
    rw [(hT x _).2, (hT x' _).2, (hT x _).2, (hT x' _).2] at this
    exact this

include hL hT hz hc in
/-- The computed representative is `rowRep`. -/
theorem repN_eq (x : Fin c.rows) : repN c x = rowRep A x := by
  classical
  have hp : ∀ x' : Fin c.rows, propB c x x' = true ↔ RowsProportional A x x' := propB_iff hL hT hz hc x
  have key := find?_range_eq (propB c x) (rowRep A x) ((hp _).2 (rowsProportional_rowRep A x))
    (fun j hj => by
      have hjr : j < c.rows := lt_trans hj (rowRep A x).isLt
      by_contra hb
      have hprop := (hp ⟨j, hjr⟩).1 (by simpa using hb)
      have hle : rowRep A x ≤ ⟨j, hjr⟩ := by
        unfold rowRep
        exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hprop⟩)
      exact absurd hj (not_lt.2 hle))
    c.rows (rowRep A x).isLt
  rw [repN, key]; rfl

/-- The real moduli. -/
noncomputable def rho (m : List (List (ℕ × ℕ))) (x y : ℕ) : ℝ := ((modAt m x y).1 : ℝ) / (modAt m x y).2

include hM in
/-- The norm of every entry of the table is its listed modulus. -/
theorem norm_eq_rho (x : Fin c.rows) (y : Fin c.cols) : ‖A x y‖ = rho m x y := (hM x y).2.2

include hM in
/-- The described level of row `x` is well defined with the row level as value. -/
theorem levN_spec (x : Fin c.rows) :
    NumC.Good (envOf L) (levN c m x) ∧ NumC.val (envOf L) (levN c m x) = (rowLevel A x : ℂ) := by
  obtain ⟨g, v⟩ := sumN_range (envOf L) c.cols (fun y => NumC.npow (ofPair (modAt m x y)) 2)
    (fun y hy => NumC.good_npow _ (good_ofPair _ (hM x ⟨y, hy⟩).2.1) _)
  refine ⟨g, ?_⟩
  rw [levN, v, M1.rowLevel_eq_moduli A (fun x y => rho m x y) (norm_eq_rho hM)]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [NumC.val_npow, val_ofPair, rho]
  push_cast; rfl

include hL hT hM hz hc in
/-- The described phase of row `x` is well defined with the row phase as value. -/
theorem phN_spec (x : Fin c.rows) :
    NumC.Good (envOf L) (phN c m x) ∧ NumC.val (envOf L) (phN c m x) = rowPhase A x := by
  set y := envOf L
  have hr := repN_eq hL hT hz hc x
  set r := rowRep A x
  have h0 : 0 < c.cols := hc
  let y0 : Fin c.cols := ⟨0, hc⟩
  have e1 := (hT x y0)
  have e2 := (hT r y0)
  have hp1 := hM x y0
  have hp2 := hM r y0
  have gpair1 : NumC.Good y (ofPair (modAt m r 0)) := good_ofPair _ hp2.2.1
  have gpair2 : NumC.Good y (ofPair (modAt m x 0)) := good_ofPair _ hp1.2.1
  have vden : NumC.val y (NumC.mul (c.entry r 0) (ofPair (modAt m x 0))) ≠ 0 := by
    rw [NumC.val_mul, val_ofPair]
    refine mul_ne_zero ?_ ?_
    · have := hz r y0; rw [e2.2] at this; exact this
    · have h1 : ((modAt m x 0).1 : ℂ) ≠ 0 := by exact_mod_cast hp1.1.ne'
      have h2 : ((modAt m x 0).2 : ℂ) ≠ 0 := by exact_mod_cast hp1.2.1.ne'
      exact div_ne_zero h1 h2
  unfold phN
  rw [hr]
  refine ⟨NumC.good_mul y (NumC.good_mul y e1.1 gpair1) (NumC.good_inv y vden), ?_⟩
  rw [M1.rowPhase_eq_moduli A (fun x y => rho m x y) (norm_eq_rho hM) hz y0 x]
  rw [NumC.val_mul, NumC.val_mul, NumC.val_inv, NumC.val_mul, val_ofPair, val_ofPair, ← e1.2,
    ← e2.2]
  simp only [rho]
  push_cast
  ring

include hL hM in
/-- The equality test of two described levels passes exactly when the row levels are equal. -/
theorem levEq_iff (x x' : Fin c.rows) :
    isE c (levN c m x) (levN c m x') = true ↔ rowLevel A x = rowLevel A x' := by
  rw [isE_iff hL (levN_spec hM x).1 (levN_spec hM x').1, (levN_spec hM x).2, (levN_spec hM x').2]
  exact_mod_cast Iff.rfl

include hL hT hM hz hc in
/-- **The computed profile coefficients.** -/
theorem profN_spec (n : ℕ) (x x'' : Fin c.rows) :
    NumC.Good (envOf L) (profN c m n x x'') ∧
      NumC.val (envOf L) (profN c m n x x'') = rowProfile A x n (rowLevel A x'') := by
  classical
  obtain ⟨g, v⟩ := sumN_range (envOf L) c.rows (fun x' =>
      if propB c x' x && isE c (levN c m x') (levN c m x'') then NumC.npow (phN c m x') n
        else zeroN) (fun x' hx' => by
    split_ifs
    · exact NumC.good_npow _ (phN_spec hL hT hM hz hc ⟨x', hx'⟩).1 _
    · exact good_zeroN _)
  refine ⟨g, ?_⟩
  rw [profN, v, rowProfile]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hb : (propB c x' x && isE c (levN c m x') (levN c m x'')) = true ↔
      RowsProportional A x' x ∧ rowLevel A x' = rowLevel A x'' := by
    rw [Bool.and_eq_true, propB_iff hL hT hz hc, levEq_iff hL hM]
  by_cases h : RowsProportional A x' x ∧ rowLevel A x' = rowLevel A x''
  · simp [hb.2 h, h, (phN_spec hL hT hM hz hc x').2]
  · have hb' : ¬ ((propB c x' x && isE c (levN c m x') (levN c m x'')) = true) :=
      fun h' => h (hb.1 h')
    simp only [hb', h, ↓reduceIte]
    simp

end Sem

end M1

end SymPlGH.Decision.Run
