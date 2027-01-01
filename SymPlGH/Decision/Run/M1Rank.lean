module

public import SymPlGH.Decision.Run.M1Law

/-!
# The rank test decided on a code

Section 40, Stage 2: equal numbers of row and column classes are required,
and `K` square invertible. The numbers of classes are counted from the
computed representatives (`countN`); the rank equals the number of row
classes exactly when no nonzero combination of the representative rows
vanishes (`M1.rank_eq_count_iff`), an existential sentence over the described
numbers with one complex unknown per row (`depB`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure

namespace M1

/-- The number of row classes. -/
def countN (c : SheetCode) : ℕ := ((List.range c.rows).filter fun x => decide (repN c x = x)).length

/-- `∑_j |u_j|²` over the first `k` complex unknowns. -/
def nzPoly (k : ℕ) : MPoly := (List.range k).flatMap fun j => (CP.mul (CP.var j) (CP.conj (CP.var j))).1

/-- The atoms: unknowns off the representatives vanish, the combination of
the rows vanishes, and the unknowns do not all vanish. -/
def rankAtoms (c : SheetCode) : List Atom :=
  ((List.range c.rows).flatMap fun x => if repN c x = x then [] else zeroAtoms (CP.var x)) ++
    ((List.range c.cols).flatMap fun y => zeroAtoms (sumN ((List.range c.rows).map fun x =>
      NumC.mul (NumC.var x) (NumC.shift (2 * c.rows) (c.entry x y)))).1) ++
    [(nzPoly c.rows, neC)]

/-- A nonzero vanishing combination of representative rows exists. -/
def depB (c : SheetCode) : Bool := decideTokens (describeTokens c.vars (exC c.rows (rankAtoms c)).code)

/-- The length of a filtered range is the number of elements of `Fin n` passing the filter. -/
theorem length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter fun x : Fin n => p x = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun x => if p x = true then 1 else 0),
    ← list_sum_range]
  generalize List.range n = l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.filter_cons]; split_ifs with h <;> simp [ih, h]; omega

/-- Evaluating a polynomial list given by a `flatMap` is the sum of the evaluations. -/
theorem eval_flatMap (y : ℕ → ℝ) (l : List ℕ) (f : ℕ → MPoly) :
    MPoly.eval y (l.flatMap f) = (l.map fun j => MPoly.eval y (f j)).sum := by
  induction l with
  | nil => simp [MPoly.eval]
  | cons a l ih => simp [List.flatMap_cons, MPoly.eval, List.map_append, List.sum_append] at ih ⊢; rw [ih]

/-- The nonzero test polynomial evaluates to the sum of the squared norms of the unknowns. -/
theorem eval_nzPoly (y : ℕ → ℝ) (k : ℕ) :
    MPoly.eval y (nzPoly k) = ∑ j ∈ Finset.range k, Complex.normSq (CP.unknown y j) := by
  rw [nzPoly, eval_flatMap, list_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := CP.eval_mul y (CP.var j) (CP.conj (CP.var j))
  rw [CP.eval_conj, CP.eval_var, Complex.mul_conj] at this
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)

section Sem

variable {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
  {A : Fin c.rows → Fin c.cols → ℂ}
  (hL : List.Forall₂ Describes c.vars L) (hT : Table c L A)
  (hz : ∀ x y, A x y ≠ 0) (hc : 0 < c.cols)

include hL hT hz hc in
/-- The computed class count is the number of row classes of the table. -/
theorem countN_eq : countN c = rowClassCount A := by
  classical
  rw [countN, length_filter_range]
  unfold rowClassCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
  rw [show (repN c x = x ↔ rowRep A x = x) from by rw [repN_eq hL hT hz hc x, Fin.val_inj]]
  constructor
  · intro h; exact ⟨x, h⟩
  · rintro ⟨y, rfl⟩
    exact rowRep_eq_of_proportional (rowsProportional_symm (rowsProportional_rowRep A y))

include hL hT hz hc in
/-- **The dependence sentence.** -/
theorem depB_iff : depB c = true ↔ ∃ u : Fin c.rows → ℂ, (∀ x, rowRep A x ≠ x → u x = 0) ∧
    (∀ y, ∑ x, u x * A x y = 0) ∧ u ≠ 0 := by
  classical
  rw [depB, decideTokens_describeTokens]
  have huniq : ∀ L', List.Forall₂ Describes c.vars L' → L' = L := fun L' h =>
    forall₂_describes_unique h hL
  have hrep : ∀ x : Fin c.rows, (repN c x = x ↔ rowRep A x = x) := fun x => by
    rw [repN_eq hL hT hz hc x, Fin.val_inj]
  -- semantics of the atoms at the unknowns `u`
  have sem : ∀ Lu : List ℝ, Lu.length = 2 * c.rows →
      ((∀ a ∈ rankAtoms c, Atom.Holds (prepend Lu (envOf L)) a) ↔
        (∀ x : Fin c.rows, rowRep A x ≠ x → CP.unknown (prepend Lu (envOf L)) x = 0) ∧
        (∀ y : Fin c.cols, ∑ x : Fin c.rows,
          CP.unknown (prepend Lu (envOf L)) x * A x y = 0) ∧
        ∑ j ∈ Finset.range c.rows, Complex.normSq (CP.unknown (prepend Lu (envOf L)) j) ≠ 0) := by
    intro Lu hLu
    set e := prepend Lu (envOf L)
    have gsum : ∀ y : Fin c.cols, NumC.Good e (sumN ((List.range c.rows).map fun x =>
        NumC.mul (NumC.var x) (NumC.shift (2 * c.rows) (c.entry x y)))) ∧
        NumC.val e (sumN ((List.range c.rows).map fun x =>
          NumC.mul (NumC.var x) (NumC.shift (2 * c.rows) (c.entry x y)))) =
          ∑ x : Fin c.rows, CP.unknown e x * A x y := by
      intro y
      obtain ⟨g, v⟩ := sumN_range e c.rows (fun x =>
        NumC.mul (NumC.var x) (NumC.shift (2 * c.rows) (c.entry x y))) (fun x hx => by
          refine NumC.good_mul e (NumC.good_var e x) ?_
          rw [← hLu, NumC.good_shift]
          exact (hT ⟨x, hx⟩ y).1)
      refine ⟨g, ?_⟩
      rw [v]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [NumC.val_mul, NumC.val_var, ← hLu, NumC.val_shift, ← (hT x y).2]
    simp only [rankAtoms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton]
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun y => ?_, ?_⟩
      · have hx' : ¬ repN c x = x := fun h' => hx ((hrep x).1 h')
        have := (holds_zeroAtoms e (CP.var x)).1 fun a ha => h a (Or.inl (Or.inl ⟨x, x.isLt, by
          rw [iteF hx']; exact ha⟩))
        rwa [CP.eval_var] at this
      · rw [← (gsum y).2]
        exact (holds_zeroAtoms_val e (gsum y).1).1 fun a ha => h a (Or.inl (Or.inr ⟨y, y.isLt, ha⟩))
      · have := h _ (Or.inr rfl)
        rwa [holds_neC, eval_nzPoly] at this
    · rintro ⟨h1, h2, h3⟩ a ha
      rcases ha with (⟨x, hx, ha⟩ | ⟨y, hy, ha⟩) | rfl
      · by_cases hr : repN c x = x
        · rw [iteT hr] at ha; simp at ha
        · rw [iteF hr] at ha
          refine (holds_zeroAtoms e (CP.var x)).2 ?_ a ha
          rw [CP.eval_var]
          exact h1 ⟨x, hx⟩ fun h' => hr ((hrep ⟨x, hx⟩).2 h')
      · refine (holds_zeroAtoms_val e (gsum ⟨y, hy⟩).1).2 ?_ a ha
        rw [(gsum ⟨y, hy⟩).2]
        exact h2 ⟨y, hy⟩
      · rw [holds_neC, eval_nzPoly]; exact h3
  have nz : ∀ u : Fin c.rows → ℂ, (∑ j ∈ Finset.range c.rows, Complex.normSq
      (if h : j < c.rows then u ⟨j, h⟩ else 0) ≠ 0) ↔ u ≠ 0 := by
    intro u
    rw [← Fin.sum_univ_eq_sum_range (fun j => Complex.normSq (if h : j < c.rows then u ⟨j, h⟩ else 0))]
    simp only [Fin.is_lt, dite_true, Fin.eta]
    rw [Ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
    simp only [Finset.mem_univ, true_implies, Complex.normSq_eq_zero]
    constructor
    · intro h h0; exact h fun x => by rw [h0]; rfl
    · intro h h0; exact h (funext h0)
  constructor
  · rintro ⟨L', hL', hφ⟩
    rw [huniq L' hL', holds_exC] at hφ
    obtain ⟨Lu, hLu, hat⟩ := hφ
    obtain ⟨h1, h2, h3⟩ := (sem Lu hLu).1 hat
    refine ⟨fun x => CP.unknown (prepend Lu (envOf L)) x, h1, h2, ?_⟩
    rw [← nz]
    convert h3 using 2 with j hj
    rw [dite_t (Finset.mem_range.1 hj)]
  · rintro ⟨u, h1, h2, h3⟩
    obtain ⟨Lu, hLu, hval⟩ := exists_reals u
    refine ⟨L, hL, ?_⟩
    rw [holds_exC]
    refine ⟨Lu, hLu, (sem Lu hLu).2 ⟨fun x hx => by rw [hval]; exact h1 x hx, fun y => by
      simp only [hval]; exact h2 y, ?_⟩⟩
    rw [← nz] at h3
    convert h3 using 2 with j hj
    rw [dite_t (Finset.mem_range.1 hj)]
    exact congrArg Complex.normSq (hval (envOf L) ⟨j, Finset.mem_range.1 hj⟩)

include hL hT hz hc in
/-- **The rank condition decided.** -/
theorem depB_false_iff : depB c = false ↔ (Matrix.of A).rank = rowClassCount A := by
  rw [M1.rank_eq_count_iff, ← Bool.not_eq_true, depB_iff hL hT hz hc]
  constructor
  · intro h u hu hsum
    by_contra hne
    exact h ⟨u, fun x hx => by by_contra h'; exact hx (hu x h'), hsum, hne⟩
  · rintro h ⟨u, h1, h2, h3⟩
    exact h3 (h u (fun x hx => by by_contra h'; exact hx (h1 x h')) h2)

end Sem

end M1

end SymPlGH.Decision.Run
