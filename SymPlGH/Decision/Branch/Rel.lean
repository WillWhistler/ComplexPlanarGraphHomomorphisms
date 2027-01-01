module

public import SymPlGH.Decision.Branch.RelMath
public import SymPlGH.Decision.Arithmetic.Torsion
public import SymPlGH.Decision.Arithmetic.Degree

/-!
# The check of the reduction of Lemma 45.1 on codes

Lemma 45.1(c) and Theorem 16.8 (if all odd moments vanish, the two preliminary checks
and the reduction to the sorted problem: basis test, order test, the sorted matrix).

A certificate proposes a sorted code `c'` and a fraction `ν`. Its numbers
extend those of `c`: the descriptions of `c'` begin with those of `c`, and
the further numbers vanish at every index used by the entries of `c`
(`padAtoms`), so the entries `M` of `c` keep their values. The proposed
sorted matrix `B` is read through `g x α = ν B(x,α) / M(x,x)` (`gN`). One
real sentence (`relAtoms`) checks the identities of `RelFacts`: `g` is
constant on twin rows, `g g* = [twins]`, `n g* g = q`, `n ∑ₓ g = q`, the
triangle identity in the entries `M`, and the order test
`g(x,α)^N = g(0,0)^N` with `N = torsionExp (degBound c'.vars)`
(`relB`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly

/-- Fractions are codes of the language. -/
instance primcodableNumC : Primcodable NumC := Prog.numT.instPrimcodable

/-! ### Variables used by a code -/

/-- The length of the longest exponent list of a polynomial. -/
def maxLenMP (p : MPoly) : ℕ := (p.map fun m => m.2.length).foldl max 0

/-- The variables of a fraction lie below this bound. -/
def maxLenN (a : NumC) : ℕ :=
  max (max (maxLenMP a.1.1) (maxLenMP a.1.2)) (max (maxLenMP a.2.1) (maxLenMP a.2.2))

/-- The variables of the entries of a code lie below this bound. -/
def usedBound (c : SheetCode) : ℕ :=
  ((List.range c.rows).flatMap fun x => (List.range c.cols).map fun y => maxLenN (c.entry x y)).foldl
    max 0

/-- The variables beyond the descriptions of `c` and used by its entries vanish. -/
def padAtoms (c : SheetCode) : List Atom :=
  ((List.range (usedBound c)).filter fun j => decide (c.vars.length ≤ j)).map
    fun j => (MPoly.var j, zeroC)

/-! ### The check -/

/-- `∑_{i<n} f i`. -/
def sumR (n : ℕ) (f : ℕ → NumC) : NumC := sumC ((List.range n).map f)

/-- `g x α = ν B(x,α) / M(x,x)`. -/
def gN (c c' : SheetCode) (ν : NumC) (x α : ℕ) : NumC :=
  NumC.mul ν (NumC.mul (c'.entry x α) (NumC.inv (c.entry x x)))

/-- The indicator of a Boolean. -/
def indN (b : Bool) : NumC := NumC.ofInt (bif b then 1 else 0)

/-- Twin rows give proportional rows of `B`. -/
def famConst (c c' : SheetCode) : List Atom :=
  (List.range c.rows).flatMap fun x => (List.range c.rows).flatMap fun x' =>
    bif sameB c.vars c.entry c.rows x x' then (List.range c'.cols).flatMap fun α =>
      eqAtoms (NumC.mul (c'.entry x α) (c.entry x' x')) (NumC.mul (c'.entry x' α) (c.entry x x))
    else []

/-- `g g* = [twins]`. -/
def famRows (c c' : SheetCode) (ν : NumC) : List Atom :=
  (List.range c.rows).flatMap fun x => (List.range c.rows).flatMap fun x' =>
    eqAtoms (sumR c'.cols fun α => NumC.mul (gN c c' ν x α) (NumC.conj (gN c c' ν x' α)))
      (indN (sameB c.vars c.entry c.rows x x'))

/-- `n g* g = q`. -/
def famCols (c c' : SheetCode) (ν : NumC) : List Atom :=
  (List.range c'.cols).flatMap fun α => (List.range c'.cols).flatMap fun β =>
    eqAtoms (NumC.mul (NumC.ofInt c'.cols)
        (sumR c.rows fun x => NumC.mul (NumC.conj (gN c c' ν x α)) (gN c c' ν x β)))
      (NumC.ofInt (bif α == β then (c.rows : ℤ) else 0))

/-- `n ∑ₓ g = q`. -/
def famSums (c c' : SheetCode) (ν : NumC) : List Atom :=
  (List.range c'.cols).flatMap fun α =>
    eqAtoms (NumC.mul (NumC.ofInt c'.cols) (sumR c.rows fun x => gN c c' ν x α)) (NumC.ofInt c.rows)

/-- The triangle identity. -/
def famTri (c c' : SheetCode) (ν : NumC) : List Atom :=
  (List.range c.rows).flatMap fun x => (List.range c.rows).flatMap fun y =>
    (List.range c.rows).flatMap fun z =>
      eqAtoms (NumC.mul (NumC.mul (c.entry x y) (c.entry x z)) (NumC.conj (c.entry y z)))
        (NumC.mul (NumC.mul (NumC.ofInt c'.cols)
            (NumC.mul (NumC.mul (c.entry x x) (NumC.conj (c.entry x x))) (c.entry x x)))
          (sumR c'.cols fun α =>
            NumC.mul (NumC.mul (NumC.conj (gN c c' ν x α)) (gN c c' ν y α)) (gN c c' ν z α)))

/-- The order test. -/
def famTors (c c' : SheetCode) (ν : NumC) : List Atom :=
  (List.range c.rows).flatMap fun x => (List.range c'.cols).flatMap fun α =>
    eqAtoms (NumC.npow (gN c c' ν x α) (Spec.tExp c')) (NumC.npow (gN c c' ν 0 0) (Spec.tExp c'))

/-- The atoms of the check. -/
def relAtoms (c c' : SheetCode) (ν : NumC) : List Atom :=
  padAtoms c ++ famConst c c' ++ famRows c c' ν ++ famCols c c' ν ++ famSums c c' ν ++
    famTri c c' ν ++ famTors c c' ν

/-- A fraction has a nonzero denominator at the described numbers. -/
def goodB (ds : List Iso) (a : NumC) : Bool := !Spec.decideAt ds (zeroAtoms a.2)

/-- **The check of the reduction** (Lemma 45.1). -/
def relB (c c' : SheetCode) (ν : NumC) : Bool :=
  !c'.ordinary && decide (c'.rows = c.rows) && decide (c'.vars.take c.vars.length = c.vars) &&
    goodB c'.vars ν &&
    ((List.range c.rows).all fun x => (List.range c'.cols).all fun α => goodB c'.vars (c'.entry x α)) &&
    Spec.decideAt c'.vars (relAtoms c c' ν)

/-! ### Basic semantics -/

/-- If the decision of a list of atoms at the described numbers passes, there are values of the
    described numbers at which every atom holds. -/
theorem decideAt_exists {ds : List Iso} {as : List Atom} (h : Spec.decideAt ds as = true) :
    ∃ L : List ℝ, List.Forall₂ Describes ds L ∧ ∀ a ∈ as, Atom.Holds (envOf L) a := by
  rw [Spec.decideAt, ← code_conjF, decideTokens_describeTokens] at h
  obtain ⟨L, hL, hh⟩ := h
  exact ⟨L, hL, (holds_conjF as _).1 hh⟩

/-- The Boolean test `goodB` passes exactly when the described number is well defined at the values
    of the descriptions. -/
theorem goodB_iff {ds : List Iso} {L : List ℝ} (hL : List.Forall₂ Describes ds L) (a : NumC) :
    goodB ds a = true ↔ NumC.Good (envOf L) a := by
  rw [goodB, Bool.not_eq_true', ← Bool.not_eq_true, Spec.decideAt_iff hL, holds_zeroAtoms]
  rfl

/-- A sum of well-defined described numbers over `i < n` is well defined and its value is the sum
    of the values. -/
theorem sumR_spec (y : ℕ → ℝ) (n : ℕ) (f : ℕ → NumC) (h : ∀ i < n, NumC.Good y (f i)) :
    NumC.Good y (sumR n f) ∧ NumC.val y (sumR n f) = ∑ i : Fin n, NumC.val y (f i) := by
  obtain ⟨g, v⟩ := sumC_spec y ((List.range n).map f) (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact h i (List.mem_range.1 hi))
  refine ⟨g, ?_⟩
  rw [sumR, v, List.map_map]
  have := sum_filter_range n (fun _ => true) (NumC.val y ∘ f)
  simpa using this

/-- Values described by a concatenated list of descriptions split into values described by each
    part. -/
theorem forall₂_append_left {ds ds' : List Iso} {L : List ℝ}
    (h : List.Forall₂ Describes (ds ++ ds') L) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ List.Forall₂ Describes ds L₁ ∧ List.Forall₂ Describes ds' L₂ := by
  induction ds generalizing L with
  | nil => exact ⟨[], L, rfl, .nil, h⟩
  | cons d ds ih =>
    cases h with
    | cons hd tl =>
      obtain ⟨L₁, L₂, rfl, h1, h2⟩ := ih tl
      exact ⟨_ :: L₁, L₂, rfl, .cons hd h1, h2⟩

/-! ### Evaluation depends only on the variables used -/

/-- A monomial evaluates the same under two assignments that agree on the variables it mentions. -/
theorem monoEval_congr {y y' : ℕ → ℝ} (e : List ℕ) (h : ∀ i < e.length, y i = y' i) :
    MPoly.monoEval y e = MPoly.monoEval y' e := by
  induction e generalizing y y' with
  | nil => rfl
  | cons k e ih =>
    simp only [MPoly.monoEval]
    rw [h 0 (by simp), ih fun i hi => h (i + 1) (by simp; omega)]

/-- Every member of a list is at most the fold of `max` over the list. -/
alias le_foldl_max' := SymPlGH.Decision.RealTest.MPoly.mem_le_foldl_max

/-- A polynomial takes the same value at two assignments that agree on the variables it uses. -/
theorem eval_congr {y y' : ℕ → ℝ} (p : MPoly) (h : ∀ i < maxLenMP p, y i = y' i) :
    MPoly.eval y p = MPoly.eval y' p := by
  unfold MPoly.eval
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [monoEval_congr m.2 fun i hi => h i (lt_of_lt_of_le hi
    (le_foldl_max' _ 0 _ (List.mem_map.2 ⟨m, hm, rfl⟩)))]

/-- A complex polynomial pair evaluates the same under two assignments that agree on the variables
    it mentions. -/
theorem cpEval_congr {y y' : ℕ → ℝ} (p : CP) (h : ∀ i < max (maxLenMP p.1) (maxLenMP p.2), y i = y' i) :
    p.eval y = p.eval y' := by
  unfold CP.eval
  rw [eval_congr p.1 fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)),
    eval_congr p.2 fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))]

/-- A number code has the same value and the same definedness under two assignments that agree on
    the variables it mentions. -/
theorem numC_congr {y y' : ℕ → ℝ} (a : NumC) (h : ∀ i < maxLenN a, y i = y' i) :
    NumC.val y a = NumC.val y' a ∧ (NumC.Good y a ↔ NumC.Good y' a) := by
  have h1 := cpEval_congr a.1 fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))
  have h2 := cpEval_congr a.2 fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))
  exact ⟨by rw [NumC.val, NumC.val, h1, h2], by rw [NumC.Good, NumC.Good, h2]⟩

/-- The variables used by an entry of a code lie below the bound `usedBound c`. -/
theorem maxLenN_le (c : SheetCode) {x y : ℕ} (hx : x < c.rows) (hy : y < c.cols) :
    maxLenN (c.entry x y) ≤ usedBound c :=
  le_foldl_max' _ 0 _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx,
    List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩)

/-- Appending to the list of values does not change the assignment at indices inside the original
    list. -/
theorem envOf_append_lt (L L₂ : List ℝ) {i : ℕ} (hi : i < L.length) :
    envOf (L ++ L₂) i = envOf L i := by
  simp only [envOf]
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left hi]

/-- **The entries of `c` keep their values** at the numbers of `c'` when the
padding vanishes. -/
theorem entry_congr (c : SheetCode) {L L₂ : List ℝ} (hlen : L.length = c.vars.length)
    (hpad : ∀ a ∈ padAtoms c, Atom.Holds (envOf (L ++ L₂)) a) {x y : ℕ} (hx : x < c.rows)
    (hy : y < c.cols) :
    NumC.val (envOf (L ++ L₂)) (c.entry x y) = NumC.val (envOf L) (c.entry x y) ∧
      (NumC.Good (envOf (L ++ L₂)) (c.entry x y) ↔ NumC.Good (envOf L) (c.entry x y)) := by
  refine numC_congr _ fun i hi => ?_
  have hib := lt_of_lt_of_le hi (maxLenN_le c hx hy)
  by_cases hil : i < L.length
  · exact envOf_append_lt L L₂ hil
  · have hz := hpad (MPoly.var i, zeroC) (List.mem_map.2 ⟨i, List.mem_filter.2
      ⟨List.mem_range.2 hib, by simp; omega⟩, rfl⟩)
    rw [holds_zeroC, MPoly.eval_var] at hz
    rw [hz]
    simp only [envOf]
    rw [List.getD_eq_default _ _ (by omega)]

end SymPlGH.Decision.Branch
