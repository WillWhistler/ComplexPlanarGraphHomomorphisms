module

public import SymPlGH.Decision.Compile.FMat
public import SymPlGH.Decision.Run.Quant

/-!
# Symbolic flat matrices

Theorem 45.2: complex coefficients, adjoints, Gram matrices,
projections, products and isometries are polynomial tests in real
coordinates. A symbolic matrix (`SM`) is a list of rows of complex polynomials
(`CP`) in the real coordinates; its value at an environment is a flat matrix
(`SM.eval`). Products, Kronecker products, adjoints, identities, sums and
scalar multiples are computed entrywise on the polynomials (`mulS`, `kronS`,
`adjS`, `idS`, `addS`, `scaleS`), and evaluation commutes with each of them
(`eval_mulS`, ...). Equality of two symbolic matrices in a box is a list of
atoms (`eqS`, `holds_eqS`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

/-- Symbolic flat matrices: rows of complex polynomials. -/
abbrev SM := List (List CP)

/-- The entry in row `i` and column `j` (zero outside the lists). -/
def getE (M : SM) (i j : ℕ) : CP := (M.getD i []).getD j (CP.int 0)

/-- The matrix with entries `f i j` in the box `r × c`. -/
def tab (r c : ℕ) (f : ℕ → ℕ → CP) : SM :=
  (List.range r).map fun i => (List.range c).map fun j => f i j

/-- The value of a symbolic matrix. -/
def SM.eval (y : ℕ → ℝ) (M : SM) : FM := fun i j => (getE M i j).eval y

/-- The sum of a list of polynomials. -/
def sumCP (l : List CP) : CP := l.foldr CP.add (CP.int 0)

/-- Product of an `r × n` and an `n × c` symbolic matrix. -/
def mulS (r n c : ℕ) (A B : SM) : SM :=
  tab r c fun i j => sumCP ((List.range n).map fun k => CP.mul (getE A i k) (getE B k j))

/-- Kronecker product. -/
def kronS (r₁ c₁ r₂ c₂ : ℕ) (A B : SM) : SM :=
  tab (r₁ * r₂) (c₁ * c₂) fun i j => CP.mul (getE A (i / r₂) (j / c₂)) (getE B (i % r₂) (j % c₂))

/-- Conjugate transpose of an `r × c` symbolic matrix. -/
def adjS (r c : ℕ) (A : SM) : SM := tab c r fun i j => CP.conj (getE A j i)

/-- The identity. -/
def idS (n : ℕ) : SM := tab n n fun i j => if i = j then CP.int 1 else CP.int 0

/-- Sum. -/
def addS (r c : ℕ) (A B : SM) : SM := tab r c fun i j => CP.add (getE A i j) (getE B i j)

/-- Scalar multiple. -/
def scaleS (r c : ℕ) (a : CP) (A : SM) : SM := tab r c fun i j => CP.mul a (getE A i j)

/-- Restriction to a box. -/
def boxS (r c : ℕ) (A : SM) : SM := tab r c fun i j => getE A i j

/-- Rename every variable `v` to `v + k`, in the box `r × c`. -/
def shiftS (r c k : ℕ) (A : SM) : SM := tab r c fun i j => CP.shift k (getE A i j)

/-- Equality in the box `r × c`, as atoms. -/
def eqS (r c : ℕ) (A B : SM) : List Atom :=
  (List.range r).flatMap fun i => (List.range c).flatMap fun j =>
    zeroAtoms (CP.sub (getE A i j) (getE B i j))

variable (y : ℕ → ℝ)

/-- The integer polynomial zero evaluates to zero. -/
@[simp] theorem eval_int_zero : (CP.int 0).eval y = 0 := by simp

/-- The entry of the symbolic table `tab r c f` at `(i, j)` is `f i j` inside the box and `0`
    outside. -/
theorem getE_tab (r c : ℕ) (f : ℕ → ℕ → CP) (i j : ℕ) :
    getE (tab r c f) i j = if i < r ∧ j < c then f i j else CP.int 0 := by
  unfold getE tab
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  by_cases hi : i < r <;> by_cases hj : j < c <;> simp [hi, hj]

/-- The symbolic table `tab r c f` evaluates to the box of the values of `f i j`. -/
theorem eval_tab (r c : ℕ) (f : ℕ → ℕ → CP) :
    SM.eval y (tab r c f) = fbox r c fun i j => (f i j).eval y := by
  funext i j
  simp only [SM.eval, getE_tab, fbox]
  split_ifs <;> simp

/-- The program `sumCP` evaluates to `(l.map fun p => p.eval y).sum`. -/
theorem eval_sumCP (l : List CP) : (sumCP l).eval y = (l.map fun p => p.eval y).sum := by
  induction l with
  | nil => simp [sumCP]
  | cons a l ih =>
    simp only [sumCP, List.foldr_cons, CP.eval_add, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- The sum of `f` over `List.range n` is the sum over `Finset.range n`. -/
theorem list_sum_range_map (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The symbolic product evaluates to the flat product of the values. -/
theorem eval_mulS (r n c : ℕ) (A B : SM) :
    SM.eval y (mulS r n c A B) = fmul r n c (SM.eval y A) (SM.eval y B) := by
  rw [mulS, eval_tab]
  funext i j
  simp only [fbox, fmul, eval_sumCP, List.map_map, Function.comp_def, CP.eval_mul,
    list_sum_range_map]
  rfl

/-- The symbolic Kronecker product evaluates to the flat Kronecker product of the values. -/
theorem eval_kronS (r₁ c₁ r₂ c₂ : ℕ) (A B : SM) :
    SM.eval y (kronS r₁ c₁ r₂ c₂ A B) = fkron r₁ c₁ r₂ c₂ (SM.eval y A) (SM.eval y B) := by
  rw [kronS, eval_tab]
  funext i j
  simp only [fbox, fkron, CP.eval_mul]
  rfl

/-- The symbolic adjoint evaluates to the flat adjoint of the value. -/
theorem eval_adjS (r c : ℕ) (A : SM) : SM.eval y (adjS r c A) = fadj r c (SM.eval y A) := by
  rw [adjS, eval_tab]
  funext i j
  simp only [fbox, fadj, CP.eval_conj]
  rfl

/-- The symbolic identity evaluates to the flat identity. -/
theorem eval_idS (n : ℕ) : SM.eval y (idS n) = fid n := by
  rw [idS, eval_tab]
  funext i j
  simp only [fbox, fid]
  by_cases h : i = j
  · subst h; by_cases hi : i < n <;> simp [hi]
  · simp [h]

/-- The symbolic sum evaluates to the box of the sum of the values. -/
theorem eval_addS (r c : ℕ) (A B : SM) :
    SM.eval y (addS r c A B) = fbox r c (SM.eval y A + SM.eval y B) := by
  rw [addS, eval_tab]
  funext i j
  simp only [fbox, CP.eval_add, Pi.add_apply]
  rfl

/-- The symbolic scalar multiple evaluates to the scalar times the box of the value. -/
theorem eval_scaleS (r c : ℕ) (a : CP) (A : SM) :
    SM.eval y (scaleS r c a A) = a.eval y • fbox r c (SM.eval y A) := by
  rw [scaleS, eval_tab]
  funext i j
  simp only [fbox, CP.eval_mul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [SM.eval]

/-- The symbolic box evaluates to the box of the value. -/
theorem eval_boxS (r c : ℕ) (A : SM) : SM.eval y (boxS r c A) = fbox r c (SM.eval y A) := by
  rw [boxS, eval_tab]; rfl

/-- The empty symbolic matrix evaluates to zero. -/
theorem eval_nil : SM.eval y [] = 0 := by
  funext i j; simp [SM.eval, getE]

/-- After prepending `L`, the shifted symbolic matrix evaluates to the box of the value of the
    original. -/
theorem eval_shiftS (r c : ℕ) (L : List ℝ) (A : SM) :
    SM.eval (prepend L y) (shiftS r c L.length A) = fbox r c (SM.eval y A) := by
  rw [shiftS, eval_tab]
  simp only [CP.eval_prepend_shift]
  rfl

/-- The atoms of the symbolic equality hold exactly when the boxes of the two values are equal. -/
theorem holds_eqS (r c : ℕ) (A B : SM) :
    (∀ a ∈ eqS r c A B, Atom.Holds y a) ↔ fbox r c (SM.eval y A) = fbox r c (SM.eval y B) := by
  simp only [eqS, List.mem_flatMap, List.mem_range]
  constructor
  · intro h
    funext i j
    simp only [fbox]
    split_ifs with hij
    · have := (holds_zeroAtoms y _).1 fun a ha => h a ⟨i, hij.1, j, hij.2, ha⟩
      rw [CP.eval_sub, sub_eq_zero] at this
      exact this
    · rfl
  · rintro h a ⟨i, hi, j, hj, ha⟩
    refine (holds_zeroAtoms y _).2 ?_ a ha
    have := congrFun (congrFun h i) j
    simp only [fbox, hi, hj, and_self, ite_true] at this
    rw [CP.eval_sub, sub_eq_zero]
    exact this

end SymPlGH.Decision.Compile
