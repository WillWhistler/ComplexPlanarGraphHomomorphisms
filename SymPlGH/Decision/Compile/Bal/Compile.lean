module

public import SymPlGH.Decision.Compile.Bal.CompileWords
public import SymPlGH.Decision.Compile.Bal.Extra

/-!
# The compiled sentence of a shape over a reference

Theorem 45.2: for each remaining shape it is asked whether the matrix data exist, including all
final zero tests in that question. This is a finite real sentence over algebraic constants.
`compile s` quantifies the real and imaginary parts of all entries of the matrices of the list (entry
`(i, j)` of matrix `k` is the complex unknown `Nat.pair k (Nat.pair i j)`, `Shape.mvar`), fixes the
constant matrices by their fractions in the described numbers, and states the map tests and every
listed check of Lemma 43.2 over the reference, and every further identity (`Shape.checksF`). In a
model of the shape at flat matrices `A` the checks hold exactly when the listed checks hold in the
model, for data read from the shape (`WData.Matches`), the checks hold exactly when the listed checks
hold for the data (`Model.checks_iff`): passing data in some model give a success of the sentence
(`Shape.compile_of_listed`), and a success gives flat matrices whose matching data pass the listed
checks in every model of the shape at them (`Shape.listed_of_compile`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile

/-- Every member of a list of naturals is at most the maximum of the list. -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- `p ≠ 0` for a complex polynomial, as one atom on its squared norm. -/
def neAtom (p : CP) : Atom := (MPoly.add (MPoly.mul p.1 p.1) (MPoly.mul p.2 p.2), neC)

/-- The atom `neAtom p` holds exactly when `p` does not vanish. -/
theorem holds_neAtom (y : ℕ → ℝ) (p : CP) : Atom.Holds y (neAtom p) ↔ p.eval y ≠ 0 := by
  rw [neAtom, holds_neC, MPoly.eval_add, MPoly.eval_mul, MPoly.eval_mul, Ne, Ne]
  constructor
  · intro h h0
    apply h
    have h₁ : MPoly.eval y p.1 = 0 := congrArg Complex.re h0
    have h₂ : MPoly.eval y p.2 = 0 := congrArg Complex.im h0
    rw [h₁, h₂]; ring
  · intro h h0
    apply h
    have h₁ : MPoly.eval y p.1 = 0 := by nlinarith [sq_nonneg (MPoly.eval y p.1), sq_nonneg (MPoly.eval y p.2)]
    have h₂ : MPoly.eval y p.2 = 0 := by nlinarith [sq_nonneg (MPoly.eval y p.1), sq_nonneg (MPoly.eval y p.2)]
    exact Complex.ext h₁ h₂

namespace Shape

variable (s : Shape)

/-- The unknown matrix `k` of the list. -/
def mvar (k : ℕ) : SM := tab (s.rows k) (s.cols k) fun i j => CP.var (Nat.pair k (Nat.pair i j))

/-- The number of complex unknowns. -/
def nU : ℕ := ((List.range s.mats.length).flatMap fun k => (List.range (s.rows k)).flatMap fun i =>
  (List.range (s.cols k)).map fun j => Nat.pair k (Nat.pair i j) + 1).foldr max 0

/-- A matrix index past the stored matrices has zero rows. -/
theorem rows_eq_zero {k : ℕ} (hk : ¬ k < s.mats.length) : s.rows k = 0 := by
  rw [rows, List.getD_eq_default _ _ (by omega : s.mats.length ≤ k)]

/-- The code of an entry position of matrix `k` within its box is below the number of unknowns. -/
theorem pair_lt_nU {k i j : ℕ} (hi : i < s.rows k) (hj : j < s.cols k) :
    Nat.pair k (Nat.pair i j) < s.nU := by
  have hk : k < s.mats.length := by
    by_contra h; rw [s.rows_eq_zero h] at hi; omega
  refine Nat.lt_of_succ_le (le_foldr_max ?_)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, hk, i, hi, j, hj, rfl⟩

/-- The constant entries of matrix `k`. -/
def litOf (k : ℕ) : Option (List (List NumC)) := (s.mats.getD k (0, 0, none)).2.2

/-- Entry `(i, j)` of a constant matrix. -/
def lnum (lit : List (List NumC)) (i j : ℕ) : NumC := (lit.getD i []).getD j (CP.int 0, CP.int 1)

/-- The atoms fixing entry `(i, j)` of matrix `k` to a fraction: `x · den = num`, `den ≠ 0`. -/
def litAtoms (k i j : ℕ) (a : NumC) : List Atom :=
  zeroAtoms (CP.sub (CP.mul (CP.var (Nat.pair k (Nat.pair i j))) (CP.shift (2 * s.nU) a.2))
    (CP.shift (2 * s.nU) a.1)) ++ [neAtom (CP.shift (2 * s.nU) a.2)]

/-- The formulas of the constant matrices. -/
def litF : List RFormula :=
  (List.range s.mats.length).flatMap fun k => match s.litOf k with
    | none => []
    | some lit => [conjF ((List.range (s.rows k)).flatMap fun i => (List.range (s.cols k)).flatMap
        fun j => s.litAtoms k i j (lnum lit i j))]

/-- **The listed constants** have their values at the described numbers `L`. -/
def Lits (L : List ℝ) (A : ℕ → FM) : Prop :=
  ∀ k lit, s.litOf k = some lit → ∀ i < s.rows k, ∀ j < s.cols k,
    NumC.Good (envOf L) (lnum lit i j) ∧ A k i j = NumC.val (envOf L) (lnum lit i j)

/-- The formulas of all checks for the symbolic matrices `Ms`. -/
def checksF (Ms : ℕ → SM) : List RFormula :=
  s.slotsF Ms ++ s.unitF Ms ++ s.isoF Ms ++ s.pairsF Ms ++ s.adjsF Ms ++ s.remF Ms ++ s.rangeF Ms ++
    s.pfxF Ms ++ s.slideF Ms ++ s.passF Ms ++ s.catSlideF Ms ++ s.ctxF Ms ++ s.extraF Ms

/-- **The compiled sentence of a shape** (Theorem 45.2). -/
def compile : RFormula := exN (2 * s.nU) (andF (s.litF ++ s.checksF s.mvar))

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- **In a model the checks are the listed checks** (Lemma 43.2). -/
theorem checks_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hD : Dt.Matches) :
    (∀ φ ∈ s.checksF Ms, φ.Holds y) ↔ M.ListedChecksAt Dt ∧ s.Extra A := by
  simp only [Shape.checksF, List.mem_append, or_imp, forall_and]
  rw [← M.slotsRead_iff hM, ← s.extra_iff hM]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩, h₁₁⟩, h₁₂⟩
    exact ⟨⟨h₀, (M.unitary_iff hM hD).2 h₁, (M.isometric_iff hM hD).2 h₂, (M.pairs_iff hM h₀ hD).2 h₃,
      (M.adjoints_iff hM h₀ hD).2 h₄, (M.remainder_iff hM h₀ hD).2 h₅, (M.range_iff hM h₀ hD).2 h₆,
      (M.pfx_iff hM h₀ hD).2 h₇, (M.slides_iff hM hD).2 h₈, (M.passages_iff hM h₀ hD).2 h₉,
      (M.catSlides_iff hM h₀ hD).2 h₁₀, (M.contexts_iff hM h₀ hD).2 h₁₁⟩, h₁₂⟩
  · rintro ⟨h, h₁₂⟩
    have h₀ := h.slots
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀, (M.unitary_iff hM hD).1 h.unitary⟩, (M.isometric_iff hM hD).1 h.isometric⟩,
      (M.pairs_iff hM h₀ hD).1 h.pairs⟩, (M.adjoints_iff hM h₀ hD).1 h.adjoints⟩,
      (M.remainder_iff hM h₀ hD).1 h.remainder⟩, (M.range_iff hM h₀ hD).1 h.range⟩,
      (M.pfx_iff hM h₀ hD).1 h.pfx⟩, (M.slides_iff hM hD).1 h.slides⟩,
      (M.passages_iff hM h₀ hD).1 h.passages⟩, (M.catSlides_iff hM h₀ hD).1 h.catSlides⟩,
      (M.contexts_iff hM h₀ hD).1 h.contexts⟩, h₁₂⟩

end Model

namespace Shape

variable {s : Shape}

/-- The symbolic matrix variable `mvar k` evaluates to the box of the unknown entries of matrix
    `k`. -/
theorem eval_mvar (y : ℕ → ℝ) (k : ℕ) :
    SM.eval y (s.mvar k) = fbox (s.rows k) (s.cols k) fun i j => CP.unknown y (Nat.pair k (Nat.pair i j)) := by
  rw [mvar, eval_tab]; simp only [CP.eval_var]

/-- The literal formulas hold at an assignment exactly when the matrix variables take the literal
    values. -/
theorem lits_iff (L Lu : List ℝ) (hlen : Lu.length = 2 * s.nU) :
    (∀ φ ∈ s.litF, φ.Holds (prepend Lu (envOf L))) ↔
      s.Lits L (fun k => SM.eval (prepend Lu (envOf L)) (s.mvar k)) := by
  have hsh : ∀ p : CP, CP.eval (prepend Lu (envOf L)) (CP.shift (2 * s.nU) p) = CP.eval (envOf L) p := by
    intro p; rw [← hlen]; exact CP.eval_prepend_shift Lu (envOf L) p
  have key : ∀ k lit, ∀ i < s.rows k, ∀ j < s.cols k,
      (∀ a ∈ s.litAtoms k i j (lnum lit i j), Atom.Holds (prepend Lu (envOf L)) a) ↔
      (NumC.Good (envOf L) (lnum lit i j) ∧ SM.eval (prepend Lu (envOf L)) (s.mvar k) i j =
        NumC.val (envOf L) (lnum lit i j)) := by
    intro k lit i hi j hj
    simp only [litAtoms, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
      holds_zeroAtoms, holds_neAtom, CP.eval_sub, CP.eval_mul, CP.eval_var, hsh, eval_mvar, fbox,
      hi, hj, and_self, ite_true, NumC.Good, NumC.val, sub_eq_zero]
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨h₂, by rw [eq_div_iff h₂, h₁]⟩
    · rintro ⟨h₂, h₁⟩; exact ⟨by rw [h₁, div_mul_cancel₀ _ h₂], h₂⟩
  simp only [litF, List.mem_flatMap, List.mem_range, Lits]
  constructor
  · intro h k lit hl i hi j hj
    have hk : k < s.mats.length := by
      by_contra hk'; rw [s.rows_eq_zero hk'] at hi; omega
    have := h _ ⟨k, hk, by rw [hl]; exact List.mem_singleton_self _⟩
    rw [holds_conjF] at this
    exact (key k lit i hi j hj).1 fun a ha => this a
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ha⟩⟩)
  · rintro h φ ⟨k, hk, hφ⟩
    cases hl : s.litOf k with
    | none => rw [hl] at hφ; simp at hφ
    | some lit =>
      rw [hl, List.mem_singleton] at hφ
      subst hφ
      rw [holds_conjF]
      intro a ha
      simp only [List.mem_flatMap, List.mem_range] at ha
      obtain ⟨i, hi, j, hj, ha⟩ := ha
      exact (key k lit i hi j hj).2 (h k lit hl i hi j hj) a ha

end Shape

end SymPlGH.Decision.Compile.Bal
