module

public import SymPlGH.Decision.Run.Numbers
public import SymPlGH.Structure.Edge

/-!
# Codes of sheets

Section 40 (the first successful zero sheet is kept and its separate zero-axis test applied) and Sections 41, 42,
43, 44 and 45 (the tests read a sheet from its code). This is the type
`DecisionFrontier.SheetCode` with its relation `DecisionFrontier.Denotes`.

A sheet code lists the mode (`true` for ordinary), the two shore sizes,
isolating descriptions of finitely many real variables, and every entry as
a fraction of complex polynomials in those variables (`NumC`). It denotes an
edge problem `S` of that mode and size whose complex table `S.entry`, through
the fixed embedding of its field, is the value of the listed fractions at the
described reals. Since the decision procedure re-embeds the input
presentation (`Presentation.reembed`) so that its fixed embedding is the
selected one, the denoted problems are read through their own embeddings and
no change of embedding enters any consumer.

`Denotes.decide` is the form a verifier uses: every finite real test on the
entries of the denoted sheet is decided by the real solver on the code.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Assembly

/-- Codes of sheets: mode, shore sizes, descriptions of the variables, entries. -/
abbrev SheetCode := Bool × (ℕ × ℕ) × List Iso × List (List NumC)

/-- `true` in ordinary mode. -/
def _root_.SymPlGH.Assembly.EdgeProblem.isOrdinary : EdgeProblem → Bool
  | .ordinary _ => true
  | .sorted _ _ => false

namespace SheetCode

/-- The mode. -/
def ordinary (c : SheetCode) : Bool := c.1

/-- Rows and columns. -/
def rows (c : SheetCode) : ℕ := c.2.1.1
/-- The column count of a sheet code. -/
def cols (c : SheetCode) : ℕ := c.2.1.2

/-- The descriptions of the variables. -/
def vars (c : SheetCode) : List Iso := c.2.2.1

/-- The entry fraction in row `x` and column `y` (default `0 / 1`). -/
def entry (c : SheetCode) (x y : ℕ) : NumC := (c.2.2.2.getD x []).getD y (CP.int 0, CP.int 1)

end SheetCode

/-- **The edge problem described by a sheet code.** -/
def Denotes (c : SheetCode) (S : EdgeProblem) : Prop :=
  c.ordinary = S.isOrdinary ∧ c.rows = S.rows ∧ c.cols = S.cols ∧
    ∃ L : List ℝ, List.Forall₂ Describes c.vars L ∧
      ∀ (x : Fin S.rows) (y : Fin S.cols),
        NumC.Good (envOf L) (c.entry x y) ∧ S.entry x y = NumC.val (envOf L) (c.entry x y)

/-- **Tests on a denoted sheet.** There are reals `L` described by the code
at which the listed fractions are the entries of the sheet, and the real
solver decides every formula at `L`. -/
theorem Denotes.decide {c : SheetCode} {S : EdgeProblem} (h : Denotes c S) :
    ∃ L : List ℝ, (∀ (x : Fin S.rows) (y : Fin S.cols),
        NumC.Good (envOf L) (c.entry x y) ∧ S.entry x y = NumC.val (envOf L) (c.entry x y)) ∧
      ∀ φ : RFormula, decideTokens (describeTokens c.vars φ.code) = true ↔ φ.Holds (envOf L) := by
  obtain ⟨-, -, -, L, hL, hentry⟩ := h
  exact ⟨L, hentry, fun φ => decide_described hL φ⟩

end SymPlGH.Decision.Run
