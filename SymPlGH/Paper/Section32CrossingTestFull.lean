module

public import SymPlGH.Paper.InsertableTogether
public import SymPlGH.Paper.Section32CrossingTestInsertable

/-!
# The crossing test for insertable matrices, in full (Lemma 32.5)

Lemma 32.5 with "insertable" as printed (Section 31): the indicator of `X` and the matrix `Y` are
members of an insertable list on indices (`IndexListInsertable`), or, more generally, matrices
insertable together with a palette carrying the edge (`InsertableTogether`).

* `crossingTest_together`: Lemma 32.5 for matrices insertable together with a palette.
* `crossingTest_insertable_full`: **Lemma 32.5** as printed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestFull

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Real SymPlGH.Core SymPlGH.Statement
open SymPlGH.GHStatement SymPlGH.Hardness.Ordinary SymPlGH.Problem.GraphMatrix
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Paper.Together SymPlGH.Paper.IndexInsertable SymPlGH.Paper.CrossingTestInsertable
open SymPlGH.Hardness.Ordinary.NoPump SymPlGH.Paper.CrossingTestNonPSD
open scoped BigOperators Classical Matrix

variable {q : ℕ}

/-- **Lemma 32.5 (the crossing test)** for matrices insertable together with a palette `Pal₀`
that carries the edge. -/
theorem crossingTest_together (P : SymPlGH.GHStatement.Presentation q) (nonhard : ¬ IsTuringHard P)
    (L : OrdLift P) (Pal₀ : ClassPalette P) (hedge : Pal₀.Carries (edgeQbar P))
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : InsertableTogether L Pal₀ (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : InsertableTogether L Pal₀ Y)
    (symmY : Y.IsSymm) (nnY : ∀ u v, 0 ≤ Y u v) :
    (∀ root, ¬ IsBipartiteSymmetricSupportComponent
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root →
      (symmetricPrincipalSupportMatrix
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root).rank ≤ 1) ∧
    (Y.PosSemidef → ∀ z z',
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z =
        outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z') := by
  obtain ⟨Pal, ext, ins⟩ := InsertableTogether.exists_paletteInsertable
    (Ms := ![fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0, Y])
    (fun i => by fin_cases i; exacts [indX, avY])
  exact crossingTest_palette P nonhard L Pal (ext _ hedge) X a e wX wE sat incl (ins 0) Y (ins 1)
    symmY nnY

/-- **Lemma 32.5 (the crossing test).** Suppose that the problem of `P` is not #P-hard and that
the quotient wire of `ann(X)` has a crossing: `X` is a saturated partition of the indices (parts of
`a` indices, the parts of `ann(X)` of `e` indices, `a e = m`) that refines `ann(X)`, and the
indicator of `X` is insertable. Let `Y` be an insertable symmetric matrix on indices with
nonnegative entries (the indicator of `X` and `Y` are members of an insertable list `Xs`), and let
`A(k, l) = ∑_{a ∈ k} ∑_{a' ∈ l} Y(a, a')` on the parts of `ann(X)`. Then every component of `A`
whose support is not bipartite has rank at most one; and if `Y` is positive semidefinite, every
component of `A` has rank at most one, that is, `A(k, l)² = A(k, k) A(l, l)` at every nonzero
entry of `A`. -/
theorem crossingTest_insertable_full (P : SymPlGH.GHStatement.Presentation q)
    (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ) (ins : IndexListInsertable L Xs)
    (iX : Fin k) (hiX : ∀ u v, Xs iX u v = ((if X.r u v then (1 : ℝ) else 0 : ℝ) : ℂ))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (iY : Fin k) (hiY : ∀ u v, Xs iY u v = (Y u v : ℂ))
    (symmY : Y.IsSymm) (nnY : ∀ u v, 0 ≤ Y u v) :
    (∀ root, ¬ IsBipartiteSymmetricSupportComponent
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root →
      (symmetricPrincipalSupportMatrix
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root).rank ≤ 1) ∧
    (Y.PosSemidef → ∀ z z',
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z =
        outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z') := by
  obtain ⟨Pal₀, hedge, mem⟩ := exists_palette_of_indexListInsertable ins
  exact crossingTest_together P nonhard L Pal₀ hedge X a e wX wE sat incl (mem iX _ hiX) Y
    (mem iY Y hiY) symmY nnY

/-- **Lemma 32.5 (crossing test).** The printed statement: `SymPlGH.Paper.CrossingTestFull.crossingTest_insertable_full`. -/
alias _root_.SymPlGH.Paper.CrossingTestPrinted.crossingTest_insertable_printed := SymPlGH.Paper.CrossingTestFull.crossingTest_insertable_full

end SymPlGH.Paper.CrossingTestFull
