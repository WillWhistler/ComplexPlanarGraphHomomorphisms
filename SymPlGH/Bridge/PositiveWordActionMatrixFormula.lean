module

public import SymPlGH.Bridge.CanonicalOrderedActionSemantics
public import SymPlGH.Core.PositiveMatrixWordCoordinateHeight

/-!
# Arbitrary-seed positive-word action as a matrix word

The physical prefix-height obligation applies to arbitrary initial
feature rows, not only the identity seed. The semantic action of
every prefix is a positive word in the fixed generator action
matrices applied to its initial vector. This formula lets the fixed
presentation's matrix-word coordinate bounds control the arbitrary
prefix product; the final matrix-vector height estimate remains a
separate arithmetic obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH

/-- A word of linear actions from finite matrices acts on every
initial vector by the corresponding positive matrix word. -/
theorem positiveWordVector_matrixAction_eq_mulVec
    {F I A : Type} [Field F]
    [Fintype I] [DecidableEq I]
    (matrices : A → Matrix I I F)
    (seed : I → F) (word : List A) :
    positiveWordVector seed
        (fun a => Matrix.mulVecLin (matrices a)) word =
      Matrix.mulVec (positiveMatrixWord matrices word) seed := by
  induction word with
  | nil =>
      simp [positiveWordVector, positiveMatrixWord]
  | cons a rest ih =>
      change Matrix.mulVec (matrices a)
          (positiveWordVector seed
            (fun a => Matrix.mulVecLin (matrices a)) rest) =
        Matrix.mulVec
          (matrices a * positiveMatrixWord matrices rest) seed
      rw [ih, Matrix.mulVec_mulVec]

/-- For the canonical supplied action matrices, every positive-word
feature prefix from an arbitrary seed has that matrix-word form. -/
theorem canonicalPositiveWordVector_eq_actionMatrixWord
    {d n : ℕ} (P : Statement.Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    [DecidableEq (BoundedMonomialExponent (X × X) n)]
    (generators : A → Matrix X X P.K)
    (seed : BoundedMonomialExponent (X × X) n → P.K)
    (word : List A) :
    positiveWordVector seed
        (canonicalPrintedActionTable P generators n).action word =
      Matrix.mulVec
        (positiveMatrixWord
          (fun a =>
            (canonicalPrintedActionTable P generators n).entries a)
          word) seed := by
  classical
  exact positiveWordVector_matrixAction_eq_mulVec
    (fun a =>
      (canonicalPrintedActionTable P generators n).entries a)
    seed word

/-- Every entry of the action-matrix product has bit size linear in
the positive-word length, with a degree-dependent constant exactly
specified by the presented finite action palette. -/
theorem canonicalActionMatrixWord_entry_size_le
    {d n : ℕ} (P : Statement.Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    [DecidableEq (BoundedMonomialExponent (X × X) n)]
    (generators : A → Matrix X X P.K)
    (word : List A)
    (i j : BoundedMonomialExponent (X × X) n) :
    let actionMatrices : A → Matrix
        (BoundedMonomialExponent (X × X) n)
        (BoundedMonomialExponent (X × X) n) P.K :=
      fun a => (canonicalPrintedActionTable P generators n).entries a
    P.bitEncoding.size
        ((positiveMatrixWord actionMatrices word) i j) ≤
      P.matrixWordEntryBitCost actionMatrices *
        (word.length + 1) := by
  intro actionMatrices
  exact P.positiveMatrixWord_entry_size_le_linear
    actionMatrices word i j

end SymPlGH.Bridge
