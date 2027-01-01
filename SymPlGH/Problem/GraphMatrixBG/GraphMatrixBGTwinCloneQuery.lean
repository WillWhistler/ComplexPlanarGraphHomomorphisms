module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGTwinCloneBISSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Checked directed clone queries for restricted-template counting

Each bipartite source edge is replaced by all directed pairs of its
left and right twins. The checked graph code declares every clone,
including those belonging to isolated source vertices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix.BGTwinClone

open scoped Classical BigOperators

/-- Product-then-sum numbering of all cloned vertices. -/
def vertexEquiv (source : BipartiteIndependentSet.Code)
    (s t : ℕ) :
    ((Fin (BipartiteIndependentSet.leftCount source) × Fin s) ⊕
      (Fin (BipartiteIndependentSet.rightCount source) × Fin t)) ≃
      Fin (BipartiteIndependentSet.leftCount source * s +
        BipartiteIndependentSet.rightCount source * t) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    finSumFinEquiv

/-- The clone vertex of a left vertex and a slot. -/
def leftVertex (source : BipartiteIndependentSet.Code) (s t : ℕ)
    (i : Fin (BipartiteIndependentSet.leftCount source))
    (p : Fin s) :
    Fin (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t) :=
  vertexEquiv source s t (Sum.inl (i, p))

/-- The clone vertex of a right vertex and a slot. -/
def rightVertex (source : BipartiteIndependentSet.Code) (s t : ℕ)
    (j : Fin (BipartiteIndependentSet.rightCount source))
    (q : Fin t) :
    Fin (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t) :=
  vertexEquiv source s t (Sum.inr (j, q))

/-- Numeric colour blocks occur in the order `D′`, `B`, `E`. -/
def colourEquiv (a b c : ℕ) :
    Fin (a + b + c) ≃ Colour a b c :=
  (finSumFinEquiv (m := a + b) (n := c)).symm |>.trans
    ((Equiv.sumCongr
      (finSumFinEquiv (m := a) (n := b)).symm
      (Equiv.refl (Fin c))).trans
      (Equiv.sumAssoc (Fin a) (Fin b) (Fin c)))

/-- Numbered graph-matrix assignments are exactly the two typed
families of clone colours, including empty shores. -/
def splitCloneAssignment
    (source : BipartiteIndependentSet.Code)
    (a b c s t : ℕ) :
    (Fin (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t) →
        Fin (a + b + c)) ≃
      ((Fin (BipartiteIndependentSet.leftCount source) →
          Fin s → Colour a b c) ×
        (Fin (BipartiteIndependentSet.rightCount source) →
          Fin t → Colour a b c)) :=
  (Equiv.piCongrRight (fun _ => colourEquiv a b c)).trans
    (((Equiv.piCongrLeft
      (fun _ : Fin (BipartiteIndependentSet.leftCount source * s +
        BipartiteIndependentSet.rightCount source * t) => Colour a b c)
      (vertexEquiv source s t)).symm).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr
          (Equiv.curry _ _ _)
          (Equiv.curry _ _ _))))

/-- The left part of the split clone assignment reads the colour of the corresponding left clone
    vertex. -/
@[simp] theorem splitCloneAssignment_left
    (source : BipartiteIndependentSet.Code)
    (a b c s t : ℕ)
    (assignment : Fin (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t) → Fin (a + b + c))
    (i : Fin (BipartiteIndependentSet.leftCount source)) (p : Fin s) :
    (splitCloneAssignment source a b c s t assignment).1 i p =
      colourEquiv a b c (assignment (leftVertex source s t i p)) := by
  simp [splitCloneAssignment, leftVertex,
    Equiv.sumArrowEquivProdArrow_apply_fst]

/-- The right part of the split clone assignment reads the colour of the corresponding right clone
    vertex. -/
@[simp] theorem splitCloneAssignment_right
    (source : BipartiteIndependentSet.Code)
    (a b c s t : ℕ)
    (assignment : Fin (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t) → Fin (a + b + c))
    (j : Fin (BipartiteIndependentSet.rightCount source)) (q : Fin t) :
    (splitCloneAssignment source a b c s t assignment).2 j q =
      colourEquiv a b c (assignment (rightVertex source s t j q)) := by
  simp [splitCloneAssignment, rightVertex,
    Equiv.sumArrowEquivProdArrow_apply_snd]

/-- Source edges, then left twin, then right twin: repeated source
occurrences produce repeated complete blocks in this order. -/
def cloneEdges (source : BipartiteIndependentSet.Code) (s t : ℕ) :
    List (Fin (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t) ×
      Fin (BipartiteIndependentSet.leftCount source * s +
        BipartiteIndependentSet.rightCount source * t)) :=
  (BipartiteIndependentSet.typedEdges source).flatMap fun edge =>
    (List.finRange s).flatMap fun p =>
      (List.finRange t).map fun q =>
        (leftVertex source s t edge.1 p,
          rightVertex source s t edge.2 q)

/-- A checked directed binary CSP query for the whole clone graph. -/
def cloneQuery (source : BipartiteIndependentSet.Code) (s t : ℕ) :
    GraphMatrix.Code :=
  GraphMatrix.ofEdges
    (BipartiteIndependentSet.leftCount source * s +
      BipartiteIndependentSet.rightCount source * t)
    (cloneEdges source s t)

/-- The clone query has `s` copies of each left vertex and `t` copies of each right vertex. -/
@[simp] theorem cloneQuery_variableCount
    (source : BipartiteIndependentSet.Code) (s t : ℕ) :
    (cloneQuery source s t).val.variableCount =
      BipartiteIndependentSet.leftCount source * s +
        BipartiteIndependentSet.rightCount source * t := rfl

/-- The clone edge list has `s * t` edges per source edge. -/
theorem cloneEdges_length
    (source : BipartiteIndependentSet.Code) (s t : ℕ) :
    (cloneEdges source s t).length =
      BipartiteIndependentSet.edgeCount source * s * t := by
  simp [cloneEdges, List.length_flatMap,
    BipartiteIndependentSet.typedEdges_length,
    Nat.mul_assoc]

/-- The clone query has `s * t` constraints per source edge. -/
@[simp] theorem cloneQuery_edgeCount
    (source : BipartiteIndependentSet.Code) (s t : ℕ) :
    (cloneQuery source s t).val.constraints.length =
      BipartiteIndependentSet.edgeCount source * s * t := by
  simp [cloneQuery, GraphMatrix.ofEdges, cloneEdges_length]

end SymPlGH.Problem.GraphMatrix.BGTwinClone
