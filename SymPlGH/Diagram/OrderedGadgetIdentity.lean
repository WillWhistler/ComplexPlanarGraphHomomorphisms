module

public import SymPlGH.Diagram.OrderedGadgetVerticalOperator
/-!
# Identity operators at every width

The empty numeric gadget is the tensor unit. Juxtaposing one strand for
each wire gives an ordered identity operator, with a planar construction
and exact linear structural size.
-/

@[expose] public section

namespace SymPlGH.Diagram

namespace ShapeCode

/-- Empty shape with no flags, vertices, boundary ports or circles. -/
def empty : ShapeCode where
  flag_count := 0
  vertexCount := 0
  boundaryCount := 0
  attach := Fin.elim0
  pairing := Fin.elim0
  arity := Fin.elim0
  portFlag := fun vertex => Fin.elim0 vertex
  boundaryFlag := Fin.elim0
  circles := 0

/-- The empty gadget is well formed. -/
theorem empty_wellFormed : empty.WellFormed := by decide

end ShapeCode

namespace OrderedGadget

universe u

/-- The empty typed gadget, with no ports and value one. -/
def empty (R : Type u) (domainCardinality : ℕ) :
    OrderedGadget R domainCardinality 0 where
  shape := ShapeCode.empty
  boundaryCount_eq := rfl
  wellFormed := ShapeCode.empty_wellFormed
  signature := fun vertex => Fin.elim0 vertex

/-- The empty gadget has no items. -/
@[simp]
theorem empty_itemCount (R : Type u) (domainCardinality : ℕ) :
    (empty R domainCardinality).itemCount = 0 := rfl

/-- The empty gadget is componentwise outer plane. -/
theorem empty_isComponentwiseOuterPlane
    (R : Type u) (domainCardinality : ℕ) :
    (empty R domainCardinality).IsComponentwiseOuterPlane := by
  change (Source.canonicalMap ShapeCode.empty
    ShapeCode.empty_wellFormed).HasTotalGenus 0
  decide

/-- The empty gadget evaluates to `1` on the empty assignment. -/
@[simp]
theorem evaluate_empty
    {R : Type u} [CommSemiring R] (domainCardinality : ℕ)
    (assignment : Fin 0 → Domain domainCardinality) :
    (empty R domainCardinality).evaluate assignment = 1 := by
  simp [evaluate, empty, ShapeCode.empty, ShapeCode.denote,
    HalfEdge.evaluate, HalfEdge.assignmentWeight, HalfEdge.Compatible]
  change (∑ _flags : Fin 0 → Domain domainCardinality,
    ∏ vertex : Fin 0, (Fin.elim0 vertex : R)) = 1
  simp

/-- The width-`w` identity is a side-by-side row of `w` strands. -/
def identity (R : Type u) (domainCardinality : ℕ) :
    (width : ℕ) →
      OrderedGadget R domainCardinality (width + width)
  | 0 => empty R domainCardinality
  | width + 1 =>
      horizontalJuxtapose (firstWidth := width) (secondWidth := 1)
        (identity R domainCardinality width)
        (strand R domainCardinality)

/-- The identity gadget of width zero is the empty gadget. -/
@[simp]
theorem identity_zero (R : Type u) (domainCardinality : ℕ) :
    identity R domainCardinality 0 = empty R domainCardinality := rfl

/-- The identity gadget of width `w + 1` is the identity of width `w` juxtaposed with one strand on
    the right. -/
@[simp]
theorem identity_succ (R : Type u) (domainCardinality width : ℕ) :
    identity R domainCardinality (width + 1) =
      (identity R domainCardinality width).horizontalJuxtapose
        (strand R domainCardinality) := rfl

/-- The identity row is planar at every width, including zero. -/
theorem identity_isComponentwiseOuterPlane
    (R : Type u) (domainCardinality : ℕ) (width : ℕ) :
    (identity R domainCardinality width).IsComponentwiseOuterPlane := by
  induction width with
  | zero =>
      rw [identity_zero]
      exact empty_isComponentwiseOuterPlane R domainCardinality
  | succ width induction =>
      rw [identity_succ]
      exact horizontalJuxtapose_isComponentwiseOuterPlane
        (firstWidth := width) (secondWidth := 1)
        (identity R domainCardinality width)
        (strand R domainCardinality)
        induction (strand_isComponentwiseOuterPlane R domainCardinality)

/-- Each strand contributes exactly four structural table entries. -/
theorem identity_itemCount
    (R : Type u) (domainCardinality width : ℕ) :
    (identity R domainCardinality width).itemCount = 4 * width := by
  induction width with
  | zero => simp
  | succ width induction =>
      rw [identity_succ]
      rw [itemCount_horizontalJuxtapose, induction, strand_itemCount]
      omega

/-- Two complete boundary assignments agree exactly when both ordered
blocks agree. -/
private theorem assignment_eq_iff_blocks
    (domainCardinality firstWidth secondWidth : ℕ)
    (first second : Fin (firstWidth + secondWidth) →
      Domain domainCardinality) :
    first = second ↔
      first ∘ Fin.castAdd secondWidth =
        second ∘ Fin.castAdd secondWidth ∧
      first ∘ Fin.natAdd firstWidth =
        second ∘ Fin.natAdd firstWidth := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hfirst, hsecond⟩
    calc
      first = Fin.append
          (first ∘ Fin.castAdd secondWidth)
          (first ∘ Fin.natAdd firstWidth) :=
        Fin.append_castAdd_natAdd.symm
      _ = Fin.append
          (second ∘ Fin.castAdd secondWidth)
          (second ∘ Fin.natAdd firstWidth) := by
        rw [hfirst, hsecond]
      _ = second := Fin.append_castAdd_natAdd

/-- The row of strands reads as the identity matrix on all finite
assignments, including the empty assignment space. -/
theorem operatorMatrix_identity
    {R : Type u} [CommSemiring R]
    (domainCardinality width : ℕ) :
    (identity R domainCardinality width).operatorMatrix = 1 := by
  induction width with
  | zero =>
      ext row column
      have hrows : row = column := Subsingleton.elim _ _
      simp [identity, operatorMatrix_apply, evaluate_empty,
        Matrix.one_apply, hrows]
  | succ width induction =>
      ext row column
      change ((identity R domainCardinality width).horizontalJuxtapose
        (strand R domainCardinality)).operatorMatrix row column = _
      rw [operatorMatrix_horizontalJuxtapose, induction,
        operatorMatrix_strand]
      simp only [Matrix.one_apply]
      have hsplit := assignment_eq_iff_blocks
        domainCardinality width 1 row column
      by_cases hfirst : row ∘ Fin.castAdd 1 = column ∘ Fin.castAdd 1
      · by_cases hsecond : row ∘ Fin.natAdd width =
            column ∘ Fin.natAdd width
        · simp [hfirst, hsecond, hsplit]
        · simp [hfirst, hsecond, hsplit]
      · simp [hfirst, hsplit]

/-- At the boundary level, the identity row enforces equality of the
column tuple and the reversed row tuple. -/
theorem evaluate_identity
    {R : Type u} [CommSemiring R]
    (domainCardinality width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    (identity R domainCardinality width).evaluate assignment =
      if operatorRow width assignment = operatorColumn width assignment
      then 1 else 0 := by
  calc
    (identity R domainCardinality width).evaluate assignment =
        (identity R domainCardinality width).operatorMatrix
          (operatorRow width assignment)
          (operatorColumn width assignment) := by
      rw [operatorMatrix_apply, operatorAssignment_split]
    _ = _ := by
      rw [operatorMatrix_identity, Matrix.one_apply]

end OrderedGadget

end SymPlGH.Diagram
