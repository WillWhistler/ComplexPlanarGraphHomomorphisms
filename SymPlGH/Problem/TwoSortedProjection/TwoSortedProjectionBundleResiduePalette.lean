module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleMarkWord
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleExpansion
public import SymPlGH.Problem.BrownTypedNormCode
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedBinaryPaletteTyped
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFiniteQuery
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Projection bundles in degree-residue word palettes

A field label has a fixed degree grade on its shore. An official word
is legal when the sum of its grades equals the vertex degree modulo the
shore's order. Proofs of this condition carry no bits in the encoded
input. The normalized two-centre bundle emits such legal words when its
mark word has grade zero and its bundle length is divisible by both
orders. Its query uses only the original palette and retains the
source-paid scalar recovery.

This interface permits repeated labels at a vertex. Identifying it
with a presentation containing one table per degree residue additionally
requires a product-collapse or closure theorem for those tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix

/-- A fixed graded field palette with separate shore orders. -/
structure ResiduePalette {r q : ℕ} (P : Presentation r q) where
  leftOrder : ℕ
  rightOrder : ℕ
  leftPositive : 0 < leftOrder
  rightPositive : 0 < rightOrder
  left_grade : Fin P.leftFields.length → ℕ
  right_grade : Fin P.rightFields.length → ℕ
  leftGrade_lt : ∀ mark, left_grade mark < leftOrder
  rightGrade_lt : ∀ mark, right_grade mark < rightOrder

/-- The public word at each vertex has the grade of its graph degree. -/
def ResiduePalette.Law {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) (input : FieldedInput P) : Prop :=
  (∀ v, ((input.leftMarks v).map R.left_grade).sum % R.leftOrder =
    input.graph.val.leftDegree v % R.leftOrder) ∧
  (∀ v, ((input.rightMarks v).map R.right_grade).sum % R.rightOrder =
    input.graph.val.rightDegree v % R.rightOrder)

/-- A legal official input with its proof-erased residue certificate. -/
abbrev ResidueInput {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) := {input : FieldedInput P // R.Law input}

/-- A legal input uses precisely the ordinary fielded input bits. -/
def residueInputBits {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) :=
  BitEncoding.restrict (fieldedInputBits P) R.Law

/-- Exact evaluation of a residue-certified official input. -/
def residueValue {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) (input : ResidueInput R) : P.field.K :=
  fieldedValue P input.val

private noncomputable abbrev FieldBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
