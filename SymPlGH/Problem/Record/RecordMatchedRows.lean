module

public import SymPlGH.Problem.Record.RecordTablesFromMaps
public import SymPlGH.Problem.Record.RecordEntryProgram
public import SymPlGH.Problem.Record.RecordCornerWitnessTable
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Label-matched corner products in the record evaluator

A row message lists one matrix corner for each retained source
column. Binary nodes compose matched columns and keep those
labels. The record's fixed field and coordinate chart determine
the stencil coefficients used by its entry program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

section Maps

variable {K Label D : Type} [Field K] [Fintype D] [DecidableEq D] {width : ℕ}

local notation "Row" => (Label → Matrix D D K)
local notation "V" => (Fin width → K)

variable (chart : (Label → Matrix D D K) ≃ₗ[K] (Fin width → K))

/-- Multiplication in the supplied register order, with the
source column kept in every factor of a binary node. -/
def matchedRowProduct : V →ₗ[K] V →ₗ[K] V where
  toFun x :=
    { toFun := fun y => chart (chart.symm x * chart.symm y)
      map_add' := fun y z => by rw [map_add, mul_add, map_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, map_smul, Algebra.mul_smul_comm, map_smul] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    funext i
    change chart (chart.symm (x + y) * chart.symm z) i =
      (chart (chart.symm x * chart.symm z) + chart (chart.symm y * chart.symm z)) i
    rw [map_add, add_mul, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    funext i
    change chart (chart.symm (c • x) * chart.symm y) i = (c • chart (chart.symm x * chart.symm y)) i
    rw [map_smul, Algebra.smul_mul_assoc, map_smul]

/-- The matched row product of two charted rows is the chart of their product. -/
@[simp] theorem matchedRowProduct_apply (x y : Row) :
    matchedRowProduct chart (chart x) (chart y) = chart (x * y) := by
  change chart (chart.symm (chart x) * chart.symm (chart y)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable {Local Leaf Unary Binary : Type}
variable (leaf : Leaf → Local → Label → Matrix D D K)
  (unary : Unary → Local → (Fin width → K) →ₗ[K] (Fin width → K))
  (scale : Binary → Local → K)

/-- The fixed stencil tables for the corner rows, with the
specified normalization scalar on binary composition. -/
def matchedRowRecordTables : FixedRecordTables K Local Leaf Unary Binary width :=
  FixedRecordTables.fromMaps (fun tag choice => chart (leaf tag choice)) unary
    (fun tag choice => scale tag choice • matchedRowProduct chart)

local notation "Tables" => matchedRowRecordTables chart leaf unary scale

variable (row : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.Completion → Label → Matrix D D K)
variable (readLeaf : ∀ tag choices (a : (FixedRecordTree.leaf tag choices).Completion),
    row (.leaf tag choices) a = leaf tag a.val)
variable (readUnary : ∀ tag choices child (a : (FixedRecordTree.unary tag choices child).Completion),
    chart (row (.unary tag choices child) a) = unary tag a.1.val (chart (row child a.2)))
variable (readBinary : ∀ tag choices left right
    (a : (FixedRecordTree.binary tag choices left right).Completion),
    row (.binary tag choices left right) a =
      scale tag a.1.val • (row left a.2.1 * row right a.2.2))

end Maps

open PlanarCounting.Statement

variable {Local Leaf Unary Binary Label D : Type} [Fintype D] [DecidableEq D] {width : ℕ}
  [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]

variable (F : ExactFieldPresentation) (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
  (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
  (chart : (Label → Matrix D D F.K) ≃ₗ[F.K] (Fin width → F.K))
  (leaf : Leaf → Local → Label → Matrix D D F.K)
  (unary : Unary → Local → (Fin width → F.K) →ₗ[F.K] (Fin width → F.K))
  (scale : Binary → Local → F.K) (root : (Fin width → F.K) →ₗ[F.K] F.K)
  (row : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.Completion → Label → Matrix D D F.K)

end SymPlGH.Record
