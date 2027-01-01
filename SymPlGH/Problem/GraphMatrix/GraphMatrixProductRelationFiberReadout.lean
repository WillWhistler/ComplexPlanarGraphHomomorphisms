module

public import SymPlGH.Core.Finite.FiniteCrossFieldFiberReadout
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun

/-!
# Graph values from exact product fibers

If a second fixed matrix respects every product equality of the first,
its assignment weight is a well-defined readout of the first matrix's
assignment weight. Regrouping by exact first-matrix products expresses
the second graph value using integer fiber counts.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Core

/-- Every equality among finite products of entries of `M` remains
an equality among the corresponding products of `B`. -/
def PreservesEntryProductRelations
    {d : ℕ} {K L : Type*} [CommMonoid K] [CommMonoid L]
    (M : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin d) (Fin d) L) : Prop :=
  ∀ left right : List (Fin d × Fin d),
    (left.map (fun p => M p.1 p.2)).prod =
      (right.map (fun p => M p.1 p.2)).prod →
    (left.map (fun p => B p.1 p.2)).prod =
      (right.map (fun p => B p.1 p.2)).prod

/-- Semantic readout of a product value of `M` as a product value
of `B`. The relation hypothesis proves independence of factorization. -/
noncomputable def productRelationReadout
    {d : ℕ} {K L : Type*} [CommMonoid K] [CommMonoidWithZero L]
    (M : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin d) (Fin d) L) (value : K) : L :=
  if h : ∃ entries : List (Fin d × Fin d),
      (entries.map (fun p => M p.1 p.2)).prod = value
  then ((Classical.choose h).map (fun p => B p.1 p.2)).prod
  else 0

/-- On a represented product, the readout equals the corresponding
product in the second table. -/
theorem productRelationReadout_eq_entries
    {d : ℕ} {K L : Type*} [CommMonoid K] [CommMonoidWithZero L]
    (M : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin d) (Fin d) L)
    (hrelation : PreservesEntryProductRelations M B)
    (entries : List (Fin d × Fin d)) :
    productRelationReadout M B
      (entries.map (fun p => M p.1 p.2)).prod =
      (entries.map (fun p => B p.1 p.2)).prod := by
  classical
  let h : ∃ entries' : List (Fin d × Fin d),
      (entries'.map (fun p => M p.1 p.2)).prod =
        (entries.map (fun p => M p.1 p.2)).prod :=
    ⟨entries, rfl⟩
  unfold productRelationReadout
  rw [dite_eq_left h]
  exact hrelation (Classical.choose h) entries (Classical.choose_spec h)

/-- Exact first-matrix product of one public graph assignment. -/
def graphProductNode
    {d : ℕ} {K : Type*} [CommMonoid K]
    (M : Matrix (Fin d) (Fin d) K)
    (source : Code)
    (assignment : Fin source.val.variableCount → Fin d) : K :=
  edgeWeight M (edgesOfCode source) assignment

private theorem productRelationReadout_eq_edgeWeight
    {n d : ℕ} {K L : Type*} [CommMonoid K] [CommMonoidWithZero L]
    (M : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin d) (Fin d) L)
    (hrelation : PreservesEntryProductRelations M B)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d) :
    productRelationReadout M B (edgeWeight M edges assignment) =
      edgeWeight B edges assignment := by
  let entries := edges.map fun edge =>
    (assignment edge.1, assignment edge.2)
  have hM : edgeWeight M edges assignment =
      (entries.map (fun p => M p.1 p.2)).prod := by
    simp [edgeWeight, entries, List.map_map, Function.comp_def]
  have hB : edgeWeight B edges assignment =
      (entries.map (fun p => B p.1 p.2)).prod := by
    simp [edgeWeight, entries, List.map_map, Function.comp_def]
  rw [hM, hB]
  exact productRelationReadout_eq_entries M B hrelation entries

/-- A graph value of the second table is an exact weighted sum of
first-table product-fiber counts, including loops, repeated edges,
isolates and the empty graph. -/
theorem graphValue_eq_productRelationFiberReadout
    {d : ℕ} {K L : Type*} [CommSemiring K] [CommSemiring L]
    (M : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin d) (Fin d) L)
    (hrelation : PreservesEntryProductRelations M B)
    (source : Code) :
    value B source =
      ∑ product ∈ crossFieldNodeSet (graphProductNode M source),
        (crossFieldFiberCount (graphProductNode M source) product : L) *
          productRelationReadout M B product := by
  have hvalue : value B source =
      ∑ assignment : Fin source.val.variableCount → Fin d,
        edgeWeight B (edgesOfCode source) assignment := by
    simpa only [ofEdges_edgesOfCode] using
      value_ofEdges_eq_list B (edgesOfCode source)
  calc
    value B source =
      ∑ assignment : Fin source.val.variableCount → Fin d,
        productRelationReadout M B
          (graphProductNode M source assignment) := by
            rw [hvalue]
            apply Finset.sum_congr rfl
            intro assignment _
            exact (productRelationReadout_eq_edgeWeight
              M B hrelation (edgesOfCode source) assignment).symm
    _ = ∑ product ∈ crossFieldNodeSet (graphProductNode M source),
          (crossFieldFiberCount (graphProductNode M source) product : L) *
            productRelationReadout M B product :=
      sum_readout_eq_crossFieldFiberCount
        (graphProductNode M source) (productRelationReadout M B)

end SymPlGH.Problem.GraphMatrix
