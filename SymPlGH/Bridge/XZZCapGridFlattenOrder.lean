module

public import SymPlGH.Bridge.XZZExplicitExponentWordsProgram

/-!
# Flattening the paid XZZ cap query grid

The physical query printer enumerates a row-major product of two
finite cap lists. The rational interpolation answer vector uses one
flattened `Fin (rows * columns)` index. These lemmas identify their
list orders exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ

private theorem fin_product_of_fn (m n : ℕ)
    {α : Type*} (f : Fin (m * n) → α) :
    ((List.finRange m) ×ˢ (List.finRange n)).map
        (fun pair => f (finProdFinEquiv pair)) =
      List.ofFn f := by
  rw [List.ofFn_mul]
  simp [List.ofFn_eq_map, SProd.sprod,
    List.product, List.flatMap_def,
    List.map_map, Function.comp_def,
    finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- The paid cap grid has exactly the flattened row-major order used
by the complete physical graph-answer vector. -/
theorem xzzCapGridFromEdgeFramesProgram_flattened
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzCapGridFromEdgeFramesProgram edgeEncoding).run edges =
      List.ofFn (fun row : Fin
        ((explicitDegreeThreeIndices (4 * edges.length)).length *
          (explicitDegreeThreeIndices (2 * edges.length)).length) =>
        let pair := finProdFinEquiv.symm row
        (pair.1.val, pair.2.val)) := by
  rw [xzzCapGridFromEdgeFramesProgram_finPairs]
  let r := (explicitDegreeThreeIndices
    (4 * edges.length)).length
  let s := (explicitDegreeThreeIndices
    (2 * edges.length)).length
  let f : Fin (r * s) → ℕ × ℕ := fun row =>
    let pair := finProdFinEquiv.symm row
    (pair.1.val, pair.2.val)
  have h := fin_product_of_fn r s f
  simpa only [r, s, f, Equiv.symm_apply_apply,
    SProd.sprod] using h

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

end SymPlGH.Bridge
