module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramNonsingularResource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyLeftResource
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryGramWire

/-!
# Original-palette projective hardness with a nonsingular Gram

The fixed actual right binary can have finite or infinite projective
Gram order. Both cases have paid planar queries, so the public
terminal needs only a nonsingular Gram. The physical binary must be
circle-free for the infinite-order interpolation printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

/-- The actual binary information needed to remove the temporary
right EQ₂ over the original coefficient field. -/
structure CaiFuNonsingularGramResource (P : Presentation 2) where
  right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)
  binary : Fin 2 → Fin 2 → P.K
  table : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v
  circle_free : right.gadget.shape.circles = 0
  determinant : (caiFuBinaryLeftGramMatrix P binary).det ≠ 0

end SymPlGH.Bridge
