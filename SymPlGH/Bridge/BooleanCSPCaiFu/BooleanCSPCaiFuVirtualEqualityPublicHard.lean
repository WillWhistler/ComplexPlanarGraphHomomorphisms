module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuVirtualEqualityResource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRatioTwoUnaryExtension

/-!
# Projective tableau hardness with a finite-order virtual EQ₂

The temporary copy connector and unit marker are both eliminated
by paid physical queries. The symmetric ternary-unary encoded hard
seed and the finite-order Gram law remain explicit premises.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

/-- Exact physical data for eliminating a temporarily named right
EQ₂ from this fixed original presentation. -/
structure CaiFuFiniteOrderGramResource (P : Presentation 2) where
  right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)
  binary : Fin 2 → Fin 2 → P.K
  table : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v
  markers : List Unit
  scalar : P.K
  scalarNonzero : scalar ≠ 0
  power : (caiFuBinaryLeftGramMatrix P binary) ^
      (markers.length + 1) =
      scalar • (1 : Matrix (Fin 2) (Fin 2) P.K)

end SymPlGH.Bridge
