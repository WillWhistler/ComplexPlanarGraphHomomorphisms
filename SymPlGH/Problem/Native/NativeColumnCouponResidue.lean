module

public import SymPlGH.Problem.Native.NativeColumnCouponTemplate
public import PlanarHom.PlanarStretchDegree
public import SymPlGH.Problem.Native.NativeColumnBlockValue
public import SymPlGH.Problem.Native.NativeColumnCouponPlacement
public import SymPlGH.Problem.Local.LocalPeriodCorrection
public import SymPlGH.Problem.TwoSorted.TwoSortedEmptyFieldWriter
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import PlanarHom.GraphDegreeSemantics
/-!
# The local residue promise of a printed coupon query

Cross edges retain one copy. Every coupon adds the same multiple of the
given period at both endpoints and its private vertices. All vertices
remain anchored by the original forward edge label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators

private def terminalOrPrivateSide {n : ℕ} (src dst : Bool) : Bool ⊕ Fin n → Bool
  | .inl b => bif b then dst else src
  | .inr _ => false

end SymPlGH.TwoSorted.NativeColumnCoupon
