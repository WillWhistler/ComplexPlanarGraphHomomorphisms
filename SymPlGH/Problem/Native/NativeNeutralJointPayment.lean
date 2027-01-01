module

public import SymPlGH.Problem.Native.NativeNeutralMarkedTemplate

/-!
# Joint payment of two actual native returns

Both fixed returns may be used on any allowed occurrence of a
plane multigraph. Substitution preserves the shared terminals
and copies all private marks and incidence residues.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {l r h : ℕ} {P : Presentation l r} {R : ResiduePalette P} {firstSide secondSide : Bool}

private abbrev fieldBits (P : Presentation l r) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted.NativeNeutralReturn
