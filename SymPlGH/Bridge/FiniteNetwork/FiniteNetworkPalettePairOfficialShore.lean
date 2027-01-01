module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairCornerMap
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawFormula
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelled
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeTupleTable
/-!
# Palette shore at an official flag triangle

For the official closed bipartite shape, the canonical numeric wire
end side is the actual shore of the vertex at that end. Thus a pair
template coupon selected by the printed LP tuple has the shore used
by the source flag triangle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTriangleMap

namespace FiniteNetworkPalettePairOfficialShore

private noncomputable abbrev Source {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

private noncomputable abbrev Raw {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source P tables input)

private noncomputable abbrev LP {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw P tables input)) :=
  V.tupleTable.basicLP

end FiniteNetworkPalettePairOfficialShore

end SymPlGH.Bridge
