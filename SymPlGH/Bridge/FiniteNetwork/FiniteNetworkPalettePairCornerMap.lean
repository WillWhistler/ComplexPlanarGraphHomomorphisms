module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCornerProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointFinite
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeTupleTable
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.CanonicalRotation

/-!
# Physical corner coordinates in the palette pair template

The official closed shape rotates its physical ports by cyclic
predecessor. Its following flag names the current physical port as a
corner; its preceding flag names the cyclic successor. The fixed
palette pair template uses the same convention.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open SymPlGH.Source

namespace FiniteNetworkPalettePairCornerMap

open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

noncomputable abbrev Source_finiteNetworkPalettePairCornerMap {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkPalettePairCornerMap {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkPalettePairCornerMap P tables input)

private noncomputable abbrev LP {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairCornerMap P tables input)) :=
  V.tupleTable.basicLP

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairCornerMap P tables input)}

end FiniteNetworkPalettePairCornerMap

end SymPlGH.Bridge
