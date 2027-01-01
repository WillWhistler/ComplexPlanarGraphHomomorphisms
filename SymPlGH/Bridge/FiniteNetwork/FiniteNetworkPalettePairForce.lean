module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairSignedTransfer
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsRawFinite
/-!
# From selective triangle vanishing to a forced local tuple

At a positive-arity occurrence every raw tuple has a physical flag
triangle. This turns the palette pair criterion's triangle-wise zero
statement into a local tuple statement. The chosen base row must be a
printed row, and its printed index must be unique, as required for a
single coordinate to receive the full local mass.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkPalettePairWireLabels
open FiniteNetworkPalettePairSignedTransfer

namespace FiniteNetworkPalettePairForce

noncomputable abbrev Source_finiteNetworkPalettePairForce {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkPalettePairForce {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkPalettePairForce P tables input)

private noncomputable abbrev LP {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairForce P tables input)) :=
  V.tupleTable.basicLP

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairForce P tables input)}

end FiniteNetworkPalettePairForce

end SymPlGH.Bridge
