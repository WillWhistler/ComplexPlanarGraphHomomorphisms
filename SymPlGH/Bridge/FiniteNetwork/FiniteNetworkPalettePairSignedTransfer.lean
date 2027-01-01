module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairWireLabels
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairCupCriterion

/-!
# Signed chain transfer to the fixed palette pair template

The official map preserves the physical orientation sign. Thus a
nonnegative local tuple weighting pushes to a chain whose coefficients
are nonnegative after the palette orientation correction. This is the
positivity premise for the fixed-template cup criterion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkPalettePairWireLabels

namespace FiniteNetworkPalettePairSignedTransfer


noncomputable abbrev Source_finiteNetworkPalettePairSignedTransfer {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkPalettePairSignedTransfer {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkPalettePairSignedTransfer P tables input)

private noncomputable abbrev LP {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairSignedTransfer P tables input)) :=
  V.tupleTable.basicLP

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairSignedTransfer P tables input)}

end FiniteNetworkPalettePairSignedTransfer

end SymPlGH.Bridge
