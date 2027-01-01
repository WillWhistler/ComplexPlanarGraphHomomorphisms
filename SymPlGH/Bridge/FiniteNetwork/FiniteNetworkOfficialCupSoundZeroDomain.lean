module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundConditional
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagZeroLabelNullary
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeCupSolver
public import SymPlGH.Diagram.CodePairingWireEnumeration
public import Mathlib.Data.Finset.Card
/-!
# Official supported point mass at domain size zero

An assignment into the empty domain can exist only when the official
closed input has no ordered ports. Every supported local tuple is then
the empty row, and the zero-label raw decoder has no flag triangles.
The native cup equations are consequently vacuous.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkPalettePairForce

namespace FiniteNetworkOfficialCupSoundZeroDomain

private noncomputable abbrev Source (P : Presentation 0)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

private noncomputable abbrev Raw (P : Presentation 0)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source P tables input)

end FiniteNetworkOfficialCupSoundZeroDomain

end SymPlGH.Bridge
