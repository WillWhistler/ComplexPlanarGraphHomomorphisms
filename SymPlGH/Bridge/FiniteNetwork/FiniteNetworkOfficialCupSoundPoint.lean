module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairForce
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
/-!
# The canonical BLP point of an official supported labelling

An exact palette support table prints the local tuple chosen by a
supported edge labelling exactly once at each occurrence. The chosen
rows have the same label at both ends of every wire. Thus their point
mass is a raw BLP point. Cup-nullity is a separate property of the
planar flag complex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkPalettePairWireLabels
open FiniteNetworkPalettePairForce

namespace FiniteNetworkOfficialCupSoundPoint

noncomputable abbrev Source_finiteNetworkOfficialCupSoundPoint {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkOfficialCupSoundPoint {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkOfficialCupSoundPoint P tables input)

private noncomputable abbrev LP {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkOfficialCupSoundPoint P tables input)) :=
  V.tupleTable.basicLP

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkOfficialCupSoundPoint P tables input)}

end FiniteNetworkOfficialCupSoundPoint

end SymPlGH.Bridge
