module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundPoint
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialFlagH1Cup
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPaletteDomainsValid
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkMapCornerIncidence
public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCupPacketFinite
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCheckedCupDispatchFinite

/-!
# Conditional cup soundness of official supported labellings

The supported tuple point mass is already a raw BLP point. Its signed
flag chain is consequently a two-cycle. Exactness on the selected
sphere section makes that specific cycle cup-null in the full flag
complex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkOfficialCupSoundPoint

namespace FiniteNetworkOfficialCupSoundConditional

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

end FiniteNetworkOfficialCupSoundConditional

end SymPlGH.Bridge
