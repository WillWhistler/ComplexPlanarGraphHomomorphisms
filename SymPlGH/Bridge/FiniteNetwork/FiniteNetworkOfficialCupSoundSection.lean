module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkSelectedFlagSection
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
public import SymPlGH.Core.Finite.FiniteOrderedCupMap
public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundZeroDomain
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundConditional

/-!
# Cup soundness from physical-section cohomology

An official supported word selects one tuple at each occurrence and
therefore a signed two-cycle in the physical flag section. Exactness
of one-cocycles on that section makes its image in the full
tuple-labelled complex cup-null. This is the direct topology resource
for the official one-cup solver; the zero-domain branch is geometric
without a cohomology premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkOfficialCupSoundPoint
open FiniteNetworkPalettePairTriangleMap

private noncomputable abbrev Source {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

private noncomputable abbrev Raw {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source P tables input)

end SymPlGH.Bridge
