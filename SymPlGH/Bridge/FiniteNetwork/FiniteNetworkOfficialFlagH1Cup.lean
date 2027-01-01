module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkMapCornerIncidence
public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundPoint

public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
/-!
# Exactness on a supported section implies cup-nullity

The finite network map presentation gives ordered vertices and edge
endpoints to the official flag complex. A supported labelling selects
one local tuple at each occurrence, producing a point-mass two-cycle.
If every one-cocycle agrees with a zero-cochain coboundary on the
triangles carrying this cycle, its cup pairing vanishes. Alternative
tuple triangles and unused formal edges are outside the hypothesis.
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
