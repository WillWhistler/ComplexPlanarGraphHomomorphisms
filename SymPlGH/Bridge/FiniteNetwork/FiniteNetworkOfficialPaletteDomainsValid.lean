module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPaletteReducedDomainsFinite
public import SymPlGH.Bridge.Challenge.ChallengePaletteBipartite

/-!
# Validity of official palette reduced domains

The physical domain table supplies one local list per palette label. Every
official bipartite wire joins opposite vertex shores, so the generic
self-loop agreement condition has no case to check on these inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Composition with the checked native cup solver is polynomial time in
the official input word when the palette's reduced-domain table is fixed. -/
noncomputable def finiteNetworkFixedPaletteDomainsCupProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Program (PlaneInput P) (Option (List ℚ))
      (planeInputBitEncoding P)
      (optionBitEncoding (listBitEncoding ratBitEncoding)) :=
  finiteNetworkReducedDomainsCupProgram.comp
    (finiteNetworkFixedPaletteDomainsProgram P tables)

end SymPlGH.Bridge
