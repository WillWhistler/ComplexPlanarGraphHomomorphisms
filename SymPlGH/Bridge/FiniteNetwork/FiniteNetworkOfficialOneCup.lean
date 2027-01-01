module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialClosedReducedDomains
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCheckedOneCupFinite

/-!
# Direct one-witness cup readout on an official closed input

The official bipartite input and a supplied physical reduced-domain
table print a closed shape, flat tuple source and one feasible native
cup point. The source's exact validity check is a separate costed
Boolean program. The answer does not claim maximal tuple support.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteNetworkOfficialOneCup.Domains := List Unit × List (List (List ℕ))
open FiniteNetworkOfficialOneCup
abbrev FiniteNetworkOfficialOneCup.domainsEncoding : BitEncoding Domains :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding (listBitEncoding (listBitEncoding natBitEncoding)))

/-- One source-paid direct cup witness on the complete official input
and supplied local domain frames. -/
noncomputable def finiteNetworkOfficialOneCupProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × Domains) (Option (List ℚ))
      (prodBitEncoding (planeInputBitEncoding P) domainsEncoding)
      (optionBitEncoding (listBitEncoding ratBitEncoding)) :=
  finiteNetworkFlagRawCheckedOneCupProgram.comp
    (finiteNetworkOfficialReducedDomainsRawProgram P)

/-- The official one-cup program runs the checked one-cup program on the raw input. -/
@[simp] theorem finiteNetworkOfficialOneCupProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P × Domains) :
    (finiteNetworkOfficialOneCupProgram P).run input =
      finiteNetworkFlagRawCheckedOneCupProgram.run
        (finiteNetworkReducedDomainsRaw
          ((finiteNetworkOfficialReducedDomainsProgram P).run input)) := by
  simp [finiteNetworkOfficialOneCupProgram,
    finiteNetworkOfficialReducedDomainsRawProgram_run,
    finiteNetworkOfficialReducedDomainsProgram_run]

end SymPlGH.Bridge
