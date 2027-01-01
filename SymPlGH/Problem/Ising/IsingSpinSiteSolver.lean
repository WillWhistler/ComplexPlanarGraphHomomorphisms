module

public import SymPlGH.Problem.Ising.IsingMaskedAlgorithm
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolverMachine
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProductRecode
public import PlanarHom.LocalProgramBridge
public import PlanarHom.ListMapMachines

/-!
# Costed incidence solver for requested spin sites

The Boolean Gaussian solver receives one target bit per
vertex and the ordered graph edge list. This module transports its
physical standard-TM2 program to the PlanarHom graph and list codecs.
The option result retains inconsistency explicitly.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH.Algorithm.Pfaffian

private abbrev sourceEdge :=
  BitEncoding.nat.prod BitEncoding.nat

private abbrev localNat :=
  SymPlGH.natBitEncoding

abbrev localBool :=
  SymPlGH.boolBitEncoding

private abbrev localEdge :=
  SymPlGH.prodBitEncoding localNat localNat

private abbrev localEdges :=
  SymPlGH.listBitEncoding localEdge

private abbrev localSites :=
  SymPlGH.listBitEncoding localBool

private abbrev localSolverInput :=
  SymPlGH.prodBitEncoding localSites localEdges

abbrev localSolverOutput :=
  SymPlGH.optionBitEncoding
    (SymPlGH.listBitEncoding localBool)

/-- The underlying pair and the physical local pair have the same
numbers, after a costed change of product framing. -/
private theorem fp_sourceEdge_to_local :
    FP sourceEdge (BitEncoding.ofLocal localEdge)
      (id : (ℕ × ℕ) → (ℕ × ℕ)) := by
  exact (PlanarHom.LocalProductRecode.fp_recode
    BitEncoding.nat BitEncoding.nat).transportOutput (fun _ => rfl)

/-- Convert the full ordered edge list into the local solver's
framed-list format, charging for every endpoint word. -/
private theorem fp_sourceEdges_to_local :
    FP sourceEdge.list (BitEncoding.ofLocal localEdges)
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
  let localPair := BitEncoding.ofLocal localEdge
  have hentry : FP sourceEdge.list localPair.list
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
    have h := PlanarHom.ListMapMachines.fp_map sourceEdge localPair id
      fp_sourceEdge_to_local
    simpa using h
  have hlist : FP localPair.list (BitEncoding.ofLocal localEdges)
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
    exact (PlanarHom.LocalListRecode.fp_recode localPair).transportOutput
      (fun _ => rfl)
  simpa only [Function.comp_id] using hentry.comp hlist

/-- The source Boolean list is recoded into the local solver's
framed-list format. -/
private theorem fp_sourceSites_to_local :
    FP BitEncoding.bool.list (BitEncoding.ofLocal localSites)
      (id : List Bool → List Bool) := by
  exact (PlanarHom.LocalListRecode.fp_recode BitEncoding.bool).transportOutput
    (fun values => by
      change (SymPlGH.listBitEncoding
          BitEncoding.bool.toFinEncoding).encode values =
        (SymPlGH.listBitEncoding localBool).encode values
      simpa using (SymPlGH.listBitEncoding_encode_map_of_encode_eq
        BitEncoding.bool.toFinEncoding localBool id
        (by intro value; rfl) values).symm)

/-- Total Gaussian incidence solve on a source graph and target row. -/
def graphSpinSitesSolver
    (input : GraphCode × List Bool) : Option (List Bool) :=
  solveNumericIncidenceParity input.2 input.1.edges

/-- The requested-site incidence solver has a standard polynomial-time
TM2 program from the source graph and Boolean-list encodings. -/
theorem fp_graphSpinSitesSolver :
    FP (GraphCode.encoding.prod BitEncoding.bool.list)
      (BitEncoding.ofLocal localSolverOutput)
      graphSpinSitesSolver := by
  let source := GraphCode.encoding.prod BitEncoding.bool.list
  let localSiteCode := BitEncoding.ofLocal localSites
  let localEdgeCode := BitEncoding.ofLocal localEdges
  have hg : FP source GraphCode.encoding Prod.fst :=
    fp_fst GraphCode.encoding BitEncoding.bool.list
  have hs : FP source BitEncoding.bool.list Prod.snd :=
    fp_snd GraphCode.encoding BitEncoding.bool.list
  have hsites : FP source localSiteCode (fun p => p.2) :=
    hs.comp fp_sourceSites_to_local
  have hedges : FP source localEdgeCode (fun p => p.1.edges) :=
    (hg.comp GraphCode.fp_edges).comp fp_sourceEdges_to_local
  have htuple : FP source (BitEncoding.ofLocal localSolverInput)
      (fun p => (p.2, p.1.edges)) := by
    have hpair := hsites.pair hedges
    exact (hpair.comp (PlanarHom.LocalProductRecode.fp_recode
      localSiteCode localEdgeCode)).transportOutput (fun _ => rfl)
  have hsolve : FP (BitEncoding.ofLocal localSolverInput)
      (BitEncoding.ofLocal localSolverOutput)
      (fun p : List Bool × List (ℕ × ℕ) =>
        solveNumericIncidenceParity p.1 p.2) := by
    have hbase := FP.ofLocalProgram solveNumericIncidenceParityProgram
    have hinput := hbase.transportInput
      (ea := BitEncoding.ofLocal localSolverInput) id (fun _ => rfl)
    have houtput := hinput.transportOutput (fun _ => rfl)
    exact houtput.congr (fun _ => rfl)
  exact (htuple.comp hsolve).congr (fun _ => rfl)

/-- A returned mask satisfies every requested vertex-incidence
equation, with loops contributing zero mod two. -/
theorem graphSpinSitesSolver_sound
    (graph : GraphCode) (sites mask : List Bool)
    (hresult : graphSpinSitesSolver (graph, sites) = some mask) :
    NumericIncidenceSolution sites graph.edges mask :=
  solveNumericIncidenceParity_sound sites graph.edges mask hresult

/-- Returning `none` means no ordered edge mask meets the requested
site parities. -/
theorem graphSpinSitesSolver_none
    (graph : GraphCode) (sites : List Bool)
    (hresult : graphSpinSitesSolver (graph, sites) = none) :
    ¬∃ mask, NumericIncidenceSolution sites graph.edges mask :=
  solveNumericIncidenceParity_none_no_solution sites graph.edges hresult

end SymPlGH.GHStatement
