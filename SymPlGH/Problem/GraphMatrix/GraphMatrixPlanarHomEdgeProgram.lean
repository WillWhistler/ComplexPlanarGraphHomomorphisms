module

public import PlanarHom.LocalProgramBridge
public import PlanarHom.LocalListRecode
public import PlanarHom.ListMapMachines
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomMixedRawPrinter
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Costed edge-occurrence printer for source graph codes

The source list carries edge triples `(first, second, label)` with its own
framing. The local query stores one binary constraint per edge occurrence.
This program extracts both endpoint words using source machines, prints the
local constraint encoding, maps the printer over all source edge frames, and
converts the resulting source list framing to the local list framing.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixPlanarHomEdgeProgram.SourceNat := PlanarHom.Complexity.BitEncoding.nat
open GraphMatrixPlanarHomEdgeProgram
abbrev GraphMatrixPlanarHomEdgeProgram.SourcePair := SourceNat.prod SourceNat
abbrev GraphMatrixPlanarHomEdgeProgram.SourceEdge := SourceNat.prod SourcePair
abbrev SourceEdges := SourceEdge.list
abbrev GraphMatrixPlanarHomEdgeProgram.N := natBitEncoding
abbrev GraphMatrixPlanarHomEdgeProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixPlanarHomEdgeProgram.RawFields := prodBitEncoding N (listBitEncoding N)

theorem GraphMatrixPlanarHomEdgeProgram.sourceNat_sameWords (n : ℕ) :
    SourceNat.encode n = N.encode n := rfl

theorem first_endpoint_fp :
    FP SourceEdge SourceNat (fun edge : ℕ × (ℕ × ℕ) => edge.1) :=
  PlanarHom.Complexity.PairProjectionMachines.fp_fst SourceNat SourcePair

theorem second_endpoint_fp :
    FP SourceEdge SourceNat (fun edge : ℕ × (ℕ × ℕ) => edge.2.1) := by
  have houter := PlanarHom.Complexity.PairProjectionMachines.fp_snd
    SourceNat SourcePair
  have hinner := PlanarHom.Complexity.PairProjectionMachines.fp_fst
    SourceNat SourceNat
  simpa only [Function.comp_def] using houter.comp hinner

/-- Source-paid projection of the first binary-scope variable. -/
noncomputable def firstEndpointProgram :
    Program (ℕ × (ℕ × ℕ)) ℕ SourceEdge.toFinEncoding N :=
  first_endpoint_fp.toLocalProgram N sourceNat_sameWords

/-- Source-paid projection of the second binary-scope variable. -/
noncomputable def secondEndpointProgram :
    Program (ℕ × (ℕ × ℕ)) ℕ SourceEdge.toFinEncoding N :=
  second_endpoint_fp.toLocalProgram N sourceNat_sameWords

/-- The pair of endpoints is printed in the local ordered-scope format. -/
noncomputable def edgeScopeProgram :
    Program (ℕ × (ℕ × ℕ)) (List ℕ)
      SourceEdge.toFinEncoding (listBitEncoding N) :=
  listFixedPrograms SourceEdge.toFinEncoding N
    [firstEndpointProgram, secondEndpointProgram]

/-- The scope of an edge lists its two endpoints. -/
@[simp] theorem edgeScopeProgram_run (edge : ℕ × (ℕ × ℕ)) :
    edgeScopeProgram.run edge = [edge.1, edge.2.1] := by
  simp [edgeScopeProgram, firstEndpointProgram,
    secondEndpointProgram]

/-- Printing a raw constraint from its displayed label and ordered scope
does not change the underlying product codeword. -/
noncomputable def GraphMatrixPlanarHomEdgeProgram.rawConstraintFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint RawFields C := by
  have hpoly : PolytimeComputable RawFields C
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity RawFields).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

@[simp] theorem GraphMatrixPlanarHomEdgeProgram.rawConstraintFromFieldsProgram_run
    (fields : ℕ × List ℕ) :
    rawConstraintFromFieldsProgram.run fields =
      RawConstraint.deserialise fields := by
  simp [rawConstraintFromFieldsProgram]

/-- One literal source edge occurrence becomes one local label-zero binary
constraint; its endpoints and occurrence position are preserved. -/
noncomputable def edgeConstraintProgram :
    Program (ℕ × (ℕ × ℕ)) RawConstraint
      SourceEdge.toFinEncoding C := by
  let zeroLabel := constant SourceEdge.toFinEncoding N 0
  exact rawConstraintFromFieldsProgram.comp
    (zeroLabel.fanout edgeScopeProgram)

/-- An edge becomes the label-zero constraint on its two endpoints. -/
@[simp] theorem edgeConstraintProgram_run (edge : ℕ × (ℕ × ℕ)) :
    edgeConstraintProgram.run edge =
      { label := 0, scope := [edge.1, edge.2.1] } := by
  simp [edgeConstraintProgram, RawConstraint.deserialise]

private theorem edge_constraint_fp :
    FP SourceEdge (BitEncoding.ofLocal C)
      (fun edge : ℕ × (ℕ × ℕ) =>
        ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) := by
  have h := edgeConstraintProgram.polytime
  have heq : edgeConstraintProgram.run =
      (fun edge : ℕ × (ℕ × ℕ) =>
        ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) :=
    funext edgeConstraintProgram_run
  rw [heq] at h
  exact h

theorem edge_list_fp :
    FP SourceEdges ((BitEncoding.ofLocal C).list)
      (fun edges : List (ℕ × (ℕ × ℕ)) =>
        edges.map fun edge =>
          ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) :=
  PlanarHom.ListMapMachines.fp_map SourceEdge
    (BitEncoding.ofLocal C) _ edge_constraint_fp

/-- Costed printer from the source's framed edge-occurrence list to the
local framed raw-constraint row. -/
noncomputable def edgeConstraintsProgram :
    Program (List (ℕ × (ℕ × ℕ))) (List RawConstraint)
      SourceEdges.toFinEncoding (listBitEncoding C) := by
  have h := edge_list_fp.comp
    (PlanarHom.LocalListRecode.fp_recode (BitEncoding.ofLocal C))
  have hpoly : PolytimeComputable SourceEdges.toFinEncoding
      (listBitEncoding C)
      (fun edges : List (ℕ × (ℕ × ℕ)) =>
        edges.map fun edge =>
          ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) := by
    have hraw : PolytimeComputable SourceEdges.toFinEncoding
        (PlanarHom.LocalListRecode.localListEncoding
          (BitEncoding.ofLocal C)).toFinEncoding
        (fun edges : List (ℕ × (ℕ × ℕ)) =>
          edges.map fun edge =>
            ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) := by
      change PolytimeComputable SourceEdges.toFinEncoding
        (PlanarHom.LocalListRecode.localListEncoding
          (BitEncoding.ofLocal C)).toFinEncoding
        (fun edges : List (ℕ × (ℕ × ℕ)) =>
          edges.map fun edge =>
            ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) at h
      exact h
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun edges : List (ℕ × (ℕ × ℕ)) =>
        edges.map fun edge =>
          ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint))
      (raw := hraw)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- Every edge becomes the label-zero constraint on its two endpoints. -/
@[simp] theorem edgeConstraintsProgram_run
    (edges : List (ℕ × (ℕ × ℕ))) :
    edgeConstraintsProgram.run edges =
      edges.map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint) := by
  simp [edgeConstraintsProgram]

/-- Extract the physical edge list from a complete source mixed code,
then print all local binary constraints in its original occurrence order. -/
noncomputable def mixedEdgeConstraintsProgram :
    Program MixedCode (List RawConstraint)
      MixedCode.encoding.toFinEncoding (listBitEncoding C) := by
  let edges : Program MixedCode (List (ℕ × (ℕ × ℕ)))
      MixedCode.encoding.toFinEncoding SourceEdges.toFinEncoding :=
    MixedCode.fp_edges.toLocalProgram SourceEdges.toFinEncoding (fun _ => rfl)
  exact edgeConstraintsProgram.comp edges

/-- Every edge of the mixed code becomes the label-zero constraint on its two endpoints. -/
@[simp] theorem mixedEdgeConstraintsProgram_run (g : MixedCode) :
    mixedEdgeConstraintsProgram.run g =
      g.edges.map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint) := by
  have h := FP.toLocalProgram_run SourceEdges.toFinEncoding
    MixedCode.fp_edges (fun _ => rfl) g
  simpa [mixedEdgeConstraintsProgram] using congrArg
    (fun edges : List (ℕ × (ℕ × ℕ)) =>
      edges.map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) h

end SymPlGH.Problem.GraphMatrix
