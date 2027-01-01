module

public import SymPlGH.Problem.Public.PublicActivePrintedSize
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawListProgram
public import PlanarHom.SourceListRecode
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.ListDecompositionMachines
public import PlanarHom.ListMapMachines

/-!
# Costed public graph word from a checked local binary graph code

The checked local code stores a unary vertex count and one binary scope
per edge occurrence. The program extracts the two scope entries and
prints the same ordered graph in the public GH encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.GraphMatrix

open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open PlanarCounting.Statement

private abbrev N := SymPlGH.natBitEncoding
private abbrev C := RawConstraint.bitEncoding
private abbrev R := RawInstance.complexityBitEncoding
private abbrev SourceNat := PlanarHom.Complexity.BitEncoding.nat
private abbrev SourceConstraint :=
  PlanarHom.Complexity.BitEncoding.ofLocal C
private abbrev SourcePair := SourceNat.prod SourceNat

/-- Read one binary scope as an endpoint pair. The default makes this a
total function on arbitrary raw constraints. -/
def rawBinaryEndpoints (item : RawConstraint) : ℕ × ℕ :=
  (item.scope.headD 0, item.scope.tail.headD 0)

/-- The numeric public graph decoded from a checked local graph code. -/
def Code.toPublicGraphCode (code : Code) :
    PlanarCounting.Statement.GraphCode where
  vertices := code.val.variableCount
  edges := code.val.constraints.map rawBinaryEndpoints

private theorem rawConstraint_scope_source :
    FP SourceConstraint SourceNat.list RawConstraint.scope := by
  have hscope : FP SourceConstraint
      (PlanarHom.Complexity.BitEncoding.ofLocal
        (SymPlGH.listBitEncoding SourceNat.toFinEncoding))
      RawConstraint.scope := by
    have h := FP.ofLocalProgram RawConstraint.scopeProgram
    exact h.transportOutput (by intro _; rfl)
  exact hscope.comp
    (PlanarHom.SourceListRecode.fp_recode SourceNat)

private theorem rawConstraint_endpoints_source :
    FP SourceConstraint SourcePair rawBinaryEndpoints := by
  have hscope := rawConstraint_scope_source
  have hfirst : FP SourceConstraint SourceNat
      (fun item : RawConstraint => item.scope.headD 0) :=
    hscope.comp
      (PlanarHom.ListDecompositionMachines.fp_headD SourceNat 0)
  have hsecond : FP SourceConstraint SourceNat
      (fun item : RawConstraint => item.scope.tail.headD 0) := by
    have htail := hscope.comp
      (PlanarHom.ListDecompositionMachines.fp_tail SourceNat 0)
    exact htail.comp
      (PlanarHom.ListDecompositionMachines.fp_headD SourceNat 0)
  exact (hfirst.pair hsecond).congr (by intro item; rfl)

private theorem rawInstance_to_sourceGraph :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal R)
      PlanarHom.Complexity.GraphCode.encoding
      (fun raw : RawInstance =>
        (⟨raw.variableCount,
          raw.constraints.map rawBinaryEndpoints⟩ :
          PlanarHom.Complexity.GraphCode)) := by
  have hvertices : FP
      (PlanarHom.Complexity.BitEncoding.ofLocal R)
      PlanarHom.Complexity.BitEncoding.unaryNat
      RawInstance.variableCount :=
    (FP.ofLocalProgram RawInstance.variableCountUnaryProgram).comp
      PlanarHom.SourceUnaryRecode.fp_recode
  have hconstraints : FP
      (PlanarHom.Complexity.BitEncoding.ofLocal R)
      SourceConstraint.list RawInstance.constraints := by
    have hlocal := FP.ofLocalProgram RawInstance.constraintsFrameProgram
    exact hlocal.comp
      (PlanarHom.SourceListRecode.fp_recode SourceConstraint)
  have hedges : FP
      (PlanarHom.Complexity.BitEncoding.ofLocal R)
      SourcePair.list
      (fun raw : RawInstance =>
        raw.constraints.map rawBinaryEndpoints) :=
    hconstraints.comp
      (PlanarHom.ListMapMachines.fp_map SourceConstraint SourcePair
        rawBinaryEndpoints rawConstraint_endpoints_source)
  have hfields := hvertices.pair hedges
  exact hfields.transportOutput (by intro _; rfl)

/-- Recode a checked local multigraph to the source's framed graph word. -/
theorem Code.toPlanarHomGraphCode_polytime :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal bitEncoding)
      PlanarHom.Complexity.GraphCode.encoding
      (fun code : Code =>
        (⟨code.val.variableCount,
          code.val.constraints.map rawBinaryEndpoints⟩ :
          PlanarHom.Complexity.GraphCode)) := by
  have hraw := FP.ofLocalProgram checkedRawGraphProgram
  exact hraw.comp rawInstance_to_sourceGraph

/-- The source graph recoder and the public GH word printer form one
standard polynomial-time conversion from checked local graph codes. -/
theorem Code.toPublicGraphCode_polytime :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal bitEncoding)
      (PlanarHom.Complexity.BitEncoding.ofLocal publicGraphBits)
      Code.toPublicGraphCode := by
  have h := Code.toPlanarHomGraphCode_polytime.comp
    planarHomGraph_to_publicBitized_polytime
  exact h.congr (by intro code; rfl)

/-- The checked code's raw constraints are precisely the ordered typed
edge list with label zero and two endpoint entries. -/
theorem Code.toPublicGraphCode_eq_edgeRow (code : Code) :
    code.toPublicGraphCode =
      { vertices := code.val.variableCount
        edges := (edgesOfCode code).map
          (fun edge => (edge.1.val, edge.2.val)) } := by
  have h := congrArg (fun source : Code => source.val.constraints)
    (ofEdges_edgesOfCode code)
  change (edgesOfCode code).map
    (fun edge =>
      ({ label := 0, scope := [edge.1.val, edge.2.val] } :
        RawConstraint)) = code.val.constraints at h
  simp [Code.toPublicGraphCode, ← h, rawBinaryEndpoints]

/-- A standard TM2 program writes the exact public graph word from the
checked local binary-CSP graph word. -/
noncomputable def Code.toPublicGraphCodeProgram :
    Program Code PlanarCounting.Statement.GraphCode
      bitEncoding publicGraphBits := by
  have hpoly : PolytimeComputable bitEncoding publicGraphBits
      Code.toPublicGraphCode := Code.toPublicGraphCode_polytime
  exact Program.ofPolytime _ _ Code.toPublicGraphCode hpoly

/-- `Code.toPublicGraphCodeProgram` computes `Code.toPublicGraphCode`. -/
@[simp] theorem Code.toPublicGraphCodeProgram_run
    (code : Code) :
    Code.toPublicGraphCodeProgram.run code =
      code.toPublicGraphCode := rfl

end SymPlGH.Problem.GraphMatrix

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix

/-- The costed local active printer followed by the public graph recoder. -/
noncomputable def publicPrintedActiveCodeProgram :
    Program PlaneGraphInput GraphCode
      publicInputBits.toFinEncoding publicGraphBits :=
  Code.toPublicGraphCodeProgram.comp publicActiveLocalCodeProgram

/-- The writer emits the exact ordered active public graph code. -/
@[simp] theorem publicPrintedActiveCodeProgram_run
    (input : PlaneGraphInput) :
    publicPrintedActiveCodeProgram.run input =
      publicPrintedActiveCode input := by
  change (publicActiveLocalCodeProgram.run input).toPublicGraphCode = _
  rw [Code.toPublicGraphCode_eq_edgeRow]
  exact (publicPrintedActiveCode_eq_localNumeric input).symm

/-- Attach the proved plane promise without changing the emitted graph
bytes. This is the source-paid ordered active public input writer. -/
noncomputable def publicPrintedActivePlaneInputProgram :
    Program PlaneGraphInput PlaneGraphInput
      publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding := by
  have hpoly : PolytimeComputable
      publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      publicPrintedActivePlaneInput := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := publicPrintedActivePlaneInput)
      (raw := publicPrintedActiveCodeProgram.polytime)
    · intro _; rfl
    · intro input
      rw [publicPrintedActiveCodeProgram_run]
      rfl
  exact Program.ofPolytime _ _ publicPrintedActivePlaneInput hpoly

/-- The public code program writes the printed active plane input of a local graph code. -/
@[simp] theorem publicPrintedActivePlaneInputProgram_run
    (input : PlaneGraphInput) :
    publicPrintedActivePlaneInputProgram.run input =
      publicPrintedActivePlaneInput input := rfl

/-- The machine output has no isolated vertices, including the empty
graph case. -/
theorem publicPrintedActivePlaneInputProgram_noIsolates
    (input : PlaneGraphInput) :
    Function.Surjective
      (endVertex
        ((publicPrintedActivePlaneInputProgram.run input).val.toGraph
          (Classical.choose
            (publicPrintedActivePlaneInputProgram.run input).property))) := by
  rw [publicPrintedActivePlaneInputProgram_run]
  exact publicPrintedActivePlaneInput_noIsolates input

/-- The source-paid isolate counter is the exact scalar correction
for the machine's plane-graph output. -/
theorem value_eq_publicPrintedActivePlaneInputProgram
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      (q : P.field.K) ^
        (publicActiveIsolateCountProgram.run input) *
      value P (publicPrintedActivePlaneInputProgram.run input) := by
  rw [publicPrintedActivePlaneInputProgram_run]
  exact value_eq_publicPrintedActivePlaneInput P input

end SymPlGH.GHStatement
