module

public import SymPlGH.Paper.Witnesses.OneFaceEmbedStatement

/-!
# The component records in polynomial time

The input word of a plane graph is read as its mixed occurrence code; the
component machine of `PlanarHom` lists the vertex lists of the components and
extracts each component; the label-free edge list and the rows of the
left-right planarity test are computed for each.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PlanarityLRRawConstraints PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityRotationCode

abbrev OneFaceEmbedProgram.N := BitEncoding.nat
open OneFaceEmbedProgram
abbrev OneFaceEmbedProgram.B := BitEncoding.bool

/-- The mixed occurrence code of a plane input is read from its input word. -/
theorem fp_inputMixedCode :
    FP SymPlGH.GHStatement.publicInputBits MixedCode.encoding
      (fun input : PlaneGraphInput => input.val.toPlanarHomMixedCode) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      SymPlGH.GHStatement.publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hgraph : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput MixedCode.encoding.encode
      (fun input : PlaneGraphInput => input.val.toPlanarHomMixedCode)) := by
    obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro input
    simpa only [encodePlaneGraphInput, id_eq] using machine.outputsFun input.val
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hunbit hgraph

/-- The rows of the left-right planarity test. -/
theorem fp_embedRows : FP MixedCode.encoding (N.prod B).list.list embedRows := by
  let bits := fp_decideAligned.comp (fp_snd B B.list)
  let context := (fp_id MixedCode.encoding).pair bits
  have range : FP BitEncoding.unaryNat N.list List.range :=
    (PlanarHom.UnaryRangeMachines.fp_range.comp
      (PlanarHom.ListReverseMachines.fp_reverse N)).congr (fun n => by simp)
  let vertices := MixedCode.fp_vertices.comp range
  exact ((context.pair vertices).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext graphBitsCode N dartCode.list _
      fp_directRow)).congr fun c => rfl

/-- The label-free edge list of a mixed code. -/
theorem fp_mixedGraphCodeEdges :
    FP MixedCode.encoding (N.prod N).list (fun c => (mixedGraphCode c).edges) := by
  have hproj : FP (N.prod (N.prod N)) (N.prod N) (fun e : ℕ × (ℕ × ℕ) => (e.1, e.2.1)) :=
    (fp_fst N (N.prod N)).pair ((fp_snd N (N.prod N)).comp (fp_fst N N))
  exact (MixedCode.fp_edges.transportOutput (fun _ => rfl)).comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ hproj)

/-- The record of one vertex list. -/
theorem fp_componentRecord :
    FP (MixedCode.encoding.prod N.list) componentRecordBits (fun p => componentRecord p.1 p.2) := by
  have hx := fp_snd MixedCode.encoding N.list
  have hn := hx.comp (PlanarHom.ListUnaryLengthMachine.fp_length N)
  have hc := PlanarHom.GraphComponentMachines.fp_extract
  have he := hc.comp fp_mixedGraphCodeEdges
  have hr := hc.comp fp_embedRows
  exact hx.pair (hn.pair (he.pair hr))

/-- **The component records are computed in polynomial time.** -/
theorem fp_componentRecords :
    FP SymPlGH.GHStatement.publicInputBits componentRecordBits.list componentRecords := by
  have h := ((fp_id MixedCode.encoding).pair PlanarHom.GraphComponentMachines.fp_parts).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext MixedCode.encoding N.list
      componentRecordBits _ fp_componentRecord)
  exact fp_inputMixedCode.comp h

end SymPlGH.Paper.Witnesses
