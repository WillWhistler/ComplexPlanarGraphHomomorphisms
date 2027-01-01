module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomEdgeProgram
public import PlanarHom.LocalUnaryRecode

/-!
# Official checked graph query from a source mixed-code word

The source's physical unary vertex markers and ordered edge occurrences are
converted into the exact public complexity bit encoding of a local graph
CSP query. The final check uses the source promise only to attach the local
well-formedness proof; it does not hide a normalization or a costed operation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixPlanarHomQueryProgram.U := unaryNatBitEncoding
open GraphMatrixPlanarHomQueryProgram
abbrev GraphMatrixPlanarHomQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixPlanarHomQueryProgram.E := listBitEncoding C
abbrev GraphMatrixPlanarHomQueryProgram.Fields := prodBitEncoding U E
abbrev GraphMatrixPlanarHomQueryProgram.Raw := RawInstance.complexityBitEncoding

/-- Costed source projection followed by the linear unary-format converter. -/
noncomputable def mixedVertexCountProgram :
    Program MixedCode ℕ MixedCode.encoding.toFinEncoding U := by
  have h := MixedCode.fp_vertices.comp PlanarHom.LocalUnaryRecode.fp_recode
  exact h.toLocalProgram U (fun _ => rfl)

/-- `mixedVertexCountProgram` returns the number of vertices. -/
@[simp] theorem mixedVertexCountProgram_run (g : MixedCode) :
    mixedVertexCountProgram.run g = g.vertices := by
  have h := FP.toLocalProgram_run U
    (MixedCode.fp_vertices.comp PlanarHom.LocalUnaryRecode.fp_recode)
    (fun _ => rfl) g
  simpa [mixedVertexCountProgram] using h

/-- The local raw-instance serializer is precisely the displayed product
of its unary count and ordered framed constraint row. -/
noncomputable def rawGraphFromFieldsProgram :
    Program (ℕ × List RawConstraint) RawInstance Fields Raw := by
  have hpoly : PolytimeComputable Fields Raw
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity Fields).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawInstance.deserialise hpoly

@[simp] theorem rawGraphFromFieldsProgram_run
    (fields : ℕ × List RawConstraint) :
    rawGraphFromFieldsProgram.run fields =
      RawInstance.deserialise fields := by
  simp [rawGraphFromFieldsProgram]

/-- Complete raw graph printer on every source mixed code. It preserves
the source edge occurrence order and physically prints the vertex count. -/
noncomputable def mixedRawGraphProgram :
    Program MixedCode RawInstance
      MixedCode.encoding.toFinEncoding Raw :=
  rawGraphFromFieldsProgram.comp
    (mixedVertexCountProgram.fanout mixedEdgeConstraintsProgram)

/-- `mixedRawGraphProgram` computes the raw graph. -/
@[simp] theorem mixedRawGraphProgram_run (g : MixedCode) :
    mixedRawGraphProgram.run g = MixedCode.rawGraph g := by
  apply RawInstance.ext
  · simp [mixedRawGraphProgram, MixedCode.rawGraph,
      RawInstance.deserialise]
  · simp [mixedRawGraphProgram, MixedCode.rawGraph,
      RawInstance.deserialise]

/-- The official checked graph-CSP query writer on the promised one-matrix
source language. Its exact output bytes are the raw printer's bytes. -/
noncomputable def oneMatrixGraphQueryProgram :
    Program OneMatrixSourceCode Code
      oneMatrixSourceBitEncoding bitEncoding := by
  have hpoly : PolytimeComputable oneMatrixSourceBitEncoding
      bitEncoding oneMatrixGraphQuery := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := oneMatrixGraphQuery)
      (raw := mixedRawGraphProgram.polytime)
    · intro _; rfl
    · intro input
      rw [mixedRawGraphProgram_run]
      exact (MixedCode.toLocalCode_encoded_word
        input.val input.property).symm
  exact Program.ofPolytime _ _ oneMatrixGraphQuery hpoly

/-- The one-matrix query program writes the graph query. -/
@[simp] theorem oneMatrixGraphQueryProgram_run
    (input : OneMatrixSourceCode) :
    oneMatrixGraphQueryProgram.run input =
      oneMatrixGraphQuery input := by
  simp [oneMatrixGraphQueryProgram]

/-- The machine's checked oracle query has exactly the source one-matrix
partition value under its promised input. -/
theorem oneMatrixGraphQueryProgram_value
    {R : Type} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (input : OneMatrixSourceCode) :
    value M (oneMatrixGraphQueryProgram.run input) =
      input.val.evaluate input.property (fun _ => M)
        (fun i : Fin 0 => i.elim0) (fun _ => 1) := by
  rw [oneMatrixGraphQueryProgram_run]
  exact MixedCode.toLocalCode_value M input.val input.property

end SymPlGH.Problem.GraphMatrix
