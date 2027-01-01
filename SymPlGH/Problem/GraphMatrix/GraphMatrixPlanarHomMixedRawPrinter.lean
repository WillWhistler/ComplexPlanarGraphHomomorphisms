module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomMixedCode
public import SymPlGH.Encoding.Subtype

/-!
# Raw word printed for a one-matrix source code

The checked query's public word is determined by the source vertex count and
one label-zero binary constraint per source edge occurrence. This equation
is the target specification for a costed bit writer.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open PlanarHom.Complexity
open SymPlGH.Problem.CSP

/-- The typed promised input used by the one-matrix source theorem. -/
abbrev OneMatrixSourceCode := {g : MixedCode // g.Valid 1 0}

/-- The source's exact mixed-code word, restricted to valid one-matrix inputs. -/
noncomputable def oneMatrixSourceBitEncoding :
    SymPlGH.BitEncoding OneMatrixSourceCode :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (fun g => g.Valid 1 0)

/-- The source encoding encodes the underlying mixed code. -/
@[simp] theorem oneMatrixSourceBitEncoding_encode
    (input : OneMatrixSourceCode) :
    oneMatrixSourceBitEncoding.encode input =
      MixedCode.encoding.encode input.val :=
  rfl

/-- The checked local oracle query associated to a promised source word. -/
def oneMatrixGraphQuery (input : OneMatrixSourceCode) : Code :=
  MixedCode.toLocalCode input.val input.property

/-- The total raw graph query represented by a source mixed code. -/
def MixedCode.rawGraph (g : MixedCode) : RawInstance where
  variableCount := g.vertices
  constraints := g.edges.map fun edge =>
    { label := 0, scope := [edge.1, edge.2.1] }

/-- The raw graph of a mixed code has one constraint per edge. -/
@[simp] theorem MixedCode.rawGraph_constraintCount (g : MixedCode) :
    (rawGraph g).constraints.length = g.edges.length := by
  simp [rawGraph]

/-- On a valid one-matrix word, the checked query has this exact raw code. -/
theorem MixedCode.toLocalCode_val (g : MixedCode) (valid : g.Valid 1 0) :
    (toLocalCode g valid).val = rawGraph g := by
  apply RawInstance.ext
  · rfl
  · simp [toLocalCode, GraphCode.toLocalCode, ofEdges, rawGraph,
      sourceEdges, toGraphCode, List.map_ofFn]
    rw [← List.ofFn_getElem_eq_map g.edges
      (fun edge => ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint))]
    congr 1

/-- The query encoder prints precisely the raw graph word, with no hidden
normalization or reordered edge occurrences. -/
theorem MixedCode.toLocalCode_encoded_word
    (g : MixedCode) (valid : g.Valid 1 0) :
    bitEncoding.encode (toLocalCode g valid) =
      RawInstance.complexityBitEncoding.encode (rawGraph g) := by
  exact congrArg RawInstance.complexityBitEncoding.encode
    (toLocalCode_val g valid)

end SymPlGH.Problem.GraphMatrix
