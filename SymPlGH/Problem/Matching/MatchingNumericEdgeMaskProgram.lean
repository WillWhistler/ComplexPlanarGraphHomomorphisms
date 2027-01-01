module

public import SymPlGH.Problem.Matching.MatchingNumericSkewMatrixProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Standard TM2 edge-weight masking

A physical Boolean list selects which labelled edge weights are kept.
Each omitted edge retains its endpoints and label position but receives
weight zero. Missing Boolean entries mean omission. This is the numeric
operation used by Pfaffian self-reduction.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingNumericEdgeMaskProgram := natBitEncoding
abbrev MatchingNumericEdgeMaskProgram.NN := prodBitEncoding N_matchingNumericEdgeMaskProgram N_matchingNumericEdgeMaskProgram
open MatchingNumericEdgeMaskProgram
abbrev MatchingNumericEdgeMaskProgram.B := boolBitEncoding
noncomputable abbrev MatchingNumericEdgeMaskProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding
noncomputable abbrev maskInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (listBitEncoding (edgeEncoding P))
    (listBitEncoding B)

/-- Keep the weight of an edge or set it to zero. -/
def numericMaskWeightedEdge
    {K : Type} [Zero K]
    (edge : NumericWeightedEdge K) (keep : Bool) :
    NumericWeightedEdge K :=
  (edge.1, if keep then edge.2 else 0)

/-- Mask the weights of a list of edges by a list of bits. -/
def numericMaskWeightedEdges
    {K : Type} [Zero K]
    (edges : List (NumericWeightedEdge K))
    (keep : List Bool) :
    List (NumericWeightedEdge K) :=
  edges.mapIdx fun index edge =>
    numericMaskWeightedEdge edge
      (keep[index]?.getD false)

/-- The polynomial-time program sending `(edge, keep)` to `numericMaskWeightedEdge edge keep`. -/
noncomputable def numericMaskWeightedEdgeProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (NumericWeightedEdge P.K × Bool)
      (NumericWeightedEdge P.K)
      (prodBitEncoding (edgeEncoding P) B)
      (edgeEncoding P) := by
  let edge : Program _ _
      (prodBitEncoding (edgeEncoding P) B)
      (edgeEncoding P) :=
    projectFirst (edgeEncoding P) B
  let keep : Program _ _
      (prodBitEncoding (edgeEncoding P) B) B :=
    projectSecond (edgeEncoding P) B
  let endpoints : Program _ _
      (prodBitEncoding (edgeEncoding P) B) NN :=
    (projectFirst NN P.bitEncoding).comp edge
  let weight : Program _ _
      (prodBitEncoding (edgeEncoding P) B)
      P.bitEncoding :=
    (projectSecond NN P.bitEncoding).comp edge
  let zero : Program _ _
      (prodBitEncoding (edgeEncoding P) B)
      P.bitEncoding :=
    constant (prodBitEncoding (edgeEncoding P) B)
      P.bitEncoding 0
  let masked : Program _ _
      (prodBitEncoding (edgeEncoding P) B)
      P.bitEncoding :=
    (selectByBool P.bitEncoding).comp
      (keep.fanout (weight.fanout zero))
  exact (endpoints.fanout masked).transport
    (fun input => numericMaskWeightedEdge input.1 input.2)
    (by intro input; cases input with
      | mk edge keep =>
          cases edge with
          | mk endpoints weight =>
              cases keep <;> rfl)

/-- Running `numericMaskWeightedEdgeProgram` on `(edge, keep)` returns `numericMaskWeightedEdge
    edge keep`. -/
@[simp] theorem numericMaskWeightedEdgeProgram_run
    {d : ℕ} (P : Presentation d)
    (edge : NumericWeightedEdge P.K) (keep : Bool) :
    (numericMaskWeightedEdgeProgram P).run
      (edge, keep) = numericMaskWeightedEdge edge keep := rfl

/-- Standard TM2 map over the complete edge list. -/
noncomputable def numericMaskWeightedEdgesProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (List (NumericWeightedEdge P.K) × List Bool)
      (List (NumericWeightedEdge P.K))
      (maskInputEncoding P)
      (listBitEncoding (edgeEncoding P)) :=
  ((mapFramedList (numericMaskWeightedEdgeProgram P)).comp
    (zipFramedListsWithDefault
      (edgeEncoding P) B false)).transport
        (fun input => numericMaskWeightedEdges input.1 input.2)
        (by
          intro input
          rcases input with ⟨edges, keep⟩
          simp [numericMaskWeightedEdges, mapFramedList_run,
            zipFramedListsWithDefault_run, List.mapIdx_eq_ofFn]
          funext i
          rfl)

/-- Running `numericMaskWeightedEdgesProgram` on `(edges, keep)` returns `numericMaskWeightedEdges
    edges keep`. -/
@[simp] theorem numericMaskWeightedEdgesProgram_run
    {d : ℕ} (P : Presentation d)
    (edges : List (NumericWeightedEdge P.K))
    (keep : List Bool) :
    (numericMaskWeightedEdgesProgram P).run
      (edges, keep) = numericMaskWeightedEdges edges keep := rfl

end SymPlGH.Problem.Matching
