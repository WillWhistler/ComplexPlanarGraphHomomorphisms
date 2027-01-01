module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPublicParser
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import Mathlib.Tactic

/-!
# Checked pairing of a numbered graph's endpoint stream

The public graph parser prints an ordered list of numeric endpoints.
This standard TM2 parser reads adjacent endpoints as ordered pairs.
On an odd-length list it drops the last unmatched endpoint. Its
output length is therefore always `endpoints.length / 2`, paid for
by the physically framed input list. No vertex-bound check is needed
for this numeric step; typed graphs already carry bounded endpoints.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPublicParser

open SymPlGH.Complexity.Structured

abbrev N_numberedThreeColouringEndpointPairsProgram := natBitEncoding
abbrev NumberedThreeColouringEndpointPairsProgram.L := listBitEncoding N_numberedThreeColouringEndpointPairsProgram
open NumberedThreeColouringEndpointPairsProgram
abbrev NumberedThreeColouringEndpointPairsProgram.Pair := prodBitEncoding N_numberedThreeColouringEndpointPairsProgram N_numberedThreeColouringEndpointPairsProgram
abbrev NumberedThreeColouringEndpointPairsProgram.Pairs := listBitEncoding Pair
abbrev NumberedThreeColouringEndpointPairsProgram.Item := prodBitEncoding L N_numberedThreeColouringEndpointPairsProgram

/-- Total numeric interpretation of consecutive endpoint pairs.
A lone final endpoint contributes no pair. -/
def endpointPairs (endpoints : List ℕ) : List (ℕ × ℕ) :=
  (List.range (endpoints.length / 2)).map fun index =>
    (endpoints[2 * index]?.getD 0,
      endpoints[2 * index + 1]?.getD 0)

/-- Pairing an endpoint stream gives half as many pairs as there are endpoints. -/
@[simp] theorem endpointPairs_length (endpoints : List ℕ) :
    (endpointPairs endpoints).length = endpoints.length / 2 := by
  simp [endpointPairs]

/-- The empty endpoint stream gives no pairs. -/
@[simp] theorem endpointPairs_nil : endpointPairs [] = [] := rfl

/-- A single endpoint gives no pairs. -/
@[simp] theorem endpointPairs_singleton (first : ℕ) :
    endpointPairs [first] = [] := by simp [endpointPairs]

/-- Adjacent complete pairs are consumed in order. -/
theorem endpointPairs_cons_cons
    (first second : ℕ) (rest : List ℕ) :
    endpointPairs (first :: second :: rest) =
      (first, second) :: endpointPairs rest := by
  have hdiv : (first :: second :: rest).length / 2 =
      rest.length / 2 + 1 := by
    simp
    omega
  unfold endpointPairs
  rw [hdiv, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, Nat.zero_add,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1

/-- Read both entries at `2i` and `2i+1` from the retained framed
source list, using total default-zero lookup. -/
noncomputable def endpointPairAtProgram :
    Program (List ℕ × ℕ) (ℕ × ℕ) Item Pair := by
  let sourceProgram : Program (List ℕ × ℕ) (List ℕ) Item L :=
    projectFirst L N_numberedThreeColouringEndpointPairsProgram
  let position : Program (List ℕ × ℕ) ℕ Item N_numberedThreeColouringEndpointPairsProgram :=
    projectSecond L N_numberedThreeColouringEndpointPairsProgram
  let double : Program ℕ ℕ N_numberedThreeColouringEndpointPairsProgram N_numberedThreeColouringEndpointPairsProgram :=
    add.comp ((Program.identity N_numberedThreeColouringEndpointPairsProgram).fanout (Program.identity N_numberedThreeColouringEndpointPairsProgram))
  let first := (selectFramedListGetD N_numberedThreeColouringEndpointPairsProgram 0).comp
    ((double.comp position).fanout sourceProgram)
  let second := (selectFramedListGetD N_numberedThreeColouringEndpointPairsProgram 0).comp
    ((twoMulAddOne.comp position).fanout sourceProgram)
  exact (first.fanout second).transport
    (fun input =>
      (input.1[2 * input.2]?.getD 0,
        input.1[2 * input.2 + 1]?.getD 0))
    (by
      intro input
      rcases input with ⟨endpoints, index⟩
      simp [first, second, double, sourceProgram, position,
        Nat.two_mul])

/-- Running `endpointPairAtProgram` on `(endpoints, index)` returns `(endpoints[2 * index]?.getD 0,
    endpoints[2 * index + 1]?.getD 0)`. -/
@[simp] theorem endpointPairAtProgram_run
    (endpoints : List ℕ) (index : ℕ) :
    endpointPairAtProgram.run (endpoints, index) =
      (endpoints[2 * index]?.getD 0,
        endpoints[2 * index + 1]?.getD 0) := rfl

/-- Generate only the pair indices supported by the framed endpoint
list. A binary length alone is never expanded into a long output. -/
noncomputable def endpointPairIndicesProgram :
    Program (List ℕ) (List ℕ) L L :=
  (framedPrefixRange N_numberedThreeColouringEndpointPairsProgram).comp
    (((divTwo.comp (lengthFramedList N_numberedThreeColouringEndpointPairsProgram)).fanout
      (Program.identity L)))

/-- Running `endpointPairIndicesProgram` on `endpoints` returns `List.range (endpoints.length /
    2)`. -/
@[simp] theorem endpointPairIndicesProgram_run
    (endpoints : List ℕ) :
    endpointPairIndicesProgram.run endpoints =
      List.range (endpoints.length / 2) := by
  simp [endpointPairIndicesProgram, Nat.div_le_self]

/-- Checked standard TM2 from a framed endpoint stream to ordered
numeric endpoint pairs, with the odd-length convention above. -/
noncomputable def endpointPairsProgram :
    Program (List ℕ) (List (ℕ × ℕ)) L Pairs :=
  (retainedWordRow endpointPairAtProgram).comp
    ((Program.identity L).fanout endpointPairIndicesProgram)

/-- Running `endpointPairsProgram` on `endpoints` returns `endpointPairs endpoints`. -/
@[simp] theorem endpointPairsProgram_run
    (endpoints : List ℕ) :
    endpointPairsProgram.run endpoints = endpointPairs endpoints := by
  simp [endpointPairsProgram, endpointPairs]

/-- The complete public graph parser checks the unary count and
endpoint fields, then projects the endpoint stream and returns
ordered numeric edge pairs in one proof-carrying standard TM2. -/
noncomputable def graphEndpointPairsProgram :
    Program NumberedThreeColouringGraph (List (ℕ × ℕ))
      numberedThreeColouringBitEncoding Pairs :=
  endpointPairsProgram.comp
    ((projectSecond N_numberedThreeColouringEndpointPairsProgram L).comp graphFieldsParser)

/-- Running `graphEndpointPairsProgram` on `graph` returns `endpointPairs graph.numericEndpoints`. -/
@[simp] theorem graphEndpointPairsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphEndpointPairsProgram.run graph =
      endpointPairs graph.numericEndpoints := by
  simp [graphEndpointPairsProgram]

/-- Pairing the typed graph's canonical public endpoint stream
recovers the complete edge list in its original order and with
duplicate edges retained. -/
theorem endpointPairs_numericEndpoints
    (graph : NumberedThreeColouringGraph) :
    endpointPairs graph.numericEndpoints =
      graph.edges.map fun edge => (edge.1.val, edge.2.val) := by
  change endpointPairs
    (graph.edges.flatMap fun edge => [edge.1.val, edge.2.val]) = _
  induction graph.edges with
  | nil => simp
  | cons edge rest ih =>
      simpa [List.flatMap_cons, endpointPairs_cons_cons] using
        congrArg ((edge.1.val, edge.2.val) :: ·) ih

end SymPlGH.Problem.NumberedThreeColouringPublicParser
