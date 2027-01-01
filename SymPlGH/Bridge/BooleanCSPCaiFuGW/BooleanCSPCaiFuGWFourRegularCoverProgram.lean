module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZNumericGraphRecode
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Problem.Bipartite.BipartiteCompilerContext
public import PlanarHom.LocalUnaryRecode

/-!
# Paid edge-mask decoration for four-regular cover queries

The original vertices and edge occurrences retain their numbers.
Each selected occurrence has one new vertex and three appended edges,
in the order source half, destination half, loop. The mask is scanned
with the actual edge frames, then the retained row pays for all new vertices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity
open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

abbrev N_booleanCSPCaiFuGWFourRegularCoverProgram := SymPlGH.natBitEncoding
abbrev U_booleanCSPCaiFuGWFourRegularCoverProgram := SymPlGH.unaryNatBitEncoding
abbrev Pair_booleanCSPCaiFuGWFourRegularCoverProgram := ℕ × ℕ
abbrev BooleanCSPCaiFuGWFourRegularCoverProgram.PairBits := SymPlGH.prodBitEncoding N_booleanCSPCaiFuGWFourRegularCoverProgram N_booleanCSPCaiFuGWFourRegularCoverProgram
open BooleanCSPCaiFuGWFourRegularCoverProgram
abbrev BooleanCSPCaiFuGWFourRegularCoverProgram.RowBits := SymPlGH.listBitEncoding PairBits
abbrev BooleanCSPCaiFuGWFourRegularCoverProgram.BoolBits := SymPlGH.boolBitEncoding
abbrev BooleanCSPCaiFuGWFourRegularCoverProgram.MaskBits := SymPlGH.listBitEncoding BoolBits
abbrev BooleanCSPCaiFuGWFourRegularCoverProgram.InBits := SymPlGH.prodBitEncoding U_booleanCSPCaiFuGWFourRegularCoverProgram
  (SymPlGH.prodBitEncoding RowBits MaskBits)
abbrev OutBits := SymPlGH.prodBitEncoding U_booleanCSPCaiFuGWFourRegularCoverProgram RowBits

/-- The edges tagged with their mask bits. -/
def fourRegularCoverTaggedEdges (edges : List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) (mask : List Bool) :
    List (Pair_booleanCSPCaiFuGWFourRegularCoverProgram × Bool) :=
  edges.mapIdx fun i edge => (edge, mask[i]?.getD false)

/-- The edges selected by the mask. -/
def fourRegularCoverSelectedEdges (edges : List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) (mask : List Bool) : List Pair_booleanCSPCaiFuGWFourRegularCoverProgram :=
  ((fourRegularCoverTaggedEdges edges mask).filter Prod.snd).map Prod.fst

/-- The three new edges through a new vertex `base + index` for a selected edge. -/
def fourRegularCoverAppendAt (base index : ℕ) (edge : Pair_booleanCSPCaiFuGWFourRegularCoverProgram) : Fin 3 → Pair_booleanCSPCaiFuGWFourRegularCoverProgram :=
  ![(edge.1, base + index), (base + index, edge.2), (base + index, base + index)]

/-- The list of the three new edges for a selected edge. -/
def fourRegularCoverAppend (base index : ℕ) (edge : Pair_booleanCSPCaiFuGWFourRegularCoverProgram) : List Pair_booleanCSPCaiFuGWFourRegularCoverProgram :=
  List.ofFn (fourRegularCoverAppendAt base index edge)

/-- The graph code of the four-regular cover. -/
def fourRegularCoverNumericCode (old : GraphCode) (mask : List Bool) : GraphCode :=
  let selected := fourRegularCoverSelectedEdges old.edges mask
  { vertices := old.vertices + selected.length
    edges := old.edges ++
      (selected.mapIdx (fourRegularCoverAppend old.vertices)).flatten }

def selectMatchingPairs :
    Program (List Pair_booleanCSPCaiFuGWFourRegularCoverProgram × List Bool) (List Pair_booleanCSPCaiFuGWFourRegularCoverProgram)
      (SymPlGH.prodBitEncoding RowBits MaskBits) RowBits :=
  (mapFramedList (projectFirst PairBits BoolBits)).comp
    ((filterFramedList (projectSecond PairBits BoolBits)).comp
      (zipFramedListsWithDefault PairBits BoolBits false))

@[simp] theorem selectMatchingPairs_run (edges : List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) (mask : List Bool) :
    selectMatchingPairs.run (edges, mask) = fourRegularCoverSelectedEdges edges mask := by
  simp [selectMatchingPairs, fourRegularCoverSelectedEdges, fourRegularCoverTaggedEdges]
  rfl

abbrev AppendBits := SymPlGH.prodBitEncoding U_booleanCSPCaiFuGWFourRegularCoverProgram
  (SymPlGH.prodBitEncoding N_booleanCSPCaiFuGWFourRegularCoverProgram PairBits)

def matchingAppendProgram :
    Program (ℕ × (ℕ × Pair_booleanCSPCaiFuGWFourRegularCoverProgram)) (List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) AppendBits RowBits := by
  let indexed := projectSecond U_booleanCSPCaiFuGWFourRegularCoverProgram (SymPlGH.prodBitEncoding N_booleanCSPCaiFuGWFourRegularCoverProgram PairBits)
  let edge := (projectSecond N_booleanCSPCaiFuGWFourRegularCoverProgram PairBits).comp indexed
  let offset := (projectFirst N_booleanCSPCaiFuGWFourRegularCoverProgram PairBits).comp indexed
  let base := unaryToBinary.comp (projectFirst U_booleanCSPCaiFuGWFourRegularCoverProgram (SymPlGH.prodBitEncoding N_booleanCSPCaiFuGWFourRegularCoverProgram PairBits))
  let midpoint := add.comp (base.fanout offset)
  let src := (projectFirst N_booleanCSPCaiFuGWFourRegularCoverProgram N_booleanCSPCaiFuGWFourRegularCoverProgram).comp edge
  let dst := (projectSecond N_booleanCSPCaiFuGWFourRegularCoverProgram N_booleanCSPCaiFuGWFourRegularCoverProgram).comp edge
  exact listFixedPrograms AppendBits PairBits
    [src.fanout midpoint, midpoint.fanout dst, midpoint.fanout midpoint]

@[simp] theorem matchingAppendProgram_run (base index : ℕ) (edge : Pair_booleanCSPCaiFuGWFourRegularCoverProgram) :
    matchingAppendProgram.run (base, (index, edge)) =
      fourRegularCoverAppend base index edge := by
  simp [matchingAppendProgram, fourRegularCoverAppend, fourRegularCoverAppendAt,
    List.ofFn_succ]

def matchingDecorationPayloadProgram :
    Program (ℕ × (List Pair_booleanCSPCaiFuGWFourRegularCoverProgram × List Bool)) (ℕ × List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) InBits OutBits := by
  let old := projectFirst U_booleanCSPCaiFuGWFourRegularCoverProgram (SymPlGH.prodBitEncoding RowBits MaskBits)
  let rows := projectSecond U_booleanCSPCaiFuGWFourRegularCoverProgram (SymPlGH.prodBitEncoding RowBits MaskBits)
  let original := (projectFirst RowBits MaskBits).comp rows
  let selected := selectMatchingPairs.comp rows
  let vertices := addUnary.comp
    (old.fanout ((framedListLengthUnary PairBits).comp selected))
  let suffix := (flattenFramedList PairBits).comp
    ((indexedRetainedWordRow matchingAppendProgram).comp (old.fanout selected))
  exact vertices.fanout ((appendFramedList PairBits).comp (original.fanout suffix))

@[simp] theorem matchingDecorationPayloadProgram_run
    (vertices : ℕ) (edges : List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) (mask : List Bool) :
    matchingDecorationPayloadProgram.run (vertices, (edges, mask)) =
      let output := fourRegularCoverNumericCode ⟨vertices, edges⟩ mask
      (output.vertices, output.edges) := by
  simp [matchingDecorationPayloadProgram, fourRegularCoverNumericCode]

def matchingDecorationNumericProgram :
    Program (ℕ × (List Pair_booleanCSPCaiFuGWFourRegularCoverProgram × List Bool)) GraphCode InBits xzzCapNumericGraphEncoding where
  run input := fourRegularCoverNumericCode ⟨input.1, input.2.1⟩ input.2.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding (inputMap := id)
      (raw := matchingDecorationPayloadProgram.outputSize)
    · intro _; rfl
    · rintro ⟨vertices, edges, mask⟩
      rw [matchingDecorationPayloadProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := matchingDecorationPayloadProgram.polytime)
    · intro _; rfl
    · rintro ⟨vertices, edges, mask⟩
      rw [matchingDecorationPayloadProgram_run]
      rfl

open PlanarCounting.Statement (PlaneGraphInput)
open SymPlGH.GHStatement (publicInputBits publicMixedCode_fp publicEdges_fp)

abbrev BooleanCSPCaiFuGWFourRegularCoverProgram.PublicBits := publicInputBits.toFinEncoding

def publicVertexCountProgram : Program PlaneGraphInput ℕ PublicBits U_booleanCSPCaiFuGWFourRegularCoverProgram :=
  ((publicMixedCode_fp.comp MixedCode.fp_vertices).comp
    PlanarHom.LocalUnaryRecode.fp_recode).toLocalProgram U_booleanCSPCaiFuGWFourRegularCoverProgram (fun _ => rfl)

def publicEndpointPairsProgram : Program PlaneGraphInput (List Pair_booleanCSPCaiFuGWFourRegularCoverProgram) PublicBits RowBits := by
  let source := BitEncoding.nat.prod BitEncoding.nat
  let localPair := PlanarHom.LocalProductRecode.localProductEncoding BitEncoding.nat BitEncoding.nat
  have recodePairs := PlanarHom.ListMapMachines.fp_map source localPair id
    (PlanarHom.LocalProductRecode.fp_recode BitEncoding.nat BitEncoding.nat)
  have framed := (publicEdges_fp.comp recodePairs).comp
    (PlanarHom.LocalListRecode.fp_recode localPair)
  have exactPairs : FP publicInputBits (PlanarHom.LocalListRecode.localListEncoding localPair)
      (fun input : PlaneGraphInput => input.val.edges) :=
    framed.congr (by intro input; simp)
  exact exactPairs.toLocalProgram RowBits (fun _ => rfl)

/-- Print the complete numeric decoration from the public graph word
and a mask in its literal edge occurrence order. -/
def publicFourRegularCoverNumericProgram :
    Program (PlaneGraphInput × List Bool) GraphCode
      (SymPlGH.prodBitEncoding PublicBits MaskBits) xzzCapNumericGraphEncoding :=
  let source := projectFirst PublicBits MaskBits
  let mask := projectSecond PublicBits MaskBits
  matchingDecorationNumericProgram.comp
    ((publicVertexCountProgram.comp source).fanout
      ((publicEndpointPairsProgram.comp source).fanout mask))

/-- The four-regular cover program computes the numeric cover code. -/
@[simp] theorem publicFourRegularCoverNumericProgram_run
    (input : PlaneGraphInput) (mask : List Bool) :
    publicFourRegularCoverNumericProgram.run (input, mask) =
      fourRegularCoverNumericCode input.val.toPlanarHomCode mask := rfl

end

end SymPlGH.Bridge
