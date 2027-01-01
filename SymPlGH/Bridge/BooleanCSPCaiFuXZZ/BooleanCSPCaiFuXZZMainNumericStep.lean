module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapNumericIncidence
public import SymPlGH.Complexity.Structured.Conditional

/-! One explicit numeric Fig. 3 append step for the XZZ main chain. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuXZZMainNumericStep.U := SymPlGH.unaryNatBitEncoding
open BooleanCSPCaiFuXZZMainNumericStep
abbrev BooleanCSPCaiFuXZZMainNumericStep.N := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZMainNumericStep.NN := SymPlGH.prodBitEncoding N N
abbrev BooleanCSPCaiFuXZZMainNumericStep.Row := SymPlGH.listBitEncoding NN
abbrev BooleanCSPCaiFuXZZMainNumericStep.Payload := SymPlGH.prodBitEncoding U Row

/-- The first two old vertices remain the exposed left pair. The old
right pair becomes the seam, and all other old vertices shift by two. -/
def xzzMainStepOldVertex (old : ℕ) : ℕ :=
  if old < 2 then old else old + 2

/-- After the appended device, the paper's original first pair is the
new exposed right pair, its second pair is the seam, and the ten
internal vertices follow the old graph. -/
def xzzMainStepNewVertex (oldVertices original : ℕ) : ℕ :=
  if original < 4 then original + 2 else oldVertices + original - 2

/-- Source-paid graph operation at the semantic level. The final
`18` rows are the exact ordered Fig. 3 edge roster. -/
def xzzMainStepNumericCode (old : GraphCode) : GraphCode where
  vertices := old.vertices + 12
  edges := (old.edges.map fun pair =>
      (xzzMainStepOldVertex pair.1,
        xzzMainStepOldVertex pair.2))
    ++ List.ofFn (fun edge : Fin 18 =>
      (xzzMainStepNewVertex old.vertices (xzzFig3SrcIndex edge).val,
        xzzMainStepNewVertex old.vertices (xzzFig3DstIndex edge).val))

noncomputable def xzzMainStepOldVertexProgram :
    Program ℕ ℕ N N := by
  let small := lessThan.comp
    ((Program.identity N).fanout (constant N N 2))
  let shifted := add.comp
    ((Program.identity N).fanout (constant N N 2))
  exact ((selectByBool N).comp
    (small.fanout ((Program.identity N).fanout shifted))).transport
      xzzMainStepOldVertex (by
        intro old
        simp [small, shifted, xzzMainStepOldVertex])

@[simp] theorem xzzMainStepOldVertexProgram_run (old : ℕ) :
    xzzMainStepOldVertexProgram.run old = xzzMainStepOldVertex old := rfl

noncomputable def xzzMainStepOldPairProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) NN NN :=
  (xzzMainStepOldVertexProgram.comp (projectFirst N N)).fanout
    (xzzMainStepOldVertexProgram.comp (projectSecond N N))

@[simp] theorem xzzMainStepOldPairProgram_run
    (pair : ℕ × ℕ) :
    xzzMainStepOldPairProgram.run pair =
      (xzzMainStepOldVertex pair.1,
        xzzMainStepOldVertex pair.2) := rfl

noncomputable def xzzMainStepNewVertexProgram :
    Program (ℕ × ℕ) ℕ (SymPlGH.prodBitEncoding U N) N := by
  let oldCount := projectFirst U N
  let originalProgram := projectSecond U N
  let oldBinary := unaryToBinary.comp oldCount
  let small := lessThan.comp
    (originalProgram.fanout (constant (SymPlGH.prodBitEncoding U N) N 4))
  let smallValue := add.comp
    (originalProgram.fanout (constant (SymPlGH.prodBitEncoding U N) N 2))
  let largeValue := subtract.comp
    ((add.comp (oldBinary.fanout originalProgram)).fanout
      (constant (SymPlGH.prodBitEncoding U N) N 2))
  exact ((selectByBool N).comp
    (small.fanout (smallValue.fanout largeValue))).transport
      (fun input => xzzMainStepNewVertex input.1 input.2) (by
        rintro ⟨oldVertices, original⟩
        simp [small, smallValue, largeValue,
          originalProgram, oldBinary, oldCount,
          xzzMainStepNewVertex])

@[simp] theorem xzzMainStepNewVertexProgram_run
    (oldVertices original : ℕ) :
    xzzMainStepNewVertexProgram.run (oldVertices, original) =
      xzzMainStepNewVertex oldVertices original := rfl

noncomputable def xzzMainStepDevicePairProgram :
    Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ)
      (SymPlGH.prodBitEncoding U NN) NN := by
  let oldCount := projectFirst U NN
  let pair := projectSecond U NN
  let first := (projectFirst N N).comp pair
  let second := (projectSecond N N).comp pair
  exact (xzzMainStepNewVertexProgram.comp (oldCount.fanout first)).fanout
    (xzzMainStepNewVertexProgram.comp (oldCount.fanout second))

@[simp] theorem xzzMainStepDevicePairProgram_run
    (oldVertices : ℕ) (pair : ℕ × ℕ) :
    xzzMainStepDevicePairProgram.run (oldVertices, pair) =
      (xzzMainStepNewVertex oldVertices pair.1,
        xzzMainStepNewVertex oldVertices pair.2) := rfl

def xzzFig3FixedEdgeRows : List (ℕ × ℕ) :=
  List.ofFn fun edge : Fin 18 =>
    ((xzzFig3SrcIndex edge).val, (xzzFig3DstIndex edge).val)

noncomputable def xzzMainStepNumericPayloadProgram :
    Program (ℕ × List (ℕ × ℕ)) (ℕ × List (ℕ × ℕ))
      Payload Payload := by
  let oldCount := projectFirst U Row
  let oldEdges := projectSecond U Row
  let newCount := addUnary.comp
    (oldCount.fanout (constant Payload U 12))
  let retained := (mapFramedList xzzMainStepOldPairProgram).comp oldEdges
  let appended := (retainedWordRow xzzMainStepDevicePairProgram).comp
    (oldCount.fanout (constant Payload Row xzzFig3FixedEdgeRows))
  let edges := (appendFramedList NN).comp (retained.fanout appended)
  exact newCount.fanout edges

@[simp] theorem xzzMainStepNumericPayloadProgram_run
    (vertices : ℕ) (edges : List (ℕ × ℕ)) :
    xzzMainStepNumericPayloadProgram.run (vertices, edges) =
      (vertices + 12,
        (edges.map fun pair =>
          (xzzMainStepOldVertex pair.1,
            xzzMainStepOldVertex pair.2))
        ++ List.ofFn (fun edge : Fin 18 =>
          (xzzMainStepNewVertex vertices (xzzFig3SrcIndex edge).val,
            xzzMainStepNewVertex vertices (xzzFig3DstIndex edge).val))) := by
  simp [xzzMainStepNumericPayloadProgram,
    xzzFig3FixedEdgeRows]

/-- One paid Fig. 3 append operation. It retains and renumbers all
old edge frames, then prints the fixed eighteen device rows. -/
noncomputable def xzzMainStepNumericCodeProgram :
    Program GraphCode GraphCode
      xzzCapNumericGraphEncoding xzzCapNumericGraphEncoding where
  run := xzzMainStepNumericCode
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun old : GraphCode => (old.vertices, old.edges))
      (function := xzzMainStepNumericCode)
      (raw := xzzMainStepNumericPayloadProgram.outputSize)
    · intro _; rfl
    · intro old
      rw [xzzMainStepNumericPayloadProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun old : GraphCode => (old.vertices, old.edges))
      (function := xzzMainStepNumericCode)
      (raw := xzzMainStepNumericPayloadProgram.polytime)
    · intro _; rfl
    · intro old
      rw [xzzMainStepNumericPayloadProgram_run]
      rfl

/-- The main step program computes one main step. -/
@[simp] theorem xzzMainStepNumericCodeProgram_run (old : GraphCode) :
    xzzMainStepNumericCodeProgram.run old =
      xzzMainStepNumericCode old := rfl

private theorem xzzFig3MainVertexIndex_succ_seam (n : ℕ)
    (port : Fin 2) :
    (xzzFig3MainVertexIndex (n + 1) (.inr (.inl port))).val =
      4 + port.val := by
  change 4 + (xzzFig3MainInternalIndex (n + 1) (.inl port)).val = _
  rw [xzzFig3MainInternalIndex_succ_seam]

private theorem xzzFig3MainVertexIndex_succ_old (n : ℕ)
    (old : XZZFig3MainInternal n) :
    (xzzFig3MainVertexIndex (n + 1) (.inr (.inr (.inl old)))).val =
      6 + (xzzFig3MainInternalIndex n old).val := by
  change 4 + (xzzFig3MainInternalIndex (n + 1)
    (.inr (.inl old))).val = _
  rw [xzzFig3MainInternalIndex_succ_old]
  omega

private theorem xzzFig3MainVertexIndex_succ_new (n : ℕ)
    (new : Fin 10) :
    (xzzFig3MainVertexIndex (n + 1) (.inr (.inr (.inr new)))).val =
      16 + 12 * n + new.val := by
  change 4 + (xzzFig3MainInternalIndex (n + 1)
    (.inr (.inr new))).val = _
  rw [xzzFig3MainInternalIndex_succ_new]
  omega

/-- Literal old-vertex renaming agrees with the recursive main-chain
vertex index at one append step. -/
theorem xzzFig3MainStep_oldVertex (n : ℕ)
    (old : (Bool × Fin 2) ⊕ XZZFig3MainInternal n) :
    (xzzFig3MainVertexIndex (n + 1)
      (xzzFourLeftEmbed old)).val =
      xzzMainStepOldVertex (xzzFig3MainVertexIndex n old).val := by
  cases old with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side with
      | false =>
          change (xzzFig3MainVertexIndex (n + 1)
            (.inl (false, port))).val = _
          rw [xzzFig3MainVertexIndex_corner,
            xzzFig3MainVertexIndex_corner]
          have hf : (finTwoEquiv.symm false).val = 0 := rfl
          rw [hf]
          unfold xzzMainStepOldVertex
          split_ifs <;> omega
      | true =>
          change (xzzFig3MainVertexIndex (n + 1)
            (.inr (.inl port))).val = _
          rw [xzzFig3MainVertexIndex_succ_seam,
            xzzFig3MainVertexIndex_corner]
          have ht : (finTwoEquiv.symm true).val = 1 := rfl
          rw [ht]
          unfold xzzMainStepOldVertex
          split_ifs <;> omega
  | inr inside =>
      change (xzzFig3MainVertexIndex (n + 1)
        (.inr (.inr (.inl inside)))).val = _
      rw [xzzFig3MainVertexIndex_succ_old,
        xzzFig3MainVertexIndex_internal]
      unfold xzzMainStepOldVertex
      split_ifs <;> omega

private def xzzFig3OriginalVertexIndex :
    (Bool × Fin 2) ⊕ Fin 10 → ℕ
  | .inl (false, port) => port.val
  | .inl (true, port) => 2 + port.val
  | .inr internal => 4 + internal.val

private theorem xzzFig3OriginalVertexIndex_readout (original : Fin 14) :
    xzzFig3OriginalVertexIndex (xzzFig3Vertex original) = original.val := by
  fin_cases original <;> decide

private theorem xzzFig3MainStep_newVertex_general (n : ℕ)
    (vertex : (Bool × Fin 2) ⊕ Fin 10) :
    (xzzFig3MainVertexIndex (n + 1)
      (xzzFourRightEmbed (xzzFourSwapVertex vertex))).val =
      xzzMainStepNewVertex (14 + 12 * n)
        (xzzFig3OriginalVertexIndex vertex) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side with
      | false =>
          change (xzzFig3MainVertexIndex (n + 1)
            (.inl (true, port))).val = _
          rw [xzzFig3MainVertexIndex_corner]
          have ht : (finTwoEquiv.symm true).val = 1 := rfl
          rw [ht]
          simp only [xzzFig3OriginalVertexIndex]
          unfold xzzMainStepNewVertex
          split_ifs <;> omega
      | true =>
          change (xzzFig3MainVertexIndex (n + 1)
            (.inr (.inl port))).val = _
          rw [xzzFig3MainVertexIndex_succ_seam]
          simp only [xzzFig3OriginalVertexIndex]
          unfold xzzMainStepNewVertex
          split_ifs <;> omega
  | inr internal =>
      change (xzzFig3MainVertexIndex (n + 1)
        (.inr (.inr (.inr internal)))).val = _
      rw [xzzFig3MainVertexIndex_succ_new]
      simp only [xzzFig3OriginalVertexIndex]
      unfold xzzMainStepNewVertex
      split_ifs <;> omega

/-- The printed Fig. 3 vertex renaming agrees with the exact
swapped device vertex in the recursive main chain. -/
theorem xzzFig3MainStep_newVertex (n : ℕ)
    (original : Fin 14) :
    (xzzFig3MainVertexIndex (n + 1)
      (xzzFourRightEmbed
        (xzzFourSwapVertex (xzzFig3Vertex original)))).val =
      xzzMainStepNewVertex (14 + 12 * n) original.val := by
  rw [xzzFig3MainStep_newVertex_general,
    xzzFig3OriginalVertexIndex_readout]

end SymPlGH.Bridge
