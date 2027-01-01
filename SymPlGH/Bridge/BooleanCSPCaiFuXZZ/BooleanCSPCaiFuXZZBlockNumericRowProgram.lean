module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockNumericCode
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-! A source-paid local row printer for XZZ edge-block substitution.
It maps every physical local block edge through one host-edge endpoint
pair and private-vertex base, preserving the local edge order. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuXZZBlockNumericRowProgram := SymPlGH.unaryNatBitEncoding
abbrev N_booleanCSPCaiFuXZZBlockNumericRowProgram := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZBlockNumericRowProgram.NN := SymPlGH.prodBitEncoding N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram
open BooleanCSPCaiFuXZZBlockNumericRowProgram
abbrev Row_booleanCSPCaiFuXZZBlockNumericRowProgram := SymPlGH.listBitEncoding NN
abbrev Retained_booleanCSPCaiFuXZZBlockNumericRowProgram := SymPlGH.prodBitEncoding U_booleanCSPCaiFuXZZBlockNumericRowProgram
  (SymPlGH.prodBitEncoding NN N_booleanCSPCaiFuXZZBlockNumericRowProgram)
abbrev EndpointInput := SymPlGH.prodBitEncoding U_booleanCSPCaiFuXZZBlockNumericRowProgram
  (SymPlGH.prodBitEncoding NN NN)

/-- The total numeric endpoint map is paid in standard TM2. The first
two local vertices select the two old endpoints; all remaining local
vertices receive their private occurrence-specific address. -/
noncomputable def xzzNumericBlockEndpointProgram :
    Program (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ℕ EndpointInput N_booleanCSPCaiFuXZZBlockNumericRowProgram := by
  let tail := projectSecond U_booleanCSPCaiFuXZZBlockNumericRowProgram (SymPlGH.prodBitEncoding NN NN)
  let hostCount := projectFirst U_booleanCSPCaiFuXZZBlockNumericRowProgram (SymPlGH.prodBitEncoding NN NN)
  let hostEdge := (projectFirst NN NN).comp tail
  let baseLocal := (projectSecond NN NN).comp tail
  let base := (projectFirst N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp baseLocal
  let localVertex := (projectSecond N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp baseLocal
  let first := (projectFirst N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp hostEdge
  let second := (projectSecond N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp hostEdge
  let zero := equal.comp (localVertex.fanout (constant EndpointInput N_booleanCSPCaiFuXZZBlockNumericRowProgram 0))
  let one := equal.comp (localVertex.fanout (constant EndpointInput N_booleanCSPCaiFuXZZBlockNumericRowProgram 1))
  let privateIndex := subtract.comp
    (localVertex.fanout (constant EndpointInput N_booleanCSPCaiFuXZZBlockNumericRowProgram 2))
  let privateVertex := add.comp
    ((add.comp ((unaryToBinary.comp hostCount).fanout base)).fanout
      privateIndex)
  let tailValue := (selectByBool N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp
    (one.fanout (second.fanout privateVertex))
  exact ((selectByBool N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp
    (zero.fanout (first.fanout tailValue))).transport
      (fun packet => xzzNumericBlockEndpoint packet.1
        packet.2.1 packet.2.2.1 packet.2.2.2) (by
        rintro ⟨hostVerticesValue, hostEdgeValue, privateBaseValue, localVertexValue⟩
        simp [tail, hostCount, hostEdge, baseLocal, base, localVertex,
          first, second, zero, one, privateIndex, privateVertex,
          tailValue, xzzNumericBlockEndpoint])

@[simp] theorem xzzNumericBlockEndpointProgram_run
    (hostVertices : ℕ) (hostEdge : ℕ × ℕ)
    (privateBase localVertex : ℕ) :
    xzzNumericBlockEndpointProgram.run
      (hostVertices, (hostEdge, (privateBase, localVertex))) =
        xzzNumericBlockEndpoint hostVertices hostEdge
          privateBase localVertex := rfl

abbrev BooleanCSPCaiFuXZZBlockNumericRowProgram.PairInput := SymPlGH.prodBitEncoding Retained_booleanCSPCaiFuXZZBlockNumericRowProgram NN

/-- One local block edge is rewritten with its original endpoint order. -/
noncomputable def xzzNumericBlockEdgeProgram :
    Program ((ℕ × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ))
      (ℕ × ℕ) PairInput NN := by
  let retained := projectFirst Retained_booleanCSPCaiFuXZZBlockNumericRowProgram NN
  let localEdge := projectSecond Retained_booleanCSPCaiFuXZZBlockNumericRowProgram NN
  let hostCount := (projectFirst U_booleanCSPCaiFuXZZBlockNumericRowProgram (SymPlGH.prodBitEncoding NN N_booleanCSPCaiFuXZZBlockNumericRowProgram)).comp retained
  let retainedTail := (projectSecond U_booleanCSPCaiFuXZZBlockNumericRowProgram (SymPlGH.prodBitEncoding NN N_booleanCSPCaiFuXZZBlockNumericRowProgram)).comp retained
  let hostEdge := (projectFirst NN N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp retainedTail
  let privateBase := (projectSecond NN N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp retainedTail
  let firstLocal := (projectFirst N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp localEdge
  let secondLocal := (projectSecond N_booleanCSPCaiFuXZZBlockNumericRowProgram N_booleanCSPCaiFuXZZBlockNumericRowProgram).comp localEdge
  let endpoint (localVertex : Program _ ℕ PairInput N_booleanCSPCaiFuXZZBlockNumericRowProgram) :=
    xzzNumericBlockEndpointProgram.comp
      (hostCount.fanout (hostEdge.fanout
        (privateBase.fanout localVertex)))
  exact ((endpoint firstLocal).fanout (endpoint secondLocal)).transport
    (fun packet => xzzNumericBlockEdge packet.1.1
      packet.1.2.1 packet.1.2.2 packet.2) (by
      rintro ⟨⟨hostVerticesValue, hostEdgeValue, privateBaseValue⟩, localEdgeValue⟩
      simp [endpoint, retained, localEdge, hostCount, retainedTail,
        hostEdge, privateBase, firstLocal, secondLocal,
        xzzNumericBlockEdge])

@[simp] theorem xzzNumericBlockEdgeProgram_run
    (hostVertices : ℕ) (hostEdge : ℕ × ℕ)
    (privateBase : ℕ) (localEdge : ℕ × ℕ) :
    xzzNumericBlockEdgeProgram.run
      ((hostVertices, (hostEdge, privateBase)), localEdge) =
        xzzNumericBlockEdge hostVertices hostEdge privateBase localEdge := rfl

/-- Preserve the entire ordered local block row, including repeated
edges and loops, while rewriting every endpoint. -/
noncomputable def xzzNumericBlockRowProgram :
    Program ((ℕ × ((ℕ × ℕ) × ℕ)) × List (ℕ × ℕ))
      (List (ℕ × ℕ))
      (SymPlGH.prodBitEncoding Retained_booleanCSPCaiFuXZZBlockNumericRowProgram Row_booleanCSPCaiFuXZZBlockNumericRowProgram) Row_booleanCSPCaiFuXZZBlockNumericRowProgram :=
  retainedWordRow xzzNumericBlockEdgeProgram

/-- The block row program places the local edges of a block on a host edge. -/
@[simp] theorem xzzNumericBlockRowProgram_run
    (hostVertices : ℕ) (hostEdge : ℕ × ℕ)
    (privateBase : ℕ) (localEdges : List (ℕ × ℕ)) :
    xzzNumericBlockRowProgram.run
      ((hostVertices, (hostEdge, privateBase)), localEdges) =
        localEdges.map
          (xzzNumericBlockEdge hostVertices hostEdge privateBase) := by
  simp [xzzNumericBlockRowProgram]

end SymPlGH.Bridge
