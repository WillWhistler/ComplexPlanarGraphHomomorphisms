module

public import SymPlGH.Problem.TwoSorted.TwoSortedNumericSwap
public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter
public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import PlanarHom.LocalProductRecode

/-!
# Public writer for the two-sorted shore swap

The numeric record has two unary shore counts and an ordered list of
binary endpoint pairs. The public writer serializes the exact nested
statement pairs after the numeric shore swap. The plane proof carries
no bytes.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev U := SymPlGH.unaryNatBitEncoding
private abbrev N := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N N
private abbrev LNN := SymPlGH.listBitEncoding NN
private abbrev SourceBits :=
  SymPlGH.prodBitEncoding U
    (SymPlGH.prodBitEncoding U LNN)

private abbrev publicUnaryBits :=
  SymPlGH.Bridge.bitizedEncoding
    encodeUnaryNat encodeUnaryNat_injective

private abbrev publicEdgeListBits :=
  SymPlGH.Bridge.bitizedEncoding
    (encodeList (encodePair encodeNat encodeNat))
    edgeCodeList_injective

private def innerWord (payload : ℕ × List (ℕ × ℕ)) :
    List Alphabet :=
  encodePair encodeUnaryNat
    (encodeList (encodePair encodeNat encodeNat)) payload

private theorem innerWord_injective : Function.Injective innerWord := by
  apply SymPlGH.Statement.encodePair_injective_of_noComma
    encodeUnaryNat
    (encodeList (encodePair encodeNat encodeNat))
    encodeUnaryNat_injective edgeCodeList_injective
  intro n hsymbol
  simp [encodeUnaryNat] at hsymbol

private abbrev publicInnerBits :=
  SymPlGH.Bridge.bitizedEncoding innerWord innerWord_injective

abbrev publicGraphBits_twoSortedPublicSwapWriter :=
  SymPlGH.Bridge.bitizedEncoding
    encodeGraphCode encodeGraphCode_injective

private theorem numericUnary_to_public :
    FP (BitEncoding.ofLocal U)
      (BitEncoding.ofLocal publicUnaryBits)
      (id : ℕ → ℕ) := by
  have hsource := PlanarHom.SourceUnaryRecode.fp_recode
  have hpublic : FP BitEncoding.unaryNat
      (BitEncoding.ofLocal publicUnaryBits) id :=
    ⟨PlanarCounting.Statement.ReverseUnary.writer⟩
  exact hsource.comp hpublic

private theorem numericEdgeList_to_public :
    FP (BitEncoding.ofLocal LNN)
      (BitEncoding.ofLocal publicEdgeListBits)
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
  have hsource := numericEdgeList_to_source
  have hpublic :=
    PlanarCounting.Statement.planarHomEdgeList_to_publicBitized_polytime
  simpa only [Function.comp_id] using hsource.comp hpublic

private def GraphCode.edgesProgram :
    Program GraphCode (List (ℕ × ℕ))
      graphNumericEncoding LNN where
  run := GraphCode.edges
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.edges)
      (raw := (((projectSecond U LNN).comp
        (projectSecond U (SymPlGH.prodBitEncoding U LNN))).outputSize))
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.edges)
      (raw := (((projectSecond U LNN).comp
        (projectSecond U (SymPlGH.prodBitEncoding U LNN))).polytime))
    · intro _; rfl
    · intro _; rfl

theorem numericGraph_to_publicBitized :
    FP (BitEncoding.ofLocal graphNumericEncoding)
      (BitEncoding.ofLocal publicGraphBits_twoSortedPublicSwapWriter)
      (id : GraphCode → GraphCode) := by
  let source := BitEncoding.ofLocal graphNumericEncoding
  let u := BitEncoding.ofLocal publicUnaryBits
  let e := BitEncoding.ofLocal publicEdgeListBits
  let i := BitEncoding.ofLocal publicInnerBits
  have hleft : FP source u GraphCode.leftVertices :=
    (FP.ofLocalProgram GraphCode.leftCountProgram).comp
      numericUnary_to_public
  have hright : FP source u GraphCode.rightVertices :=
    (FP.ofLocalProgram GraphCode.rightCountProgram).comp
      numericUnary_to_public
  have hedges : FP source e GraphCode.edges :=
    (FP.ofLocalProgram GraphCode.edgesProgram).comp
      numericEdgeList_to_public
  have hinnerComponents := hright.pair hedges
  have hinnerLocal := hinnerComponents.comp
    (PlanarHom.LocalProductRecode.fp_recode u e)
  have hinnerPair :
      FP (PlanarHom.LocalProductRecode.localProductEncoding u e) i
        (id : (ℕ × List (ℕ × ℕ)) → (ℕ × List (ℕ × ℕ))) := by
    let machine := SymPlGH.Bridge.RecoveryPairMachine.pairWitness
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro payload
    have h := machine.outputsFun
      (encodeUnaryNat payload.1,
        encodeList (encodePair encodeNat encodeNat) payload.2)
    have hin :
        (PlanarHom.LocalProductRecode.localProductEncoding u e).encode payload =
          SymPlGH.productFirstFrame
            (SymPlGH.Bridge.encodeAlphabetWord
              (encodeUnaryNat payload.1)) ++
          SymPlGH.Bridge.encodeAlphabetWord
            (encodeList (encodePair encodeNat encodeNat) payload.2) := rfl
    have hout : i.encode payload =
        SymPlGH.Bridge.encodeAlphabetWord
          (SymPlGH.Statement.encodePair id id
            (encodeUnaryNat payload.1,
              encodeList (encodePair encodeNat encodeNat) payload.2)) := rfl
    simpa only [BitEncoding.toFinEncoding, hin, hout, id_eq] using h
  have hinner : FP source i
      (fun graph : GraphCode => (graph.rightVertices, graph.edges)) := by
    simpa only [Function.comp_def, id_eq] using
      hinnerLocal.comp hinnerPair
  have houterComponents := hleft.pair hinner
  have houterLocal := houterComponents.comp
    (PlanarHom.LocalProductRecode.fp_recode u i)
  have houterPair :
      FP (PlanarHom.LocalProductRecode.localProductEncoding u i)
        (BitEncoding.ofLocal publicGraphBits_twoSortedPublicSwapWriter)
        (fun payload : ℕ × (ℕ × List (ℕ × ℕ)) =>
          (⟨payload.1, payload.2.1, payload.2.2⟩ : GraphCode)) := by
    let machine := SymPlGH.Bridge.RecoveryPairMachine.pairWitness
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro payload
    have h := machine.outputsFun
      (encodeUnaryNat payload.1, innerWord payload.2)
    have hin :
        (PlanarHom.LocalProductRecode.localProductEncoding u i).encode payload =
          SymPlGH.productFirstFrame
            (SymPlGH.Bridge.encodeAlphabetWord
              (encodeUnaryNat payload.1)) ++
          SymPlGH.Bridge.encodeAlphabetWord
            (innerWord payload.2) := rfl
    have hout :
        (BitEncoding.ofLocal publicGraphBits_twoSortedPublicSwapWriter).encode
          (⟨payload.1, payload.2.1, payload.2.2⟩ : GraphCode) =
        SymPlGH.Bridge.encodeAlphabetWord
          (SymPlGH.Statement.encodePair id id
            (encodeUnaryNat payload.1, innerWord payload.2)) := rfl
    simpa only [BitEncoding.toFinEncoding, hin, hout, id_eq] using h
  have h := houterLocal.comp houterPair
  apply h.congr
  intro graph
  cases graph
  rfl

/-- The numeric record writes the exact bitized two-sorted public word. -/
def GraphCode.numericToPublicProgram :
    Program GraphCode GraphCode graphNumericEncoding
      publicGraphBits_twoSortedPublicSwapWriter :=
  Program.ofPolytime _ _ id numericGraph_to_publicBitized

/-- The numeric-to-public program returns the graph code. -/
@[simp] theorem GraphCode.numericToPublicProgram_run (graph : GraphCode) :
    GraphCode.numericToPublicProgram.run graph = graph := rfl

/-- A plane two-sorted input writes the public word of its shore swap
with a standard polynomial-time bit machine. -/
def PlaneInput.swapShoresProgram :
    Program PlaneInput PlaneInput publicInputBits publicInputBits := by
  let raw := GraphCode.numericToPublicProgram.comp
    (GraphCode.swapNumericProgram.comp PlaneInput.publicToNumericProgram)
  exact {
    run := PlaneInput.swapShores
    outputSize := by
      apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
        (inputMap := id)
        (function := PlaneInput.swapShores)
        (raw := raw.outputSize)
      · intro _; rfl
      · intro input; rfl
    polytime := by
      apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
        (inputMap := id)
        (function := PlaneInput.swapShores)
        (raw := raw.polytime)
      · intro _; rfl
      · intro input; rfl
  }

/-- The swap program exchanges the shores of the input. -/
@[simp] theorem PlaneInput.swapShoresProgram_run (input : PlaneInput) :
    PlaneInput.swapShoresProgram.run input = input.swapShores := rfl

end
end SymPlGH.TwoSorted
