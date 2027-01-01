module

public import SymPlGH.Problem.Planar.PlanarHomReverseUnaryWriter
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import PlanarHom.LocalProductRecode

/-!
# Source graph code in the public GH word

The source graph code projects to its unary vertex row and edge list.
The two physical component writers produce bitized public words, the
checked statement-pair printer inserts brackets and comma, and the
alphabet decoder emits the literal public `Γ′` graph word.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

private noncomputable abbrev publicUnaryBits :=
  SymPlGH.Bridge.bitizedEncoding
    encodeUnaryNat encodeUnaryNat_injective

private noncomputable abbrev publicEdgeListBits :=
  SymPlGH.Bridge.bitizedEncoding
    (encodeList (encodePair encodeNat encodeNat))
    edgeCodeList_injective

/-- The public bit encoding of graph codes. -/
noncomputable abbrev publicGraphBits :=
  SymPlGH.Bridge.bitizedEncoding
    encodeGraphCode encodeGraphCode_injective

/-- The source's ordinary binary graph word physically writes the bitized
public graph word in standard polynomial time. -/
theorem planarHomGraph_to_publicBitized_polytime :
    FP PlanarHom.Complexity.GraphCode.encoding
      (BitEncoding.ofLocal publicGraphBits)
      GraphCode.ofPlanarHomCode := by
  let u := BitEncoding.ofLocal publicUnaryBits
  let e := BitEncoding.ofLocal publicEdgeListBits
  have hunary : FP BitEncoding.unaryNat u
      (id : ℕ → ℕ) := ⟨ReverseUnary.writer⟩
  have hedges : FP ((BitEncoding.nat.prod BitEncoding.nat).list) e
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) :=
    planarHomEdgeList_to_publicBitized_polytime
  have hvertices : FP PlanarHom.Complexity.GraphCode.encoding u
      (fun g => g.vertices) :=
    PlanarHom.Complexity.GraphCode.fp_vertices.comp hunary
  have hlist : FP PlanarHom.Complexity.GraphCode.encoding e
      (fun g => g.edges) :=
    PlanarHom.Complexity.GraphCode.fp_edges.comp hedges
  have hcomponents := hvertices.pair hlist
  have hlocal := hcomponents.comp
    (PlanarHom.LocalProductRecode.fp_recode u e)
  have hpair :
      FP (PlanarHom.LocalProductRecode.localProductEncoding u e)
        (BitEncoding.ofLocal publicGraphBits)
        (fun p : ℕ × List (ℕ × ℕ) =>
          (⟨p.1, p.2⟩ : GraphCode)) := by
    let machine := SymPlGH.Bridge.RecoveryPairMachine.pairWitness
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro p
    have h := machine.outputsFun
      (encodeUnaryNat p.1,
        encodeList (encodePair encodeNat encodeNat) p.2)
    have hin :
        (PlanarHom.LocalProductRecode.localProductEncoding u e).encode p =
        SymPlGH.productFirstFrame
          (SymPlGH.Bridge.encodeAlphabetWord (encodeUnaryNat p.1)) ++
        SymPlGH.Bridge.encodeAlphabetWord
          (encodeList (encodePair encodeNat encodeNat) p.2) := rfl
    have hout :
        (BitEncoding.ofLocal publicGraphBits).encode
          (⟨p.1, p.2⟩ : GraphCode) =
        SymPlGH.Bridge.encodeAlphabetWord
          (SymPlGH.Statement.encodePair id id
            (encodeUnaryNat p.1,
              encodeList (encodePair encodeNat encodeNat) p.2)) := by
      rfl
    simpa only [BitEncoding.toFinEncoding, hin, hout, id_eq] using h
  have h := hlocal.comp hpair
  apply h.congr
  intro g
  rfl

/-- The source's graph code is converted to the exact public GH graph
word by a standard polynomial-time TM2, including loops and isolates. -/
theorem planarHomGraph_to_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      PlanarHom.Complexity.GraphCode.encoding.encode
      encodeGraphCode GraphCode.ofPlanarHomCode) := by
  have hfirst := planarHomGraph_to_publicBitized_polytime
  have hsecond :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodeGraphCode encodeGraphCode_injective
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hfirst ⟨hsecond⟩
  simpa [BitEncoding.toFinEncoding, Function.comp_def] using h

end PlanarCounting.Statement
