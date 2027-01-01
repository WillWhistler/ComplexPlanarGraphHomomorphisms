module

public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Bridge.Challenge.ChallengeNaturalListSerializer
public import SymPlGH.Bridge.ChallengeRecoveryPairMachine.Run
public import PlanarHom.LocalProductRecode

/-!
# Source endpoint pairs in the public graph word

The source edge endpoints are a binary product of two binary naturals.
Two checked natural recoders, the product-frame recoder and the physical
statement-pair writer print the exact bitized public endpoint pair.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

private noncomputable abbrev publicNaturalBits :=
  SymPlGH.Bridge.bitizedNaturalEncoding

noncomputable abbrev PlanarHomReverseEdgeWriter.publicEdgeBits :=
  SymPlGH.Bridge.bitizedEncoding
    (encodePair encodeNat encodeNat) edgeCode_injective
open PlanarHomReverseEdgeWriter

/-- A source binary endpoint pair is converted to the three-bit-coded
public bracketed endpoint pair by a standard polynomial-time TM2. -/
theorem planarHomEdge_to_publicBitized_polytime :
    FP (BitEncoding.nat.prod BitEncoding.nat)
      (BitEncoding.ofLocal publicEdgeBits)
      (id : (ℕ × ℕ) → (ℕ × ℕ)) := by
  let e := BitEncoding.ofLocal publicNaturalBits
  have hnat : FP BitEncoding.nat e (id : ℕ → ℕ) := by
    exact SymPlGH.Bridge.naturalToBitized_polytime
  have hcomponents := hnat.prodMap hnat
  have hlocal := hcomponents.comp
    (PlanarHom.LocalProductRecode.fp_recode e e)
  have hpair : FP (PlanarHom.LocalProductRecode.localProductEncoding e e)
      (BitEncoding.ofLocal publicEdgeBits)
      (id : (ℕ × ℕ) → (ℕ × ℕ)) := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (fun pair : ℕ × ℕ =>
        SymPlGH.productFirstFrame
          (SymPlGH.Bridge.encodeAlphabetWord (encodeNat pair.1)) ++
        SymPlGH.Bridge.encodeAlphabetWord (encodeNat pair.2))
      (fun pair : ℕ × ℕ =>
        SymPlGH.Bridge.encodeAlphabetWord
          (encodePair encodeNat encodeNat pair))
      id)
    let machine := SymPlGH.Bridge.RecoveryPairMachine.pairWitness
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro pair
    have h := machine.outputsFun (encodeNat pair.1, encodeNat pair.2)
    simpa [encodePair, SymPlGH.Statement.encodePair] using h
  have h := hlocal.comp hpair
  apply h.congr
  intro pair
  cases pair
  rfl

end PlanarCounting.Statement
