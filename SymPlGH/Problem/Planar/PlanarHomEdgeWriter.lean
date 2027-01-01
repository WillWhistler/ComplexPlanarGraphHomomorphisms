module

public import SymPlGH.Problem.Planar.PlanarHomMixedEncodingSize
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Bridge.Challenge.ChallengeNaturalListSerializer
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.LocalProgramBridge
public import PlanarHom.ConstantMachines
public import PlanarHom.MachinePairing

/-!
# Physical GH edge-record conversion

The public edge is a bracketed pair of natural numbers. Its mixed-language
record is a source-code product of three natural fields, with the last
field fixed to zero. The program is assembled from finite standard TM2
machines for public pair unpacking, natural-word recoding, product
projection, and source-code pairing.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

private noncomputable abbrev edgeNatBits :=
  SymPlGH.Bridge.bitizedNaturalEncoding

private theorem edgeNatBits_to_source :
    FP (BitEncoding.ofLocal edgeNatBits) BitEncoding.nat
      (id : ℕ → ℕ) := by
  have hfirst :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      SymPlGH.Statement.encodeNat
      SymPlGH.Statement.encodeNat_injective
  have hsecond :=
    SymPlGH.Bridge.statementToNaturalPolytimeWitness
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ ⟨hsecond⟩
  change Nonempty (Turing.TM2ComputableInPolyTime
    edgeNatBits.encode BitEncoding.nat.encode (id : ℕ → ℕ)) at h
  exact h

private theorem bitizedEdge_to_sourceTriple :
    FP (BitEncoding.ofLocal
      (SymPlGH.prodBitEncoding edgeNatBits edgeNatBits))
      (BitEncoding.nat.prod
        (BitEncoding.nat.prod BitEncoding.nat))
      (fun edge : ℕ × ℕ => (edge.1, (edge.2, 0))) := by
  let localPair :=
    SymPlGH.prodBitEncoding edgeNatBits edgeNatBits
  let E := BitEncoding.ofLocal localPair
  have hfst : FP E BitEncoding.nat Prod.fst :=
    (FP.ofLocalProgram
      (projectFirst edgeNatBits edgeNatBits)).comp
      edgeNatBits_to_source
  have hsnd : FP E BitEncoding.nat Prod.snd :=
    (FP.ofLocalProgram
      (projectSecond edgeNatBits edgeNatBits)).comp
      edgeNatBits_to_source
  have hzero : FP E BitEncoding.nat
      (fun _ : ℕ × ℕ => 0) := fp_const E BitEncoding.nat 0
  have hpair := hsnd.pair hzero
  have htriple := hfst.pair hpair
  exact htriple

/-- A standard polynomial-time TM2 writes exactly the source mixed-code
edge record, including its fixed zero binary-label index. -/
theorem publicEdge_to_planarHomMixed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeNat encodeNat)
      (BitEncoding.nat.prod
        (BitEncoding.nat.prod BitEncoding.nat)).encode
      (fun edge : ℕ × ℕ => (edge.1, (edge.2, 0)))) := by
  have hpair :=
    SymPlGH.Bridge.PublicPairUnpacker.pairPolytimeWitness
      SymPlGH.Statement.encodeNat
      SymPlGH.Statement.encodeNat
      SymPlGH.Statement.encodeNat_injective
      SymPlGH.Statement.encodeNat_injective
      (by
        intro source symbol h
        obtain ⟨bit, _, rfl⟩ := List.mem_map.mp h
        simp)
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hpair⟩ bitizedEdge_to_sourceTriple
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodePair encodeNat encodeNat)
    (BitEncoding.nat.prod
      (BitEncoding.nat.prod BitEncoding.nat)).encode
    ((fun edge : ℕ × ℕ => (edge.1, (edge.2, 0))) ∘ id)) at h
  simpa only [Function.comp_def, id_eq] using h

end PlanarCounting.Statement
