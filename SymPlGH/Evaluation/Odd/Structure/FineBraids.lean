module

public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Problem.FineHostPassageNaturality
public import SymPlGH.Problem.Native.NativeNeutralProbeCode
public import SymPlGH.Problem.NativeFine.NativeFineCodeTransport

/-!
# The braid relations, the host passage and the maximal codes of the fine family (Lemma 15.16)

Lemma 15.16: `D_L` and `D_R` with `R_L`, `R_R`, the passage `τ` of `D_L` through `D_R` and the passage `R_0` of
`D_R` through `D_L` form a family in which every pure and mixed braid relation holds, with the maximal codes `K_(D_L)`,
`K_(D_R)`; the passage `c_(S,Z)` of `S = D_R` through the fine host `Z` is natural for the product of `Z`.

At the fine palette of a support pair, the fine family of FineFamily satisfies:

* the half-braid of every triple of strands of `{D_L, D_R}`, repeated strands included
  (`NativeNeutralProbeFamily.half_braid`: Lemma 13.9 applied as in the proof of Lemma 15.16);
* for every ordered pair of strands, the passage of the first through the grouped host of the two
  is natural for the host product built from the exchange of the two strands
  (`NativeNeutralProbeFamily.rightPassage_natural_groupedProduct`; with the strands `D_R`, `D_L`
  this is the product square of Lemma 15.16);
* on each strand a maximal anchored expectation with a placed uniform commutant code
  (`NativeNeutralProbeFamily.exists_uniformCode`: the code `K_X` of Lemma 15.16), and every strand
  passes the code projection of every strand by the endomorphism cable of their exchange
  (`NativeNeutralProbeFamily.endomorphismPassage_transports_code`: the codes pass every fine word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ}

set_option maxHeartbeats 2000000 in
/-- **Lemma 15.16** at the fine palette of a support pair: the fine family has every half
braid, the host-product square for every ordered pair of strands, and a maximal uniform code on
each strand. -/
theorem SupportFinePalette.fineFamily_braids {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    letI : Nonempty S := X.sLive.to_subtype
    letI : Nonempty T := X.tLive.to_subtype
    ∃ F : NativeNeutralProbeFamily X.palette (FineProbeLabel S T),
      F.shore = id ∧
      F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) ∧
      F.chart true = physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _) ∧
      CheckerboardBlockProjections (F.exchange false false).exchange ∧
      CheckerboardBlockProjections (F.exchange true true).exchange ∧
      (F.exchange false true).exchange = (doubleFineFourCycle CR CL).map (starRingEnd ℂ) ∧
      (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ ∧
      (∀ i j k, ProbeHalfBraid (F.exchange i j).exchange (F.exchange i k).exchange
        (F.exchange j k).exchange) ∧
      (∀ right left : Bool,
        let A := (F.exchange right right).exchange
        let B := (F.exchange right left).exchange
        let T' := (F.exchange left right).exchange
        let Q := successiveCarrierPassage A B
        let I := (1 : Matrix (FineProbeLabel S T right) (FineProbeLabel S T right) ℂ)
        let m := (groupedReferenceCopy (coordinateCopy (C := FineProbeLabel S T right))
          (coordinateCopy (C := FineProbeLabel S T left)) T'ᴴ)ᴴ
        Q * (I ⊗ₖ m) = (m ⊗ₖ I) * successiveCarrierPassage Q Q) ∧
      ∀ i, let pair := orderedProductChart (F.chart i) (F.chart i)
        ∃ E, SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
            (neutralChannelWord (F.shore i)) 0 pair E ∧
          (∀ A, SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
            (neutralChannelWord (F.shore i)) 0 pair A → E * A = E ∧ A * E = E) ∧
          ∃ D : SplitExpectationModel (FineProbeLabel S T i) E,
            (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
              D.commutantChannel ∈ X.palette.currentCodeMapBank (neutralChannelWord (F.shore i))
                (neutralChannelWord (F.shore i)) 0 0 pair pair ∧
              ∀ probe, let W := mixedProbePassage (F.exchange probe i).exchange (F.exchange probe i).exchange
                W * ((1 : Matrix (FineProbeLabel S T probe) (FineProbeLabel S T probe) ℂ) ⊗ₖ
                    D.commutantChannel) =
                  (D.commutantChannel ⊗ₖ (1 : Matrix (FineProbeLabel S T probe) (FineProbeLabel S T probe) ℂ)) *
                    W := by
  have : Nonempty S := X.sLive.to_subtype
  have : Nonempty T := X.tLive.to_subtype
  obtain ⟨F, shore, chartL, chartR, blocksL, blocksR, twist, back, real⟩ :=
    X.exists_fineFamily CR FR CL FL
  refine ⟨F, shore, chartL, chartR, blocksL, blocksR, twist, back, fun i j k => ?_,
    fun right left => ?_, fun i => ?_⟩
  · exact F.half_braid i j k X.mirror X.edge X.left X.right X.conj X.keep X.finite
  · exact F.rightPassage_natural_groupedProduct right left X.mirror X.edge X.left X.right X.conj X.keep
      X.finite
  · obtain ⟨E, G, maximal, D, one, sizes, code⟩ := F.exists_uniformCode i (real i) (X.finite _)
    exact ⟨E, G, maximal, D, one, sizes, code, fun probe =>
      F.endomorphismPassage_transports_code probe i D code X.mirror X.edge X.left X.right X.conj X.keep
        (X.finite _)⟩

end SymPlGH.TwoSorted
