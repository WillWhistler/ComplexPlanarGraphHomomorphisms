module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Cut.CutCountRealize
public import SymPlGH.Evaluation.Odd.Record.ReaderFibreRanks
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsOfPieces
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeRight
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

/-!
# The realized cut traces of the fused datum from weighted ranks (Lemma 15.17)

Lemma 15.17 (the readers of the fused letters are the opened projections `Θ = ∑_h (z_h)ᴴ ⊗ ρ_h` of the places of
`J`; the projections of the distinct points sum to `I`; the counts `d_B p d`), Lemma 13.19 (opened points: the slot
readers read the unit of a code as the identity).

The images of the points of a COPY code at one place of a resolution sum to the identity (`sum_rightMulM_copyPoints`),
and weighted right multiplications summing to the identity give weighted left multiplications summing to the identity
(`sum_smul_leftMulM_of_sum_smul_rightMulM`). If the images of the coordinates of an action at a slot, weighted by `w`,
sum to the identity and the action of every coordinate `λ` has trace `d_B w_λ`, the left counts of the reader are
`d_B n_α²` with full support and the unit of the reference realizes every left cut trace
(`ResolvedChargedData.leftCutRealization_of_weightedRanks`; `w = 1` in `leftCutRealization_of_uniformRanks`), and
likewise for the right cut traces from the carried fibres (`rightCutRealization_of_weightedRanks`). For the action of
the comparison codes `J` the weights are the unit `η` of the code (`FrameResolution.sum_unit_smul_z`) and the traces
the counit form `tr ρ_h = d_B conj(η_h)`, so the dimension counts hold (`OpenedCompReaders.fusedSlotCounts_of_ranks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

open scoped Notation.I

/-- The unit of the reference, a sum of block units, has entries in the record field. -/
theorem sum_blockUnit_mem_range (j : Fin X.base.rdim) :
    (∑ α, (1 : ℂ) • ComplexRecordData.blockUnit X.refUnits α) j ∈ (I).L.complexEmbedding.range := by
  simp only [one_smul]
  rw [ComplexRecordData.sum_blockUnit]
  exact ⟨_, X.hfK _ (X.complexDataK.unit_mem j)⟩

/-- **The realized left cut traces of a reader of a fused letter from weighted ranks** (Lemma 15.17): if
the images of the coordinates of the action at the slot, weighted by `w`, sum to the identity, and the action of every
coordinate `λ` has trace `d_B w_λ`, a central idempotent reading as the unit realizes every left cut trace,
`tr (ocut z Θ_i) = d_B tr (L_P L_z)`. For the action of a comparison code the weights are the unit of the code and
the traces the counit form of the action. -/
theorem leftCutRealization_of_weightedRanks (a : Fin 2) (i : Fin ((I).datum.readerCount a)) (dB : ℕ)
    (hB : (dB : ℂ) ≠ 0) {Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] (hm : Λ' → Fin X.base.rdim → ℂ)
    (ρ : Λ' → Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
    (hdec : X.legPairReader E.srt E.rs E.img E.act a i = actionReader X.mB hm ρ)
    (w : Λ' → ℂ) (hsum : ∑ h, w h • rightMulM X.mB (hm h) = 1)
    (hrank : ∀ h, (ρ h).trace = dB * w h) :
    ∃ Pa : (I).datum.Reg → (I).L.K, (I).datum.IsCentralIdem Pa ∧ ∀ z, (I).datum.IsCentral z →
      Nonempty (LeftCutRealization dB
        (Matrix.trace (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.ocut (I).datum z
          (RecordDatum.oreader (I).laws a i))))
        (Matrix.trace ((I).datum.leftMul Pa * (I).datum.leftMul z))) := by
  obtain ⟨Pa, hPa, hPaC⟩ := X.exists_centralIdem_of_blocks E (fun _ => 1) (fun _ => Or.inr rfl)
    (X.sum_blockUnit_mem_range E)
  refine ⟨Pa, hPa, fun z hz => ?_⟩
  obtain ⟨cz, hcz⟩ := X.exists_leftMulC_eq_sum E hz
  have hd : ∀ α, (X.refUnits.size α : ℂ) ≠ 0 := fun α => by exact_mod_cast (X.refUnits.size_pos α).ne'
  exact leftCutRealization_of_count dB hB (I).L.complexEmbedding (I).L.complexEmbedding.injective
    (fun h => rightMulM X.mB (hm h)) ρ X.blockE X.blockE
    (fun α => (X.refUnits.size α : ℂ)) hd ⟨0, X.refUnits_blocks_pos E⟩ X.blockE_mul X.trace_blockE
    (fun _ => 1) cz
    (count_of_fibreRanks _ _ X.blockE (dB : ℂ) w hrank _ (fun _ => 1)
      (fun α => by rw [hsum, Matrix.mul_one, X.trace_blockE, one_mul]))
    ((X.trace_ocut_jpoints E a i cz hcz).trans (by rw [hdec]; rfl)) (X.trace_leftMul_blocks E _ cz hPaC hcz)

end ResolvedChargedData

section Placement

open ComplexRecordData (carriedFibre)
open SymPlGH.Evaluation.Odd.Codes (placeSlice)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace OpenedCompReaders

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ}
  {R₀ : Cd₀.FrameResolution k₀}

end OpenedCompReaders

end Placement

end SymPlGH.Evaluation.Odd.Record
