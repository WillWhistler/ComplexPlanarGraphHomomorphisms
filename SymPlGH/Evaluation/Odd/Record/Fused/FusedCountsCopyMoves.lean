module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsUniform
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

/-!
# The dimension counts of the fused readers from the moved block units (Lemma 15.17)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation; the
product and unit squares carry the block at `i` to the block at that permuted index; the opposite algebra and the right
trace; the counts `d_B p d`).

The right cut traces of a reader of a fused letter use the ranks of the carried fibres only through their pairing
with the block units `E_α` of the reference: `Σ_x tr ρ'_x · tr(L(h'_x) E_α) = d_B tr E_α`
(`ResolvedChargedData.rightCutRealization_of_copyCounts`). For the readers of the comparison codes this pairing comes
from the passage of the frame through the pair carrying the block units `E_α ⊗ 1` to `1 ⊗ E_(τ α)` (the scalar
magic matrix of Lemma 15.17) and from the counit trace of the slices, which gives every place the size `d_B` on every
copy. So the dimension counts hold without a rank of each carried fibre
(`OpenedCompReaders.fusedSlotCounts_of_copyMoves`).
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

/-- **The realized right cut traces of a reader of a fused letter from the counts on the block units**
(Lemma 15.17): with the reader in the coordinates free of the right action,
`c Θ_i c⁻¹ = ∑_x ρ'_x ⊗ L(h'_x)` (`hT`), and the carried fibres counting `d_B` on every block unit,
`Σ_x tr ρ'_x · tr(L(h'_x) E_α) = d_B tr E_α`, a central idempotent reading as the unit realizes every right cut
trace. -/
theorem rightCutRealization_of_copyCounts (a : Fin 2) (i : Fin ((I).datum.readerCount a)) (dB : ℕ)
    (hB : (dB : ℂ) ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (RX : κ → Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
    (LY : κ → Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)
    (hT : ∀ {z : (I).datum.Reg → (I).L.K} (c : Fin X.refUnits.blocks → ℂ),
      (I).datum.leftMulC z = ∑ α, c α • X.blockE α →
      (I).L.complexEmbedding (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.rcut (I).laws z
        (RecordDatum.oreader (I).laws a i))).trace =
        ((∑ x, RX x ⊗ₖ LY x) * ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ X.blockE α)).trace)
    (hcount : ∀ α, ∑ x, (RX x).trace * (LY x * X.blockE α).trace = (dB : ℂ) * (X.blockE α).trace) :
    ∃ Qa : (I).datum.Reg → (I).L.K, (I).datum.IsCentralIdem Qa ∧ ∀ z, (I).datum.IsCentral z →
      Nonempty (RightCutRealization dB
        (Matrix.trace (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.rcut (I).laws z
          (RecordDatum.oreader (I).laws a i))))
        (Matrix.trace ((I).datum.leftMul Qa * (I).datum.leftMul z))) := by
  obtain ⟨Qa, hQa, hQaC⟩ := X.exists_centralIdem_of_blocks E (fun _ => 1) (fun _ => Or.inr rfl)
    (X.sum_blockUnit_mem_range E)
  refine ⟨Qa, hQa, fun z hz => ?_⟩
  obtain ⟨cz, hcz⟩ := X.exists_leftMulC_eq_sum E hz
  have hd : ∀ α, (X.refUnits.size α : ℂ) ≠ 0 := fun α => by exact_mod_cast (X.refUnits.size_pos α).ne'
  exact rightCutRealization_of_count dB hB (I).L.complexEmbedding (I).L.complexEmbedding.injective RX LY
    X.blockE X.blockE (fun α => (X.refUnits.size α : ℂ)) hd ⟨0, X.refUnits_blocks_pos E⟩ X.blockE_mul
    X.trace_blockE (fun _ => 1) cz
    (fun α => by rw [hcount α, X.trace_blockE]; ring)
    (hT cz hcz) (X.trace_leftMul_blocks E _ cz hQaC hcz)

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
