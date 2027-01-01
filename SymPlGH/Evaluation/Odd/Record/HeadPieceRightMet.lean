module

public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsOf
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTracesOn
public import SymPlGH.Evaluation.Odd.Codes.HeadPieceJointTraces
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The right traces of the composite head pieces at the blocks they meet (Section 15)

Lemma 15.17 (the composite pieces `D^L D^R D^Z Θ`; the right trace of a selected piece through the passage is `d_B` on
its right support), Section 13.

Through the passage `c` of the frame through the carrier of the pair word, the right trace of a product of four opened
readers against `1 ⊗ M` is `d tr(E^C M)`, `E^C` the carried support of the piece with the weights of the joint
traces of the carried fibres (`trace_carried_openedReaders₄_of_weights`). When `E^C = Σ p_α E_α` is a `0/1` sum of
block units, the trace at the block `E_α` is `d p_α tr E_α` (`trace_blockSum_mul_blockE`). A block cut
`(1 ⊗ E_α) (c Π cᴴ)` of a self-adjoint idempotent `Π` with trace zero is zero (`blockCut_eq_zero_of_trace`), so a
block that the piece meets has `p_α = 1`. This gives the right premise of `headPieces_countsAt_of_blockTraces` in its
met form: every composite piece has trace `d_B tr E_α` at every block it meets on the right
(`ExtendedReaders.HeadCuts.rightMet_of_carried₄`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open ComplexRecordData (carriedFibre)
open scoped Kronecker ComplexOrder

/-- **A cut of a conjugated projection by a projection with trace zero is zero**: for self-adjoint idempotents `G`,
`Π`, `tr (G (c Π cᴴ)) = 0` forces `G (c Π cᴴ) = 0`. -/
theorem blockCut_eq_zero_of_trace {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (G : Matrix Z Z ℂ) (hGh : Gᴴ = G) (hGi : G * G = G) (Pm : Matrix Y Y ℂ) (hPmh : Pmᴴ = Pm) (hPmi : Pm * Pm = Pm)
    (c : Matrix Z Y ℂ) (h0 : (G * (c * Pm * cᴴ)).trace = 0) : G * (c * Pm * cᴴ) = 0 := by
  set A := Pm * cᴴ * G with hA
  have hAh : Aᴴ = G * c * Pm := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, hGh, hPmh, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAA : Aᴴ * A = G * (c * Pm * cᴴ) * G := by
    rw [hAh, hA]
    calc G * c * Pm * (Pm * cᴴ * G) = G * c * (Pm * Pm) * cᴴ * G := by simp only [Matrix.mul_assoc]
      _ = G * (c * Pm * cᴴ) * G := by rw [hPmi]; simp only [Matrix.mul_assoc]
  have htr : (Aᴴ * A).trace = 0 := by
    rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGi]
    exact h0
  have hA0 : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  calc G * (c * Pm * cᴴ) = G * c * (Pm * Pm) * cᴴ := by rw [hPmi]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * (Pm * cᴴ) := by rw [hAh]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA0, conjTranspose_zero, Matrix.zero_mul]

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **The trace of a block sum at one block unit**: `tr ((Σ p_β E_β) E_α) = p_α tr E_α`. -/
theorem trace_blockSum_mul_blockE (p : Fin X.refUnits.blocks → ℂ) (α : Fin X.refUnits.blocks) :
    ((∑ β, p β • X.blockE β) * X.blockE α).trace = p α * (X.blockE α).trace := by
  simp only [Finset.sum_mul, Matrix.smul_mul, X.blockE_mul, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.trace_smul, smul_eq_mul]

end ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

open scoped Notation.FamN Notation.WY

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {E : X.ExtendedReaders} (H : E.HeadCuts) {s₁ s₂ s₃ : Bool ⊕ (openedNewCodes Dt L).τ}
  {s₄ : Fin 2 → Bool ⊕ (openedNewCodes Dt L).τ}

/-- **The head pieces are self-adjoint idempotents.** -/
theorem piece_herm_idem (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) :
    (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)ᴴ =
        H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 ∧
      H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) =
        H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 := by
  constructor
  · rw [conjTranspose_mul, E.herm, H.herm, H.comm]
  · have e : H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 *
        (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) =
        (H.cut a p.2 * H.cut a p.2) * (X.legPairReader E.srt E.rs E.img E.act a p.1 *
          X.legPairReader E.srt E.rs E.img E.act a p.1) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X.legPairReader E.srt E.rs E.img E.act a p.1), ← H.comm a p.2 p.1]
      simp only [Matrix.mul_assoc]
    rw [e, H.orth, E.orth, ite_eq_left rfl, ite_eq_left rfl]

end ResolvedChargedData.ExtendedReaders.HeadCuts

end SymPlGH.Evaluation.Odd.Record
