module

public import SymPlGH.Evaluation.Odd.Record.CarrierImageMoves
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterUnitVal
public import SymPlGH.Evaluation.Odd.Record.UnitPassLeftMul
public import SymPlGH.Evaluation.Odd.Record.WordPassScalars
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.CarriedCuts
public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders
/-!
# The images of the points moved through the wire pair (Lemmas 13.19 and 15.17)

Lemma 15.17 (an old passage can move the points; for a word the later whole factors pass all
preceding physical letters before acting at their reached supports), Lemma 13.19, Lemma 15.17 (the fused letter of
the left shore is the wire word `[V^∨, V]` by a unitary).

At charged data on the resolved frame of a resolution of the regular frame, the passage through the fused letter of
the left shore is the passage of the frame through its carrier (`frob_letterPassage_tie`), so the right
multiplications by lifts of the images `γ_j(e_h)` move through it by the adjoint blocks of the passage of the code
(`RecordDatum.rightCutMat_letter_carrier_moves`). The identification of the fused letter with the wire word
`[wireDual, wire]` is read as `1 ⊗ E` for a matching `E` (`unitValC_fusedWireIso`), so they move through the wire pair
by the conjugate blocks (`ResolvedChargedData.rightCutMat_wirePair_image`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Fine (frobRight)
open scoped Matrix Kronecker

/-- **A matching read in `ℂ` is a unitary**: `E Eᴴ = 1` for `E_(x y) = [x = e y]`. -/
theorem matching_mul_conjTranspose {L : PlanarCounting.Statement.ExactFieldPresentation} {A B : Type} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] (e : B ≃ A) :
    (Matrix.of fun (x : A) (y : B) => if x = e y then (1 : L.K) else 0).map L.complexEmbedding *
      ((Matrix.of fun (x : A) (y : B) => if x = e y then (1 : L.K) else 0).map L.complexEmbedding)ᴴ = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp [Equiv.apply_symm_apply, eq_comm]
  · intro b _ hb
    have : x ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders) (laws : (X.adjoinWireDatum E false).Laws)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
