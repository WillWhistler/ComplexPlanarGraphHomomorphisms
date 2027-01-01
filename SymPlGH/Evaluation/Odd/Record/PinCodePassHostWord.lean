module

public import SymPlGH.Evaluation.Odd.Record.PinCodePassCompress
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCode

/-!
# The moves of the opened word through the host word are the adjoint blocks of its passage (Lemmas 15.17 and 13.19)

Lemmas 13.19 and 15.17 (for a word, the passages are taken letter by letter).

The matching of the fused letter of the left shore with the wire word is the coordinate identification of the pair
word, so the moves of the opened word of a new code through one wire pair are the adjoint blocks of its passage
through the pair word (`openedPairMoves_eq`). Moves of this kind compose by `movesAppend` into the adjoint blocks of the
passage through the concatenation (`listCable_append`, `movesAppend_adjBlocks`), so the moves through the host word of
four wire pairs are the adjoint blocks of the passage of the opened word through `wireKept [V^∨, V, …]`, eight letters
(`hostOpenedMoves_eq`, `hostWord_eq_wireKept`), and (G2-Bm) holds with them (`hostPairMoves_star_emb_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

/-- **Conjugating by the matrix of a matching reindexes**: `E N Eᴴ = N ∘ (e⁻¹ × e⁻¹)` for `E_(x y) = [x = e y]`. -/
theorem matching_conj {L : PlanarCounting.Statement.ExactFieldPresentation} {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : B ≃ A) (N : Matrix B B ℂ) :
    (Matrix.of fun (x : A) (y : B) => if x = e y then (1 : L.K) else 0).map L.complexEmbedding * N *
        ((Matrix.of fun (x : A) (y : B) => if x = e y then (1 : L.K) else 0).map L.complexEmbedding)ᴴ =
      N.submatrix e.symm e.symm := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    apply_ite L.complexEmbedding, map_one, map_zero, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e.symm x')]
  · rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro y _ hy
      have : x ≠ e y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    have : x' ≠ e y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The passage through a concatenation is the successive passage through the two words**, on the coordinates of
the two words. -/
theorem listCable_append {q period : ℕ} [NeZero period] {K : Type} [Fintype K] [DecidableEq K]
    (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)
    (u u' : List (Fin (Charged.dLetters period))) :
    listCable f (u ++ u') = (successiveCarrierPassage (listCable f u) (listCable f u')).submatrix
      (Prod.map (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u') id)
      (Prod.map id (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u')) := by
  ext ⟨i, k⟩ ⟨k', i'⟩
  rw [wordCable_append_apply, Matrix.submatrix_apply, successiveCarrierPassage_apply]
  rfl

/-- **Moves by adjoint blocks through two words compose into the moves by the adjoint blocks of the successive
passage**, on the coordinates of the concatenation. -/
theorem RecordDatum.movesAppend_adjBlocks {Lf : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum Lf)
    {u w : List (Fin R.letters)} {K : Type} [Fintype K] [DecidableEq K]
    (A : Matrix (WordIdx R.letterDim u × K) (K × WordIdx R.letterDim u) ℂ)
    (B : Matrix (WordIdx R.letterDim w × K) (K × WordIdx R.letterDim w) ℂ) :
    R.movesAppend (fun t z => (passageBlock A z t)ᴴ) (fun t z => (passageBlock B z t)ᴴ) =
      fun t x => (passageBlock ((successiveCarrierPassage A B).submatrix
        (Prod.map (appendEquiv R.letterDim u w) id) (Prod.map id (appendEquiv R.letterDim u w))) x t)ᴴ := by
  funext t x
  unfold RecordDatum.movesAppend
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    passageBlock, Prod.map_apply, id]
  change _ = Star.star (successiveCarrierPassage A B ((((appendEquiv R.letterDim u w) j).1,
    ((appendEquiv R.letterDim u w) j).2), x) (t, (((appendEquiv R.letterDim u w) i).1,
    ((appendEquiv R.letterDim u w) i).2)))
  rw [successiveCarrierPassage_apply, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', mul_comm]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S)
  (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame
    (R.carrierLetters (frobChargedCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W')) letterSort lrd)
  (E : X.ExtendedReaders)

namespace ResolvedChargedData

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
