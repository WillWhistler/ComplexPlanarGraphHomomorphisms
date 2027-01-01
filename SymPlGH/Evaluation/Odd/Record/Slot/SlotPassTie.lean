module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageField
public import SymPlGH.Evaluation.Frames.MergedFrameWords
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Odd.Fine.UnitLetter
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# The passages of the datum through words from the passages through letters

See Lemmas 13.19 and 15.19.

The tie of the field `passage` (`mergedMemberFrame_passage`, `mergedMemberFrame_passageInv`) asks that the passage
of the datum through every word be the passage of the regular part of the frame through it. For passages `Pa a` of a
merged frame through the letters, the passages through the words are the successive passages
(`MergedFrame.wordPassage`: the empty passage for the empty word, `Passage.tensor` for a letter followed by a word);
the datum's passage through a word is the successive passage too (`wordPassage_c`), so the tie for words follows from
the tie for letters (`mergedWordPassage_tie`), and the word passages of unitary letter passages are unitary
(`MergedFrame.wordPassage_unitary`).

For a slot resolution the passage through a word is the compressed passage through the word carrier, again
successive by `compPass_tensor` and `successiveCarrierPassage_apply`, the empty word passing literally
(`compPass_unitC_apply`); the tie for words follows from the tie for letters (`wordPassage_tie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- **The passages of a merged frame through the words** (Lemma 13.19, taking successive passages for a word): the
empty passage for the empty word, the passage through a letter followed by the passage through the rest. -/
def _root_.SymPlGH.Evaluation.Frames.MergedFrame.wordPassage {σ : Type} [Fintype σ] [DecidableEq σ]
    {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k) {n : ℕ} {dim : Fin n → ℕ}
    (Pa : ∀ a, MF.Passage (Fin (dim a))) : ∀ w : List (Fin n), MF.Passage (WordIdx dim w)
  | [] => MergedFrame.Passage.unitP MF
  | a :: w => (Pa a).tensor (MF.wordPassage Pa w)

/-- **The empty word passes literally** through the compressed passage. -/
theorem compPass_unitC_apply {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) (v x : Fin k) :
    F.compPass (CodeFamily.Carrier.unitC F) sort R.ι ((), v) (x, ()) = if v = x then 1 else 0 := by
  have h := SymPlGH.Evaluation.Odd.Fine.compPass_block_unit R (CodeFamily.Carrier.unitC F)
    (CodeFamily.Carrier.Hom.id _) v x
  rw [Matrix.mul_one] at h
  have := congrFun (congrFun h ()) ()
  simp only [passageBlock] at this
  rw [this]
  split_ifs <;> rfl

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))

/-- **The tie of the passages for words from the tie for letters.** -/
theorem wordPassage_tie (laws : D.Laws)
    (hletter : ∀ (a : Fin D.letters) y'' r r' y,
      L.complexEmbedding (D.passage a (y'', r) (r', y)) = F.compPass (P a) sort R.ι (y'', r) (r', y)) :
    ∀ (w : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y)
  | [], (), r, r', () => by
    change L.complexEmbedding (if r = r' then 1 else 0) =
      F.compPass (CodeFamily.Carrier.unitC F) sort R.ι ((), r) (r', ())
    rw [compPass_unitC_apply R]
    split_ifs <;> simp
  | a :: w, (y₁, yw), r, r', (z₁, zw) => by
    rw [wordPassage_c]
    change L.complexEmbedding (∑ t, D.passage a (y₁, t) (r', z₁) *
        wordC (fun a => (D.refPassage laws a).c) w (yw, r) (t, zw)) =
      F.compPass ((P a).tensor (wordCarrier D F P w)) sort R.ι ((y₁, yw), r) (r', (z₁, zw))
    rw [CodeFamily.compPass_tensor R, successiveCarrierPassage_apply, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hletter, ← wordPassage_c, wordPassage_tie laws hletter w]

end SymPlGH.Evaluation.Odd.Record
