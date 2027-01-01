module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpLaws

/-!
# The laws of the turned actions on a copy when the cut units sum to a projection (Lemma 15.17)

Lemma 15.17.

The cut units sum to the projected unit, which acts through the whole turned action as the cut of the letter by the
positions of the vacuum, not as the identity. So the turned actions sum to that cut, and they sum to `1` on a copy
lying over the positions: `RecordDatum.copyLaws_of_mat_proj`, and for the turned actions themselves
`RecordDatum.RecordVacua.turnedSideR_copyLaws_proj`, `RecordDatum.RecordVacua.turnedSideL_copyLaws_proj`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

/-- **The laws on a copy fixed by the sum**: values composing as the blocks and summing to `P`, on a copy `V` with
`P V = V`. -/
theorem copyLaws_of_mat_proj {n m ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix n n ℂ) (hM : ∀ i k, M k * M i = if i = k then M i else 0) (P : Matrix n n ℂ)
    (hS : ∑ k, M k = P) (V : Matrix n m ℂ) (hPV : P * V = V) :
    (∀ k, M k * (M k * V) = M k * V) ∧ (∀ i k, i ≠ k → M i * (M k * V) = 0) ∧ ∑ k, M k * V = V := by
  refine ⟨fun k => ?_, fun i k h => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hM k k]
    simp only [ite_true]
  · rw [← Matrix.mul_assoc, hM k i]
    simp only [Ne.symm h, ite_false, Matrix.zero_mul]
  · rw [← Matrix.sum_mul, hS, hPV]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

private theorem unitValC_sum'' {ι : Type} [Fintype ι] {u v : List (Fin R.letters)} (f : ι → R.OMap u v) :
    R.unitValC laws (∑ i, f i) = ∑ i, R.unitValC laws (f i) := by
  ext p q
  simp only [unitValC, atUnit, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum, map_sum]
  exact Finset.sum_comm

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The laws of the carried right turned actions on a copy lying over the sum of the right actions of the cut
units** (Lemma 15.17). -/
theorem turnedSideL_copyLaws_proj (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    [DecidableEq (X.ι v)] (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : ∀ k, R.OBimod laws (X.Q v k))
    (hblk : ∀ i k, ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) ≫
        ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
          wordRd laws (ξ • X.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (ξ • X.turnedSideLU B v hH) else 0)
    (Bo : R.OMap [R.dual d] [R.dual d]) (hBo : R.OBimod laws Bo)
    (hsum : ∑ k, (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) = wordRd laws Bo)
    {m : Type} (V : Matrix (R.Reg × (WordIdx R.letterDim [d] × WordIdx R.letterDim [R.dual d])) m ℂ)
    (hBV : rightCutOp (R.wordPassC laws [d]) (R.unitValC laws Bo) * V = V) :
    let M := fun k => rightCutOp (R.wordPassC laws [d])
      (R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)))
    (∀ k, M k * (M k * V) = M k * V) ∧ (∀ i k, i ≠ k → M i * (M k * V) = 0) ∧ ∑ k, M k * V = V := by
  intro M
  have hA : ∀ k, R.OBimod laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) :=
    fun k => obimod_stateActRO (obimod_ocomp (hq k) hu) (obimod_turnedSideL hB ξ v k hH)
  have hw := fun k => wordRd_stateActRO_turnedSideL hX hB ξ v k hH hu (hq k)
  have hL := matLaws_of_blocks (laws := laws)
    (fun k => stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) hA
    (fun i k => by rw [hw i, hw k, hblk])
  have hS : ∑ k, stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH) = Bo := by
    refine wordRd_injective laws (obimod_finset_sum Finset.univ _ hA) hBo ?_
    rw [wordRd_sum_bimod laws _ hA]
    simp only [hw]
    exact hsum
  have hML : ∀ i k, M k * M i = if i = k then M i else 0 := fun i k => by
    simp only [M]
    rw [rightCutOp_mul, hL]
    by_cases h : i = k
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      ext p q
      simp [rightCutOp]
  refine copyLaws_of_mat_proj M hML _ ?_ V hBV
  simp only [M]
  rw [← rightCutOp_sum, ← hS, unitValC_sum'']

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
