module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpExt

/-!
# The right blocks of a turned vacuum from the left landing (Lemma 15.17)

For a record vacuum whose host is the alternating word `d dᵛ d dᵛ d dᵛ d dᵛ`, the left turned
actions of the cut units form orthogonal idempotent blocks summing to the left cut reader. This file
transports that block decomposition to the right side through the gap identity between the two cut
readers, on any matrix fixed by one left block. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- On a matrix `V` fixed by the `i`-th left block, the right cut operator `C` of the right reader
and the right cut operators `T k` of the right turned actions of the cut units satisfy `C V = V`, `C
(T k V) = T k V`, `T k (T k V) = T k V` and `∑ k, T k V = V`: the right blocks of the turned vacuum
are a resolution of the identity on the range of the left landing. -/
theorem right_blocks_of_left_landing (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    [DecidableEq (X.ι v)] (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : ∀ k, R.OBimod laws (X.Q v k))
    (hblkL : ∀ i k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) ≫
        copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      if i = k then copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) else 0)
    (BoL : R.OMap [d] [d]) (hBoL : R.OBimod laws BoL)
    (hsumL : ∑ k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) = wordRd laws BoL)
    (hblkR : ∀ i k, ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) ≫
        ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
          wordRd laws (ξ • X.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (ξ • X.turnedSideLU B v hH) else 0)
    (BoR : R.OMap [R.dual d] [R.dual d]) (hBoR : R.OBimod laws BoR)
    (hsumR : ∑ k, (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) = wordRd laws BoR)
    (hgap : leftExtOp (WordIdx R.letterDim [R.dual d]) (R.unitValC laws BoL) =
      rightCutOp (R.wordPassC laws [d]) (R.unitValC laws BoR))
    {m : Type} (V : Matrix (R.Reg × (WordIdx R.letterDim [d] × WordIdx R.letterDim [R.dual d])) m ℂ)
    (i : X.ι v)
    (hi : leftExtOp (WordIdx R.letterDim [R.dual d])
      (R.unitValC laws (stateActO laws (ocomp laws (X.Q v i) (X.unit v)) (X.turnedSideR B ξ v i hH))) * V = V) :
    let C := rightCutOp (R.wordPassC laws [d]) (R.unitValC laws BoR)
    let T := fun k => rightCutOp (R.wordPassC laws [d])
      (R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)))
    C * V = V ∧ (∀ k, C * (T k * V) = T k * V) ∧
    (∀ k, T k * (T k * V) = T k * V) ∧ ∑ k, T k * V = V := by
  intro C T
  have hc : C * V = V := by
    have hA : ∀ k, R.OBimod laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) :=
      fun k => obimod_stateActO (obimod_ocomp (hq k) hu) (obimod_turnedSideR hB ξ v k hH)
    have hw := fun k => wordRd_stateActO_turnedSideR hX hB ξ v k hH hu (hq k)
    have hL := matLaws_of_blocks (laws := laws)
      (fun k => stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) hA
      (fun i k => by rw [hw i, hw k, hblkL])
    have hS : ∑ k, stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH) = BoL := by
      refine wordRd_injective laws (obimod_finset_sum Finset.univ _ hA) hBoL ?_
      rw [wordRd_sum_bimod laws _ hA]
      simp only [hw]
      exact hsumL
    have hEL := extLaws_of_mat (Z := WordIdx R.letterDim [R.dual d]) _ hL
    change rightCutOp _ _ * V = V
    rw [← hgap, ← hS, unitValC_finsum, leftExtOp_sum, Matrix.sum_mul, Fintype.sum_eq_single i]
    · exact hi
    · intro j hj
      rw [← hi, ← Matrix.mul_assoc, hEL, ite_eq_right (Ne.symm hj), Matrix.zero_mul]
  have habs : ∀ k, C * (T k * V) = T k * V := by
    have hA : ∀ k, R.OBimod laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) :=
      fun k => obimod_stateActRO (obimod_ocomp (hq k) hu) (obimod_turnedSideL hB ξ v k hH)
    have hw := fun k => wordRd_stateActRO_turnedSideL hX hB ξ v k hH hu (hq k)
    have hL := matLaws_of_blocks (laws := laws)
      (fun k => stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) hA
      (fun i k => by rw [hw i, hw k, hblkR])
    have hS : ∑ k, stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH) = BoR := by
      refine wordRd_injective laws (obimod_finset_sum Finset.univ _ hA) hBoR ?_
      rw [wordRd_sum_bimod laws _ hA]
      simp only [hw]
      exact hsumR
    intro k
    simp only [C, T]
    rw [← Matrix.mul_assoc, rightCutOp_mul, ← hS, unitValC_finsum, Matrix.sum_mul, Fintype.sum_eq_single k]
    · rw [hL, ite_eq_left rfl]
    · intro j hj
      rw [hL, ite_eq_right (Ne.symm hj)]
  have h := turnedSideL_copyLaws_proj hX hB ξ v hH hu hq hblkR BoR hBoR hsumR V hc
  exact ⟨hc, habs, h.1, h.2.2⟩

end RecordVacua
end RecordDatum
end SymPlGH.Evaluation.Odd.Record
