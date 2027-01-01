module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyWordCup
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRColumnCharts
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut
public import SymPlGH.Evaluation.Odd.Structure.BlockUnitsCentre
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyActIdem

/-!
# The turned actions of the cut units summed: the action of the unit through its element (Lemma 15.17)

Lemma 15.17 (
`κ(j_i ⊗ x) = x p_i`, the right action of the vacuum block through the host product).

When the turned actions of the host beside each cut unit `U Q_k` are the actions of the elements `Φ ∘ (Q_k ∘ U)` of
the middle pair, and the cut units sum to the unit, the turned actions of the cut units sum to the operator of the
element `Φ ∘ U` of the unit:

* `RecordDatum.RecordVacua.cutUnits_turnedR_sum`: on `d`, `Σ_k ξ a(U Q_k) = ξ a(1_d ⊗ Φ U)`;
* `RecordDatum.RecordVacua.cutUnits_turnedL_sum`: on `dᵛ`, `Σ_k ξ a'(U Q_k) = ξ a'(Φ U ⊗ 1_(dᵛ))`;
* `RecordDatum.rightActD_otensor_cup_rmulO`, `RecordDatum.leftActDv_otensor_cup_rmulO`: when `Φ U = c · cup ∘ r(e)`
  for the coevaluation `cup`, these operators are `c` times the right multiplications by `e` beside the letter;
* `RecordDatum.RecordVacua.cutUnits_turnedR_sum_cup`, `RecordDatum.RecordVacua.cutUnits_turnedL_sum_cup`: the sums in
  that form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActR elementActL)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The reading of a finite sum of opened bimodule maps is the sum of the readings.** -/
theorem wordRd_finsum_obimod {ι : Type} [Fintype ι] {u v : List (Fin R.letters)} {f : ι → R.OMap u v}
    (hf : ∀ i, R.OBimod laws (f i)) : wordRd laws (∑ i, f i) = ∑ i, wordRd laws (f i) := by
  have hs : R.OBimod laws (∑ i, f i) := obimod_finset_sum Finset.univ _ fun i => hf i
  rw [wordRd_eq laws hs]
  refine (openedHom_finset_sum (laws := laws) Finset.univ _ hf hs).trans (Finset.sum_congr rfl fun i _ => ?_)
  change wordHom laws _ (hf i) = _
  rw [← wordRd_eq laws (hf i)]

/-- **The right action of a cut coevaluation on `d` is the right multiplication beside `d`** (the snake): if the
coevaluation of the pairing is the reading of `cup`, then `rightActD ∘ (1_d ⊗ (c · cup ∘ r(e))) = c · (1_d ⊗ r(e))`. -/
theorem rightActD_otensor_cup_rmulO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) (c : L.K) {e : R.Reg → L.K}
    (he : R.IsCentral e) :
    ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) (c • ocomp laws cup (rmulO laws e))) =
      c • (otensor laws (oid laws [d]) (rmulO laws e) : R.OMap [d] [d]) := by
  have hs := rightActD_otensor_cup hdd P hε hcup hη
  have hr : R.OBimod laws (rmulO laws e) := by
    rw [rmulO_eq_ocut he]
    exact obimod_ocut he (obimod_oid laws [])
  have hi := otensor_ocomp_obimod (laws := laws) (oid laws [d]) cup (oid laws [d]) (rmulO laws e)
    (obimod_oid laws _) hcup
  rw [ocomp_oid_right] at hi
  rw [otensor_smul_right, ocomp_smul_right, ← hi, ocomp_assoc, hs]
  exact congrArg (c • ·) (ocomp_oid_left laws _ (obimod_otensor (obimod_oid laws [d]) hr).1)

/-- **The left action of a cut coevaluation on `dᵛ` is the right multiplication beside `dᵛ`** (the other snake):
`leftActDv ∘ ((c · cup ∘ r(e)) ⊗ 1_(dᵛ)) = c · (r(e) ⊗ 1_(dᵛ))`. -/
theorem leftActDv_otensor_cup_rmulO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) (c : L.K) {e : R.Reg → L.K}
    (he : R.IsCentral e) :
    ocomp laws (leftActDv laws d hdd) (otensor laws (c • ocomp laws cup (rmulO laws e)) (oid laws [R.dual d])) =
      c • (otensor laws (rmulO laws e) (oid laws [R.dual d]) : R.OMap [R.dual d] [R.dual d]) := by
  have hs := leftActDv_otensor_cup hdd P hε hcup hη
  have hr : R.OBimod laws (rmulO laws e) := by
    rw [rmulO_eq_ocut he]
    exact obimod_ocut he (obimod_oid laws [])
  have hi := otensor_ocomp_obimod (laws := laws) cup (oid laws [R.dual d]) (rmulO laws e) (oid laws [R.dual d])
    hr (obimod_oid laws _)
  rw [ocomp_oid_right] at hi
  rw [otensor_smul_left, ocomp_smul_right, ← hi, ocomp_assoc, hs]
  exact congrArg (c • ·) (ocomp_oid_left laws _ (obimod_otensor hr (obimod_oid laws [R.dual d])).1)

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The cut units summing to the unit, as opened states**: if the readings of the cut units `U Q_k` sum to the
reading of the unit, the opened cut units `Q_k ∘ U` sum to `U`. -/
theorem sum_cutUnits_of_word (v : X.V) [Fintype (X.ι v)] (hsumW : ∑ k, X.rU v ≫ X.rQ v k = X.rU v) :
    ∑ k, ocomp laws (X.Q v k) (X.unit v) = X.unit v := by
  have hc : ∀ k, R.OBimod laws (ocomp laws (X.Q v k) (X.unit v)) := fun k =>
    obimod_ocomp (X.obimod_Q v k) (X.obimod_unit v)
  apply wordRd_injective laws (obimod_finset_sum Finset.univ _ fun k => hc k) (X.obimod_unit v)
  rw [wordRd_finsum_obimod hc]
  simp only [wordRd_ocomp laws (X.obimod_unit v) (X.obimod_Q v _)]
  exact hsumW

/-- **The turned actions of the cut units on `d` sum to the operator of the element of the unit**
(Lemma 15.17): when the
turned action beside each cut unit `U Q_k` is the right action of `Φ ∘ (Q_k ∘ U)` and the cut
units sum to the unit, `Σ_k ξ a(U Q_k) = ξ rightActD ∘ (1_d ⊗ Φ U)`. -/
theorem cutUnits_turnedR_sum (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
    (Φ : R.OMap (X.host v) [R.dual d, d]) (hΦ : R.OBimod laws Φ)
    (hel : ∀ k, letI := P
      (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ (⟨[d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedSideRU B v hH) =
        elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v)))))
    (hsum : ∑ k, ocomp laws (X.Q v k) (X.unit v) = X.unit v) :
    ∑ k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      wordRd laws (ξ • ocomp laws (rightActD laws d B.hdd)
        (otensor laws (oid laws [d]) (ocomp laws Φ (X.unit v)))) := by
  have hT := obimod_turnedSideRU (B := B) hB v hH
  have hy : ∀ k, R.OBimod laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))) := fun k =>
    obimod_ocomp hΦ (obimod_ocomp (X.obimod_Q v k) (X.obimod_unit v))
  have hA : ∀ k, R.OBimod laws (ocomp laws (rightActD laws d B.hdd)
      (otensor laws (oid laws [d]) (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))))) := fun k =>
    obimod_ocomp (obimod_rightActD d B.hdd) (obimod_otensor (obimod_oid laws _) (hy k))
  have hAU : R.OBimod laws (ocomp laws (rightActD laws d B.hdd)
      (otensor laws (oid laws [d]) (ocomp laws Φ (X.unit v)))) :=
    obimod_ocomp (obimod_rightActD d B.hdd) (obimod_otensor (obimod_oid laws _) (obimod_ocomp hΦ (X.obimod_unit v)))
  have hS : ∑ k, ocomp laws (rightActD laws d B.hdd)
      (otensor laws (oid laws [d]) (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v)))) =
      ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (ocomp laws Φ (X.unit v))) := by
    rw [← ocomp_sum_right, ← otensor_sum_right, ← ocomp_sum_right, hsum]
  have hk : ∀ k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      L.complexEmbedding ξ • wordRd laws (ocomp laws (rightActD laws d B.hdd)
        (otensor laws (oid laws [d]) (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))))) := fun k => by
    unfold copyStateAct
    rw [wordRd_smul laws ξ hT (obimod_smul ξ hT), Linear.comp_smul, Linear.comp_smul, hel k,
      elementActR_eq_wordRd B.hdd P hε (hy k)]
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.smul_sum, ← wordRd_finsum_obimod hA, hS,
    wordRd_smul laws ξ hAU (obimod_smul ξ hAU)]

/-- **The turned actions of the cut units on `dᵛ` sum to the operator of the element of the unit**
(Lemma 15.17): `Σ_k ξ a'(U Q_k) = ξ leftActDv ∘ (Φ U ⊗ 1_(dᵛ))`. -/
theorem cutUnits_turnedL_sum (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
    (Φ : R.OMap (X.host v) [R.dual d, d]) (hΦ : R.OBimod laws Φ)
    (hel : ∀ k, letI := P
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (X.turnedSideLU B v hH) =
        elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v)))))
    (hsum : ∑ k, ocomp laws (X.Q v k) (X.unit v) = X.unit v) :
    ∑ k, (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) =
      wordRd laws (ξ • ocomp laws (leftActDv laws d B.hdd)
        (otensor laws (ocomp laws Φ (X.unit v)) (oid laws [R.dual d]))) := by
  have hT := obimod_turnedSideLU (B := B) hB v hH
  have hy : ∀ k, R.OBimod laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))) := fun k =>
    obimod_ocomp hΦ (obimod_ocomp (X.obimod_Q v k) (X.obimod_unit v))
  have hA : ∀ k, R.OBimod laws (ocomp laws (leftActDv laws d B.hdd)
      (otensor laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))) (oid laws [R.dual d]))) := fun k =>
    obimod_ocomp (obimod_leftActDv d B.hdd) (obimod_otensor (hy k) (obimod_oid laws _))
  have hAU : R.OBimod laws (ocomp laws (leftActDv laws d B.hdd)
      (otensor laws (ocomp laws Φ (X.unit v)) (oid laws [R.dual d]))) :=
    obimod_ocomp (obimod_leftActDv d B.hdd) (obimod_otensor (obimod_ocomp hΦ (X.obimod_unit v)) (obimod_oid laws _))
  have hS : ∑ k, ocomp laws (leftActDv laws d B.hdd)
      (otensor laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))) (oid laws [R.dual d])) =
      ocomp laws (leftActDv laws d B.hdd) (otensor laws (ocomp laws Φ (X.unit v)) (oid laws [R.dual d])) := by
    rw [← ocomp_sum_right, ← otensor_sum_left, ← ocomp_sum_right, hsum]
  have hk : ∀ k, (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) =
      L.complexEmbedding ξ • wordRd laws (ocomp laws (leftActDv laws d B.hdd)
        (otensor laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v))) (oid laws [R.dual d]))) := fun k => by
    rw [wordRd_smul laws ξ hT (obimod_smul ξ hT), Linear.comp_smul, Linear.comp_smul, hel k,
      elementActL_eq_wordRd B.hdd P hε (hy k)]
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.smul_sum, ← wordRd_finsum_obimod hA, hS,
    wordRd_smul laws ξ hAU (obimod_smul ξ hAU)]

/-- **The turned actions of the cut units on `d` sum to a right multiplication beside `d`**
(Lemmas 15.16 and 15.17): when
moreover the element of the unit is `c` times the coevaluation cut by `e`,
`Σ_k ξ a(U Q_k) = ξ c (1_d ⊗ r(e))`. -/
theorem cutUnits_turnedR_sum_cup (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
    {cup : R.OMap [] [R.dual d, d]} (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup)
    (Φ : R.OMap (X.host v) [R.dual d, d]) (hΦ : R.OBimod laws Φ)
    (hel : ∀ k, letI := P
      (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ (⟨[d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedSideRU B v hH) =
        elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v)))))
    (hsum : ∑ k, ocomp laws (X.Q v k) (X.unit v) = X.unit v) (c : L.K) {e : R.Reg → L.K} (he : R.IsCentral e)
    (hunit : ocomp laws Φ (X.unit v) = c • ocomp laws cup (rmulO laws e)) :
    ∑ k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      wordRd laws ((ξ * c) • (otensor laws (oid laws [d]) (rmulO laws e) : R.OMap [d] [d])) := by
  rw [cutUnits_turnedR_sum hB ξ v hH P hε Φ hΦ hel hsum, hunit,
    rightActD_otensor_cup_rmulO B.hdd P hε hcup hη c he, smul_smul]

/-- **The turned actions of the cut units on `dᵛ` sum to a right multiplication beside `dᵛ`**
(Lemmas 15.16 and 15.17): `Σ_k ξ a'(U Q_k) = ξ c (r(e) ⊗ 1_(dᵛ))`. -/
theorem cutUnits_turnedL_sum_cup (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
    {cup : R.OMap [] [R.dual d, d]} (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup)
    (Φ : R.OMap (X.host v) [R.dual d, d]) (hΦ : R.OBimod laws Φ)
    (hel : ∀ k, letI := P
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (X.turnedSideLU B v hH) =
        elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (ocomp laws Φ (ocomp laws (X.Q v k) (X.unit v)))))
    (hsum : ∑ k, ocomp laws (X.Q v k) (X.unit v) = X.unit v) (c : L.K) {e : R.Reg → L.K} (he : R.IsCentral e)
    (hunit : ocomp laws Φ (X.unit v) = c • ocomp laws cup (rmulO laws e)) :
    ∑ k, (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) =
      wordRd laws ((ξ * c) • (otensor laws (rmulO laws e) (oid laws [R.dual d]) : R.OMap [R.dual d] [R.dual d])) := by
  rw [cutUnits_turnedL_sum hB ξ v hH P hε Φ hΦ hel hsum, hunit,
    leftActDv_otensor_cup_rmulO B.hdd P hε hcup hη c he, smul_smul]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
