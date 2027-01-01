module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedBaseReadings
public import SymPlGH.Evaluation.Odd.Chains.BraidAbsorbReturn
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

/-!
# The return laws of base data read from their opened forms (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the turned right
action returns the block over the letter).

For returns `V` over `dᵛ` of blocks on `[d, dᵛ, d, dᵛ]` (the adjoints of their passages), with the projections of
the block words beside them:

* `RecordDatum.mulFlipR_reading_of_oid`: **a product of a block passes back over `dᵛ` as the cable of the returns**
  (the law `hp_b` of `oRightModLaw_base_of_charts_cross`);
* `RecordDatum.braidR_reading_of_oid`: **the braid relation of the returns of two blocks with a crossing** (the law
  `hσP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Base

variable {d : Fin R.letters}

set_option hygiene false in
local notation "BWd" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pv" => (⟨[R.dual d]⟩ : WordCat laws)

open scoped Notation.bw

/-- The reading of an opened absorption `V ∘ (1 ⊗ E) = V` of a return over `dᵛ`. -/
theorem absorbR_left_reading {V : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E : R.OMap bw bw}
    (hV : R.OBimod laws V) (hE : R.OBimod laws E) (a : ocomp laws V (otensor laws (oid laws [R.dual d]) E) = V) :
    (Pv ◁ wordRd laws E) ≫ wordRd laws V = wordRd laws V := by
  have h := congrArg (wordRd laws) a
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws [R.dual d]) hE) hV,
    wordRd_otensor_oid_left laws [R.dual d] hE] at h
  exact h

/-- The reading of an opened absorption `(E ⊗ 1) ∘ V = V` of a return over `dᵛ`. -/
theorem absorbR_right_reading {V : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E : R.OMap bw bw}
    (hV : R.OBimod laws V) (hE : R.OBimod laws E) (b : ocomp laws (otensor laws E (oid laws [R.dual d])) V = V) :
    wordRd laws V ≫ (wordRd laws E ▷ Pv) = wordRd laws V := by
  have h := congrArg (wordRd laws) b
  rw [wordRd_ocomp laws hV (obimod_otensor hE (obimod_oid laws [R.dual d])),
    wordRd_otensor_oid_right laws hE [R.dual d]] at h
  exact h

/-- **A product of a block passes back over `dᵛ` as the cable of the returns, read from its opened form with the
projections of the block word beside the returns** (Lemmas 15.16 and 15.17): the law `hp_b` of
`oRightModLaw_base_of_charts_cross` for the reading of `M`. -/
theorem mulFlipR_reading_of_oid {V : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {M : R.OMap (bw ++ bw) bw}
    {E : R.OMap bw bw} (hV : R.OBimod laws V) (hM : R.OBimod laws M) (hE : R.OBimod laws E)
    (a : ocomp laws V (otensor laws (oid laws [R.dual d]) E) = V)
    (b : ocomp laws (otensor laws E (oid laws [R.dual d])) V = V)
    (H : ocomp laws V (otensor laws (oid laws [R.dual d]) M : R.OMap ([R.dual d] ++ (bw ++ bw)) ([R.dual d] ++ bw)) =
      ocomp laws
        (ocomp laws (otensor laws M (oid laws [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) (bw ++ [R.dual d]))
          (otensor laws E V : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))
        (otensor laws V E : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw))) :
    (Pv ◁ wordRd laws M) ≫ wordRd laws V = (α_ Pv BWd BWd).inv ≫ (wordRd laws V ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫
      (BWd ◁ wordRd laws V) ≫ (α_ BWd BWd Pv).inv ≫ (wordRd laws M ▷ Pv) := by
  have hId : R.OBimod laws (oid laws [R.dual d]) := obimod_oid laws [R.dual d]
  have e1 : (α_ Pv BWd BWd).inv = 𝟙 _ := rfl
  have e2 : (α_ BWd Pv BWd).hom = 𝟙 _ := rfl
  have e3 : (α_ BWd BWd Pv).inv = 𝟙 _ := rfl
  have h2 := congrArg (wordRd laws) H
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_ocomp laws ?a3 ?a4, wordRd_ocomp laws ?a5 ?a6,
    wordRd_otensor_oid_left laws _ ?a7, wordRd_otensor_oid_right laws ?a8, wordRd_otensor laws ?a9 ?a10,
    wordRd_otensor laws ?a11 ?a12] at h2
  case a1 => exact obimod_otensor hId hM
  case a2 => exact hV
  case a3 => exact obimod_otensor hV hE
  case a4 => exact obimod_ocomp (obimod_otensor hM hId) (obimod_otensor hE hV)
  case a5 => exact obimod_otensor hE hV
  case a6 => exact obimod_otensor hM hId
  case a7 => exact hM
  case a8 => exact hM
  case a9 => exact hV
  case a10 => exact hE
  case a11 => exact hE
  case a12 => exact hV
  exact Chains.mulFlipR_of_absorb (P := Pv) (A := BWd) (absorbR_left_reading hV hE a)
    (absorbR_right_reading hV hE b) (by simpa only [e1, e2, e3, Category.assoc, Category.id_comp] using h2)

/-- **The braid relation of the returns of two blocks over `dᵛ` with a crossing `σ`, read from its opened form with
the projections of the block words beside the returns** (Section 15): the law `hσP` of
`oRightModLaw_base_of_charts_cross`. -/
theorem braidR_reading_of_oid {V₁ V₂ : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])}
    {σ : R.OMap (bw ++ bw) (bw ++ bw)} {E₁ E₂ : R.OMap bw bw} (hV₁ : R.OBimod laws V₁) (hV₂ : R.OBimod laws V₂)
    (hσ : R.OBimod laws σ) (hE₁ : R.OBimod laws E₁) (hE₂ : R.OBimod laws E₂)
    (a₁ : ocomp laws V₁ (otensor laws (oid laws [R.dual d]) E₁) = V₁)
    (b₁ : ocomp laws (otensor laws E₁ (oid laws [R.dual d])) V₁ = V₁)
    (a₂ : ocomp laws V₂ (otensor laws (oid laws [R.dual d]) E₂) = V₂)
    (b₂ : ocomp laws (otensor laws E₂ (oid laws [R.dual d])) V₂ = V₂)
    (H : ocomp laws
        (ocomp laws (otensor laws E₁ V₂ : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d])))
          (otensor laws V₁ E₂ : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw)))
        (otensor laws (oid laws [R.dual d]) σ :
          R.OMap ([R.dual d] ++ (bw ++ bw)) ([R.dual d] ++ (bw ++ bw))) =
      ocomp laws
        (ocomp laws (otensor laws σ (oid laws [R.dual d]) :
            R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor laws E₂ V₁ : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))
        (otensor laws V₂ E₁ : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw))) :
    (Pv ◁ wordRd laws σ) ≫ (α_ Pv BWd BWd).inv ≫ (wordRd laws V₁ ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫
        (BWd ◁ wordRd laws V₂) ≫ (α_ BWd BWd Pv).inv =
      (α_ Pv BWd BWd).inv ≫ (wordRd laws V₂ ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫ (BWd ◁ wordRd laws V₁) ≫
        (α_ BWd BWd Pv).inv ≫ (wordRd laws σ ▷ Pv) := by
  have hId : R.OBimod laws (oid laws [R.dual d]) := obimod_oid laws [R.dual d]
  have e1 : (α_ Pv BWd BWd).inv = 𝟙 _ := rfl
  have e2 : (α_ BWd Pv BWd).hom = 𝟙 _ := rfl
  have e3 : (α_ BWd BWd Pv).inv = 𝟙 _ := rfl
  have h2 := congrArg (wordRd laws) H
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_ocomp laws ?a3 ?a4, wordRd_ocomp laws ?a5 ?a6, wordRd_ocomp laws ?a7 ?a8,
    wordRd_otensor_oid_left laws _ ?a9, wordRd_otensor_oid_right laws ?a10, wordRd_otensor laws ?a11 ?a12,
    wordRd_otensor laws ?a13 ?a14, wordRd_otensor laws ?a15 ?a16, wordRd_otensor laws ?a17 ?a18] at h2
  case a1 => exact obimod_otensor hId hσ
  case a2 => exact obimod_ocomp (obimod_otensor hE₁ hV₂) (obimod_otensor hV₁ hE₂)
  case a3 => exact obimod_otensor hV₁ hE₂
  case a4 => exact obimod_otensor hE₁ hV₂
  case a5 => exact obimod_otensor hV₂ hE₁
  case a6 => exact obimod_ocomp (obimod_otensor hσ hId) (obimod_otensor hE₂ hV₁)
  case a7 => exact obimod_otensor hE₂ hV₁
  case a8 => exact obimod_otensor hσ hId
  case a9 => exact hσ
  case a10 => exact hσ
  case a11 => exact hV₁
  case a12 => exact hE₂
  case a13 => exact hE₁
  case a14 => exact hV₂
  case a15 => exact hV₂
  case a16 => exact hE₁
  case a17 => exact hE₂
  case a18 => exact hV₁
  exact Chains.braidR_of_absorb (P := Pv) (A₁ := BWd) (A₂ := BWd) (absorbR_left_reading hV₁ hE₁ a₁)
    (absorbR_right_reading hV₁ hE₁ b₁) (absorbR_left_reading hV₂ hE₂ a₂) (absorbR_right_reading hV₂ hE₂ b₂)
    (by simpa only [e1, e2, e3, Category.assoc, Category.id_comp, Category.comp_id] using h2)

end Base

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
