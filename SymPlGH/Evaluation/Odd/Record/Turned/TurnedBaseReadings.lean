module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeBase
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Chains.BraidAbsorb
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage laws of base data read from their opened forms (Lemma 15.17)

Lemma 15.17 (each block passes the letter by its half-passage and acts in the middle by the
`C`-actions, natural for the code passages), Lemma 15.17.

For base data of a block on `[d, dᵛ, d, dᵛ]` (a passage `D` through `d`, a chart `F` into the middle pair and a cross
`c` of two blocks), the opened naturality square of `D` for the action through `F`, with identities beside it, reads
as the passage law of `oLeftModLaw_base_of_charts` in the words:

* `RecordDatum.natural_reading_of_oid`: **the reading of the opened square
  `D (1 ⊗ ρ_F) = (ρ_F ⊗ 1)(1 ⊗ c)(D ⊗ 1)`** is `(B ◁ ρ) ≫ r = (r ▷ B) ≫ (P ◁ γ) ≫ (ρ ▷ B)` for the readings `r`, `γ`,
  `ρ = algRightAct (midEnd).rightAct (wordRd F)`;
* `RecordDatum.return_reading_of_oid`: the mirror for a return over `dᵛ` and the left action through `F`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Base

variable {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)

set_option hygiene false in
local notation "BWd" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pd" => (⟨[d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pv" => (⟨[R.dual d]⟩ : WordCat laws)

open scoped Notation.bw

/-- The reading of an opened naturality square of a passage through `d`, for a general action `A`. -/
theorem natural_reading_of_oid_act (D : R.OMap (bw ++ [d]) ([d] ++ bw)) (A : R.OMap ([d] ++ bw) [d])
    (c : R.OMap (bw ++ bw) (bw ++ bw)) (hD : R.OBimod laws D) (hA : R.OBimod laws A) (hc : R.OBimod laws c)
    (H : ocomp laws D (otensor laws (oid laws bw) A : R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp laws (otensor laws A (oid laws bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp laws (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D (oid laws bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))) :
    (BWd ◁ wordRd laws A) ≫ wordRd laws D = (α_ BWd Pd BWd).inv ≫ (wordRd laws D ▷ BWd) ≫
      (α_ Pd BWd BWd).hom ≫ (Pd ◁ wordRd laws c) ≫ (α_ Pd BWd BWd).inv ≫ (wordRd laws A ▷ BWd) := by
  have h2 := congrArg (wordRd laws) H
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_otensor_oid_left laws _ ?a3, wordRd_ocomp laws ?a4 ?a5,
    wordRd_ocomp laws ?a6 ?a7, wordRd_otensor_oid_left laws _ ?a8, wordRd_otensor_oid_right laws ?a9,
    wordRd_otensor_oid_right laws ?a10] at h2
  · have a1 : (α_ BWd Pd BWd).inv = 𝟙 _ := rfl
    have a2 : (α_ Pd BWd BWd).hom = 𝟙 _ := rfl
    have a3 : (α_ Pd BWd BWd).inv = 𝟙 _ := rfl
    rw [a1, a2, a3]
    repeat (erw [Category.id_comp])
    simpa only [Category.assoc] using h2
  case a1 => exact obimod_otensor (obimod_oid laws _) hA
  case a2 => exact hD
  case a3 => exact hA
  case a4 => exact obimod_ocomp (obimod_otensor (obimod_oid laws _) hc) (obimod_otensor hD (obimod_oid laws _))
  case a5 => exact obimod_otensor hA (obimod_oid laws _)
  case a6 => exact obimod_otensor hD (obimod_oid laws _)
  case a7 => exact obimod_otensor (obimod_oid laws _) hc
  case a8 => exact hc
  case a9 => exact hD
  case a10 => exact hA

/-- **The reading of the opened naturality square of a passage through `d` for the action through a chart**
(Lemma 15.17): `(B ◁ ρ) ≫ r = (r ▷ B) ≫ (P ◁ γ) ≫ (ρ ▷ B)`. -/
theorem natural_reading_of_oid (D : R.OMap (bw ++ [d]) ([d] ++ bw)) (F : R.OMap bw [R.dual d, d])
    (c : R.OMap (bw ++ bw) (bw ++ bw)) (hD : R.OBimod laws D) (hF : R.OBimod laws F) (hc : R.OBimod laws c)
    (H : ocomp laws D (otensor laws (oid laws bw)
        (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F)) :
          R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp laws (otensor laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F))
          (oid laws bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp laws (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D (oid laws bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))) :
    (BWd ◁ algRightAct (midEnd laws d hdd).rightAct (wordRd laws F)) ≫ wordRd laws D =
      (α_ BWd Pd BWd).inv ≫ (wordRd laws D ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫ (Pd ◁ wordRd laws c) ≫
        (α_ Pd BWd BWd).inv ≫ (algRightAct (midEnd laws d hdd).rightAct (wordRd laws F) ▷ BWd) := by
  have hA : R.OBimod laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F)) :=
    obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hF)
  have e := natural_reading_of_oid_act D _ c hD hA hc H
  rw [wordRd_actD_base hdd hF] at e
  exact e

/-- The reading of an opened return square over `dᵛ`, for a general action `A`. -/
theorem return_reading_of_oid_act (D : R.OMap (bw ++ [R.dual d]) ([R.dual d] ++ bw))
    (A : R.OMap (bw ++ [R.dual d]) [R.dual d]) (c : R.OMap (bw ++ bw) (bw ++ bw)) (hD : R.OBimod laws D)
    (hA : R.OBimod laws A) (hc : R.OBimod laws c)
    (H : ocomp laws (oadj laws D) (otensor laws A (oid laws bw) :
          R.OMap ((bw ++ [R.dual d]) ++ bw) ([R.dual d] ++ bw)) =
      ocomp laws (otensor laws (oid laws bw) A : R.OMap (bw ++ (bw ++ [R.dual d])) (bw ++ [R.dual d]))
        (ocomp laws
          (otensor laws c (oid laws [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor laws (oid laws bw) (oadj laws D) :
            R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))) :
    (wordRd laws A ▷ BWd) ≫ wordRd laws (oadj laws D) = (α_ BWd Pv BWd).hom ≫ (BWd ◁ wordRd laws (oadj laws D)) ≫
      (α_ BWd BWd Pv).inv ≫ (wordRd laws c ▷ Pv) ≫ (α_ BWd BWd Pv).hom ≫ (BWd ◁ wordRd laws A) := by
  have hD' := obimod_oadj laws hD
  have h2 := congrArg (wordRd laws) H
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_otensor_oid_right laws ?a3, wordRd_ocomp laws ?a4 ?a5,
    wordRd_ocomp laws ?a6 ?a7, wordRd_otensor_oid_right laws ?a8, wordRd_otensor_oid_left laws _ ?a9,
    wordRd_otensor_oid_left laws _ ?a10] at h2
  · have a1 : (α_ BWd Pv BWd).hom = 𝟙 _ := rfl
    have a2 : (α_ BWd BWd Pv).inv = 𝟙 _ := rfl
    have a3 : (α_ BWd BWd Pv).hom = 𝟙 _ := rfl
    rw [a1, a2, a3]
    repeat (erw [Category.id_comp])
    simpa only [Category.assoc] using h2
  case a1 => exact obimod_otensor hA (obimod_oid laws _)
  case a2 => exact hD'
  case a3 => exact hA
  case a4 => exact obimod_ocomp (obimod_otensor hc (obimod_oid laws _)) (obimod_otensor (obimod_oid laws _) hD')
  case a5 => exact obimod_otensor (obimod_oid laws _) hA
  case a6 => exact obimod_otensor (obimod_oid laws _) hD'
  case a7 => exact obimod_otensor hc (obimod_oid laws _)
  case a8 => exact hc
  case a9 => exact hD'
  case a10 => exact hA

/-- **The reading of the opened return square over `dᵛ` for the left action through a chart**
(Lemma 15.17): `(λ ▷ B) ≫ v = (B ◁ v) ≫ (γ ▷ P) ≫ (B ◁ λ)` for the reading `v` of the return. -/
theorem return_reading_of_oid (D : R.OMap (bw ++ [R.dual d]) ([R.dual d] ++ bw)) (F : R.OMap bw [R.dual d, d])
    (c : R.OMap (bw ++ bw) (bw ++ bw)) (hD : R.OBimod laws D) (hF : R.OBimod laws F) (hc : R.OBimod laws c)
    (H : ocomp laws (oadj laws D) (otensor laws
        (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) (oid laws bw) :
          R.OMap ((bw ++ [R.dual d]) ++ bw) ([R.dual d] ++ bw)) =
      ocomp laws (otensor laws (oid laws bw)
          (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) :
            R.OMap (bw ++ (bw ++ [R.dual d])) (bw ++ [R.dual d]))
        (ocomp laws
          (otensor laws c (oid laws [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor laws (oid laws bw) (oadj laws D) :
            R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))) :
    (algLeftAct (midEnd laws d hdd).leftAct (wordRd laws F) ▷ BWd) ≫ wordRd laws (oadj laws D) =
      (α_ BWd Pv BWd).hom ≫ (BWd ◁ wordRd laws (oadj laws D)) ≫ (α_ BWd BWd Pv).inv ≫ (wordRd laws c ▷ Pv) ≫
        (α_ BWd BWd Pv).hom ≫ (BWd ◁ algLeftAct (midEnd laws d hdd).leftAct (wordRd laws F)) := by
  have hA : R.OBimod laws (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) :=
    obimod_ocomp (obimod_leftActDv d hdd) (obimod_otensor hF (obimod_oid laws _))
  have e := return_reading_of_oid_act D _ c hD hA hc H
  rw [wordRd_actDv_base hdd hF] at e
  exact e

/-- The reading of an opened absorption `D ∘ (E ⊗ 1) = D` of a passage through `d`. -/
theorem absorb_left_reading {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {E : R.OMap bw bw} (hD : R.OBimod laws D)
    (hE : R.OBimod laws E) (a : ocomp laws D (otensor laws E (oid laws [d])) = D) :
    (wordRd laws E ▷ Pd) ≫ wordRd laws D = wordRd laws D := by
  have h := congrArg (wordRd laws) a
  rw [wordRd_ocomp laws (obimod_otensor hE (obimod_oid laws [d])) hD, wordRd_otensor_oid_right laws hE [d]] at h
  exact h

/-- The reading of an opened absorption `(1 ⊗ E) ∘ D = D` of a passage through `d`. -/
theorem absorb_right_reading {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {E : R.OMap bw bw} (hD : R.OBimod laws D)
    (hE : R.OBimod laws E) (b : ocomp laws (otensor laws (oid laws [d]) E) D = D) :
    wordRd laws D ≫ (Pd ◁ wordRd laws E) = wordRd laws D := by
  have h := congrArg (wordRd laws) b
  rw [wordRd_ocomp laws hD (obimod_otensor (obimod_oid laws [d]) hE), wordRd_otensor_oid_left laws [d] hE] at h
  exact h

/-- **The braid relation of the passages of two blocks through `d` with a crossing `k`, read from its opened form
with the projections of the block words beside the passages** (Lemma 15.16): the law `hκP` of
`oLeftModLaw_base_of_charts_cross`. -/
theorem braid_reading_of_oid {D₁ D₂ : R.OMap (bw ++ [d]) ([d] ++ bw)} {k : R.OMap (bw ++ bw) (bw ++ bw)}
    {E₁ E₂ : R.OMap bw bw} (hD₁ : R.OBimod laws D₁) (hD₂ : R.OBimod laws D₂) (hk : R.OBimod laws k)
    (hE₁ : R.OBimod laws E₁) (hE₂ : R.OBimod laws E₂) (a₂ : ocomp laws D₂ (otensor laws E₂ (oid laws [d])) = D₂)
    (b₂ : ocomp laws (otensor laws (oid laws [d]) E₂) D₂ = D₂) (i₁ : ocomp laws E₁ E₁ = E₁)
    (kin : ocomp laws k (otensor laws E₂ E₁) = k) (kout : ocomp laws (otensor laws E₁ E₂) k = k)
    (H : ocomp laws
        (ocomp laws (otensor laws (oid laws [d]) k : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D₂ E₁ : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))
        (otensor laws E₂ D₁ : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))) =
      ocomp laws
        (ocomp laws (otensor laws D₁ E₂ : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor laws E₁ D₂ : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))
        (otensor laws k (oid laws [d]) : R.OMap ((bw ++ bw) ++ [d]) ((bw ++ bw) ++ [d]))) :
    (α_ BWd BWd Pd).inv ≫ (wordRd laws k ▷ Pd) ≫ (α_ BWd BWd Pd).hom ≫ (BWd ◁ wordRd laws D₂) ≫
        (α_ BWd Pd BWd).inv ≫ (wordRd laws D₁ ▷ BWd) ≫ (α_ Pd BWd BWd).hom =
      (BWd ◁ wordRd laws D₁) ≫ (α_ BWd Pd BWd).inv ≫ (wordRd laws D₂ ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫
        (Pd ◁ wordRd laws k) := by
  have hI : R.OBimod laws (oid laws bw) := obimod_oid laws bw
  have hId : R.OBimod laws (oid laws [d]) := obimod_oid laws [d]
  have ri : wordRd laws E₁ ≫ wordRd laws E₁ = wordRd laws E₁ := by
    rw [← wordRd_ocomp laws hE₁ hE₁, i₁]
  have rin : (wordRd laws E₂ ⊗ₘ wordRd laws E₁) ≫ wordRd laws k = wordRd laws k := by
    rw [← wordRd_otensor laws hE₂ hE₁, ← wordRd_ocomp laws (obimod_otensor hE₂ hE₁) hk, kin]
  have rout : wordRd laws k ≫ (wordRd laws E₁ ⊗ₘ wordRd laws E₂) = wordRd laws k := by
    rw [← wordRd_otensor laws hE₁ hE₂, ← wordRd_ocomp laws hk (obimod_otensor hE₁ hE₂), kout]
  have ka : (BWd ◁ wordRd laws E₁) ≫ wordRd laws k = wordRd laws k := by
    calc (BWd ◁ wordRd laws E₁) ≫ wordRd laws k
        = (BWd ◁ wordRd laws E₁) ≫ (wordRd laws E₂ ⊗ₘ wordRd laws E₁) ≫ wordRd laws k := by rw [rin]
      _ = (wordRd laws E₂ ⊗ₘ wordRd laws E₁) ≫ wordRd laws k := by
        rw [← Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.id_comp, ri]
      _ = _ := rin
  have kb : wordRd laws k ≫ (wordRd laws E₁ ▷ BWd) = wordRd laws k := by
    calc wordRd laws k ≫ (wordRd laws E₁ ▷ BWd)
        = (wordRd laws k ≫ (wordRd laws E₁ ⊗ₘ wordRd laws E₂)) ≫ (wordRd laws E₁ ▷ BWd) := by rw [rout]
      _ = wordRd laws k ≫ (wordRd laws E₁ ⊗ₘ wordRd laws E₂) := by
        rw [Category.assoc, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id, ri]
      _ = _ := rout
  have e1 : (α_ BWd Pd BWd).inv = 𝟙 _ := rfl
  have e2 : (α_ Pd BWd BWd).hom = 𝟙 _ := rfl
  have e3 : (α_ BWd BWd Pd).inv = 𝟙 _ := rfl
  have e4 : (α_ BWd BWd Pd).hom = 𝟙 _ := rfl
  have h2 := congrArg (wordRd laws) H
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_ocomp laws ?a3 ?a4, wordRd_ocomp laws ?a5 ?a6, wordRd_ocomp laws ?a7 ?a8,
    wordRd_otensor_oid_left laws _ ?a9, wordRd_otensor_oid_right laws ?a10, wordRd_otensor laws ?a11 ?a12,
    wordRd_otensor laws ?a13 ?a14, wordRd_otensor laws ?a15 ?a16, wordRd_otensor laws ?a17 ?a18] at h2
  case a1 => exact obimod_otensor hE₂ hD₁
  case a2 => exact obimod_ocomp (obimod_otensor hId hk) (obimod_otensor hD₂ hE₁)
  case a3 => exact obimod_otensor hD₂ hE₁
  case a4 => exact obimod_otensor hId hk
  case a5 => exact obimod_otensor hk hId
  case a6 => exact obimod_ocomp (obimod_otensor hD₁ hE₂) (obimod_otensor hE₁ hD₂)
  case a7 => exact obimod_otensor hE₁ hD₂
  case a8 => exact obimod_otensor hD₁ hE₂
  case a9 => exact hk
  case a10 => exact hk
  case a11 => exact hE₂
  case a12 => exact hD₁
  case a13 => exact hD₂
  case a14 => exact hE₁
  case a15 => exact hE₁
  case a16 => exact hD₂
  case a17 => exact hD₁
  case a18 => exact hE₂
  have hb := Chains.braid_of_absorb (P := Pd) (A₁ := BWd) (A₂ := BWd) (e₁ := wordRd laws E₁)
    (e₂ := wordRd laws E₂) (r₁ := wordRd laws D₁) (r₂ := wordRd laws D₂) (k := wordRd laws k)
    (absorb_left_reading hD₂ hE₂ a₂) (absorb_right_reading hD₂ hE₂ b₂) ka kb (by
      simpa only [e1, e2, e3, e4, Category.assoc, Category.id_comp, Category.comp_id] using h2)
  exact hb.symm

/-- **A product of a block followed by its passage through `d` is the cable of the passages followed by the product,
read from its opened form with the projections of the block word beside the passages** (Lemma 15.16):
the law `hp_b` of `oLeftModLaw_base_of_charts_cross` for the reading of `M`. -/
theorem mulFlip_reading_of_oid {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {M : R.OMap (bw ++ bw) bw} {E : R.OMap bw bw}
    (hD : R.OBimod laws D) (hM : R.OBimod laws M) (hE : R.OBimod laws E)
    (a : ocomp laws D (otensor laws E (oid laws [d])) = D) (b : ocomp laws (otensor laws (oid laws [d]) E) D = D)
    (H : ocomp laws D (otensor laws M (oid laws [d]) : R.OMap ((bw ++ bw) ++ [d]) (bw ++ [d])) =
      ocomp laws (otensor laws (oid laws [d]) M : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ bw))
        (ocomp laws (otensor laws D E : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor laws E D : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))) :
    (wordRd laws M ▷ Pd) ≫ wordRd laws D = (α_ BWd BWd Pd).hom ≫ (BWd ◁ wordRd laws D) ≫ (α_ BWd Pd BWd).inv ≫
      (wordRd laws D ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫ (Pd ◁ wordRd laws M) := by
  have hId : R.OBimod laws (oid laws [d]) := obimod_oid laws [d]
  have e1 : (α_ BWd Pd BWd).inv = 𝟙 _ := rfl
  have e2 : (α_ Pd BWd BWd).hom = 𝟙 _ := rfl
  have e4 : (α_ BWd BWd Pd).hom = 𝟙 _ := rfl
  have h2 := congrArg (wordRd laws) H
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_ocomp laws ?a3 ?a4, wordRd_ocomp laws ?a5 ?a6,
    wordRd_otensor_oid_right laws ?a7, wordRd_otensor_oid_left laws _ ?a8, wordRd_otensor laws ?a9 ?a10,
    wordRd_otensor laws ?a11 ?a12] at h2
  case a1 => exact obimod_otensor hM hId
  case a2 => exact hD
  case a3 => exact obimod_ocomp (obimod_otensor hD hE) (obimod_otensor hE hD)
  case a4 => exact obimod_otensor hId hM
  case a5 => exact obimod_otensor hE hD
  case a6 => exact obimod_otensor hD hE
  case a7 => exact hM
  case a8 => exact hM
  case a9 => exact hE
  case a10 => exact hD
  case a11 => exact hD
  case a12 => exact hE
  exact Chains.mulFlip_of_absorb (P := Pd) (A := BWd) (absorb_left_reading hD hE a)
    (absorb_right_reading hD hE b) (by simpa only [e1, e2, e4, Category.assoc, Category.id_comp] using h2)

end Base

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
