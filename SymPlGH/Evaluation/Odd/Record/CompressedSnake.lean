module

public import SymPlGH.Evaluation.Odd.Record.BlockPairingTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The snake identity of a pairing compressed by a projection (Lemma 15.17)

Lemma 15.17 (the snake identity of the Frobenius cup of the vacuum).

For a self-pairing `(η, ε)` of an object `X` and an idempotent `e` of `X`, the snake composite of the compressed pairing
`(η (e ⊗ e), (e ⊗ e) ε)` around `e` is `e eᘁ e` (`sandwich_snake`). For a self-pairing of an opened word read from
opened maps whose cap is the adjoint of its cup, the opened snake identity of the compressed pairing gives `e g e = e`
for the mate `g` of `e` (`RecordDatum.OPairing.sandwich_of_snake`), the premise of
`RecordDatum.OPairing.block_cap_selfMate`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Sandwich

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The snake composite of a self-pairing compressed by an idempotent** `e` is `e eᘁ e`. -/
theorem sandwich_snake {X : C} [ExactPairing X X] (e : X ⟶ X) (he : e ≫ e = e) :
    letI : HasRightDual X := ⟨X⟩
    (ρ_ X).inv ≫ (e ⊗ₘ (η_ X X ≫ (e ⊗ₘ e))) ≫ (α_ X X X).inv ≫ (((e ⊗ₘ e) ≫ ε_ X X) ⊗ₘ e) ≫ (λ_ X).hom =
      e ≫ eᘁ ≫ e := by
  letI : HasRightDual X := ⟨X⟩
  rw [rightAdjointMate_comp]
  have h2 : (e ⊗ₘ e) ≫ (X ◁ e) = e ⊗ₘ e := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, he]
  have h1 : (e ⊗ₘ e) ≫ (e ▷ X) = e ⊗ₘ e := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight, he]
  -- normalize
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc]
  rw [← associator_inv_naturality_right_assoc, ← associator_inv_naturality_left_assoc,
    ← associator_inv_naturality_middle_assoc]
  rw [whisker_exchange_assoc e (X ◁ e), whisker_exchange_assoc e (X ◁ e), whisker_exchange_assoc e (e ▷ X),
    whisker_exchange_assoc e (η_ X X), ← rightUnitor_inv_naturality_assoc, ← Category.assoc e e, he]
  have k : X ◁ (e ▷ X) ≫ X ◁ (X ◁ e) ≫ X ◁ (X ◁ e) ≫ X ◁ (e ▷ X) = X ◁ (e ▷ X) ≫ X ◁ (X ◁ e) := by
    simp only [← MonoidalCategory.whiskerLeft_comp]
    congr 1
    rw [← Category.assoc (X ◁ e), ← MonoidalCategory.whiskerLeft_comp, he]
    rw [whisker_exchange, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, he]
  rw [reassoc_of% k]

end Sandwich

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace OPairing

variable {w : List (Fin R.letters)}

set_option maxHeartbeats 800000 in
/-- **The snake identity of a self-pairing compressed by a projection** gives `e g e = e` for the mate `g` of `e`:
for a self-pairing of an opened word whose cap is the adjoint of its cup and a self-adjoint idempotent bimodule map
`e`, if the compressed cap `F = cap (e ⊗ e)` and its adjoint satisfy the opened snake identity
`(F ⊗ e)(e ⊗ F^*) = e`, then `e (obend e) e = e`. -/
theorem sandwich_of_snake (P : OPairing laws w w)
    (hdag : P.P.evaluation' = (wordDagger laws).adjoint P.P.coevaluation')
    {e : R.OMap w w} (he : R.OBimod laws e) (hee : ocomp laws e e = e) (hea : oadj laws e = e)
    (hs : ocomp laws (ocast R (List.append_assoc w w w) rfl
        (otensor laws (ocomp laws P.cap (otensor laws e e)) e))
      (ocast R (List.append_nil w) rfl (otensor laws e (oadj laws (ocomp laws P.cap (otensor laws e e))))) = e) :
    ocomp laws e (ocomp laws (obend P P e) e) = e := by
  have hF : R.OBimod laws (ocomp laws P.cap (otensor laws e e)) := obimod_ocomp P.obimod_cap (obimod_otensor he he)
  have hFa := obimod_oadj laws hF
  have hg : R.OBimod laws (obend P P e) := obimod_obend P P he
  have hea' : (wordDagger laws).adjoint (wordRd laws e) = wordRd laws e := by rw [← wordRd_oadj laws he, hea]
  have hee' : wordRd laws e ≫ wordRd laws e = wordRd laws e := by rw [← wordRd_ocomp laws he he, hee]
  have heta : (wordDagger laws).adjoint P.P.evaluation' = P.P.coevaluation' := by
    rw [hdag, (wordDagger laws).adjoint_adjoint]
  have rF : wordRd laws (ocomp laws P.cap (otensor laws e e)) = (wordRd laws e ⊗ₘ wordRd laws e) ≫ P.P.evaluation' := by
    rw [wordRd_ocomp laws (obimod_otensor he he) P.obimod_cap, wordRd_otensor laws he he, ← P.hcap]
  have rFa : wordRd laws (oadj laws (ocomp laws P.cap (otensor laws e e))) =
      P.P.coevaluation' ≫ (wordRd laws e ⊗ₘ wordRd laws e) := by
    rw [wordRd_oadj laws hF, rF, (wordDagger laws).adjoint_comp, heta, MonoidalCategory.tensorHom_def,
      (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerRight, (wordDagger laws).adjoint_whiskerLeft,
      hea']
    rw [MonoidalCategory.whisker_exchange]
  have k := congrArg (wordRd laws) hs
  rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor he hFa)) (obimod_ocast _ _ (obimod_otensor hF he)),
    wordRd_ocast, wordRd_ocast, wordRd_otensor laws he hFa, wordRd_otensor laws hF he, rF, rFa] at k
  have key := @sandwich_snake (WordCat laws) _ _ ⟨w⟩ P.P (wordRd laws e) hee'
  have hgr := wordRd_obend P P he
  have k' : (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ (wordRd laws e ⊗ₘ (P.P.coevaluation' ≫ (wordRd laws e ⊗ₘ wordRd laws e))) ≫
      (α_ (⟨w⟩ : WordCat laws) ⟨w⟩ ⟨w⟩).inv ≫
        (((wordRd laws e ⊗ₘ wordRd laws e) ≫ P.P.evaluation') ⊗ₘ wordRd laws e) ≫ (λ_ (⟨w⟩ : WordCat laws)).hom =
      wordRd laws e := by
    rw [word_rightUnitor_inv, word_assoc_inv, word_leftUnitor_hom]
    refine Eq.trans ?_ k
    simp only [Category.assoc, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc]
    erw [Category.comp_id]
  refine wordRd_injective laws (obimod_ocomp he (obimod_ocomp hg he)) he ?_
  rw [wordRd_ocomp laws (obimod_ocomp hg he) he, wordRd_ocomp laws he hg, hgr, Category.assoc]
  exact key.symm.trans k'

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
