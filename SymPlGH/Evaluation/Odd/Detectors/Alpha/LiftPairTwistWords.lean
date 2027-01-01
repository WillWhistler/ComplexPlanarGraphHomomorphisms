module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairTwist

/-!
# The realized words of two lifts under twisted unitaries, as maps of words (Section 15)

See Section 15.

`LiftTwist.pairRange_twist` and `LiftTwist.pairPass_twist` in the form of maps of words: the products of the range
projections of two sub-objects of powers of probes carried to the realization words, and the cables of the passages of
the powers cut by them, as composites of maps of words (the form of `Alpha.liftPair_range` and
`Alpha.liftPair_realPass` for sub-objects), are intertwined with those of the images by the twisted unitaries of the
words (`LiftTwist.pairRange_twist_words`, `LiftTwist.pairPass_twist_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

variable {L : Type} {read : L → BimCat F} {act : ActualClass (dagger read (bimMonoidalDagger (F := F)))}
  {D : ChainData (dagger read (bimMonoidalDagger (F := F))) act}
  {uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.letter b))
    (SymPlGH.Decision.Spaces.Words.real read (D.letter b))}
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {UR : ∀ k, D.UnitRealization (S k)}

namespace LiftTwist

variable {m m' : ℕ} {k₁ k₂ k₃ k₄ : Pk} {X₁ X₂ X₃ X₄ : Words read} {j₁ : X₁ ⟶ (S k₁).power m}
  {j₂ : X₂ ⟶ (S k₂).power m} {j₃ : X₃ ⟶ (S k₃).power m'} {j₄ : X₄ ⟶ (S k₄).power m'}
  (T : LiftTwist D uL UR m k₁ k₂ j₁ j₂) (U : LiftTwist D uL UR m' k₃ k₄ j₃ j₄)

set_option hygiene false in
local notation "dA" => (dagger read (bimMonoidalDagger (F := F))).adjoint

set_option hygiene false in
local notation "pI" k:max n:max => Detectors.Alpha.powIncl (fun k => (UR k).toReal) k n

set_option hygiene false in
local notation "PWm" => Detectors.Alpha.pw [true, false, true, false] m

set_option hygiene false in
local notation "PWm'" => Detectors.Alpha.pw [true, false, true, false] m'

include T U in
/-- **The product of the range projections of two sub-objects carried to the realization words**, as a map of words,
is intertwined with that of the images. -/
theorem pairRange_twist_words :
    (wordTwist D D uL (PWm ++ PWm')).U *
      mat ((D.appendIso PWm PWm').hom ≫ ((dA (pI k₁ m) ≫ (dA j₁ ≫ j₁) ≫ pI k₁ m) ⊗ₘ
        (dA (pI k₃ m') ≫ (dA j₃ ≫ j₃) ≫ pI k₃ m')) ≫ (D.appendIso PWm PWm').inv).hom =
    mat ((D.appendIso PWm PWm').hom ≫ ((dA (pI k₂ m) ≫ (dA j₂ ≫ j₂) ≫ pI k₂ m) ⊗ₘ
        (dA (pI k₄ m') ≫ (dA j₄ ≫ j₄) ≫ pI k₄ m')) ≫ (D.appendIso PWm PWm').inv).hom *
      (wordTwist D D uL (PWm ++ PWm')).U := by
  simp only [InducedCategory.comp_hom, BimCat.appendIso_hom_hom]
  exact pairRange_twist T U

include T U in
/-- **The cable of the passages of the powers of two probes, cut by the range projections of two sub-objects and
carried to the realization words**, as a map of words, is intertwined with that of the images. -/
theorem pairPass_twist_words (W : List Bool) :
    ((wordTwist D D uL W).tensor (wordTwist D D uL (PWm ++ PWm'))).U *
      mat ((((D.appendIso PWm PWm').hom ≫ ((dA (pI k₁ m) ≫ (dA j₁ ≫ j₁)) ⊗ₘ (dA (pI k₃ m') ≫ (dA j₃ ≫ j₃)))) ▷
          D.wordObj W) ≫
        (D.cablePassage (fun b => ((S k₁).powerPassage b m).tensorLeft ((S k₃).powerPassage b m')) W).map ≫
        (D.wordObj W ◁ ((((dA j₁ ≫ j₁) ≫ pI k₁ m) ⊗ₘ ((dA j₃ ≫ j₃) ≫ pI k₃ m')) ≫
          (D.appendIso PWm PWm').inv))).hom =
    mat ((((D.appendIso PWm PWm').hom ≫ ((dA (pI k₂ m) ≫ (dA j₂ ≫ j₂)) ⊗ₘ (dA (pI k₄ m') ≫ (dA j₄ ≫ j₄)))) ▷
          D.wordObj W) ≫
        (D.cablePassage (fun b => ((S k₂).powerPassage b m).tensorLeft ((S k₄).powerPassage b m')) W).map ≫
        (D.wordObj W ◁ ((((dA j₂ ≫ j₂) ≫ pI k₂ m) ⊗ₘ ((dA j₄ ≫ j₄) ≫ pI k₄ m')) ≫
          (D.appendIso PWm PWm').inv))).hom *
      ((wordTwist D D uL (PWm ++ PWm')).tensor (wordTwist D D uL W)).U := by
  simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, ReadWords.whiskerLeft_hom,
    ReadWords.whiskerRight_hom, ReadWords.dagger_adjoint_hom, BimCat.appendIso_hom_hom]
  exact pairPass_twist T U W

end LiftTwist

end BimCat

end SymPlGH.Evaluation.Odd.Chains
