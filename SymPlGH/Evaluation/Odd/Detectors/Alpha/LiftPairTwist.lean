module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossTwist

/-!
# The realized words of two lifts under twisted unitaries (Section 15)

See Section 15.

For a chain datum in the words in letters read as bimodules over the reference, with twisted unitaries `uL` of the
letters `W`, `Wᵛ`, and the slot action at two pairs of sub-objects of powers of probes of a family (`LiftTwist`):

* `LiftTwist.pairRange_twist`: **the product of the range projections of two sub-objects, carried to the realization
  words of the powers, is intertwined** with that of the images by the twisted unitary of the realization word;
* `LiftTwist.pairPass_twist`: **the cable of the passages of the powers of the two probes through a word, cut by the
  range projections and carried to the realization words, is intertwined** with that of the images by the twisted
  unitaries of the words.

These are the twisted forms of `Alpha.liftPair_range` and `Alpha.liftPair_realPass`.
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
  (D : ChainData (dagger read (bimMonoidalDagger (F := F))) act)
  (uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.letter b))
    (SymPlGH.Decision.Spaces.Words.real read (D.letter b)))
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (UR : ∀ k, D.UnitRealization (S k))

/-- The products of two words as a map of twisted correspondences. -/
abbrev twApp (T T' : List Bool) : twWord D D uL T ⊗ twWord D D uL T' ⟶ twWord D D uL (T ++ T') :=
  ⟨(D.appendIso T T').inv.hom, (D.appendIso T T').inv.hom, appendInv_twist D uL T T'⟩

/-- The comparison of words, read as bimodules, is the adjoint of its inverse. -/
theorem appendIso_hom_hom (T T' : List Bool) : (D.appendIso T T').hom.hom = BimCat.adj (D.appendIso T T').inv.hom :=
  (congrArg InducedCategory.Hom.hom (D.appendIso_adjoint_inv T T')).symm

namespace LiftTwist

variable {D uL UR} {m m' : ℕ} {k₁ k₂ k₃ k₄ : Pk} {X₁ X₂ X₃ X₄ : Words read} {j₁ : X₁ ⟶ (S k₁).power m}
  {j₂ : X₂ ⟶ (S k₂).power m} {j₃ : X₃ ⟶ (S k₃).power m'} {j₄ : X₄ ⟶ (S k₄).power m'}
  (T : LiftTwist D uL UR m k₁ k₂ j₁ j₂) (U : LiftTwist D uL UR m' k₃ k₄ j₃ j₄)

/-- The realization of the power of the probe as a map of twisted correspondences. -/
abbrev twPowIncl : twPow D T.uP m ⟶ twWord D D uL (Detectors.Alpha.pw [true, false, true, false] m) :=
  ⟨(Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom,
    (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom, powIncl_twist D uL UR k₁ k₂ T.uP T.real m⟩

/-- The range projection of the sub-object as a map of twisted correspondences. -/
abbrev twProj : twPow D T.uP m ⟶ twPow D T.uP m :=
  ⟨BimCat.adj j₁.hom ≫ j₁.hom, BimCat.adj j₂.hom ≫ j₂.hom, T.proj⟩

/-- The passage of the power of the probe through a letter as a map of twisted correspondences. -/
abbrev twPowPass (b : Bool) : twPow D T.uP m ⊗ twLetter D D uL b ⟶ twLetter D D uL b ⊗ twPow D T.uP m :=
  ⟨((S k₁).powerPassage b m).map.hom, ((S k₂).powerPassage b m).map.hom,
    powerPassage_twist D uL T.uP T.letters b m⟩

include T U in
/-- **The product of the range projections of two sub-objects carried to the realization words is intertwined** with
that of the images. -/
theorem pairRange_twist :
    (wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] m ++
      Detectors.Alpha.pw [true, false, true, false] m')).U *
      mat (BimCat.adj (D.appendIso (Detectors.Alpha.pw [true, false, true, false] m) (Detectors.Alpha.pw [true,
          false, true, false] m')).inv.hom ≫
        ((BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom ≫ (BimCat.adj j₁.hom ≫ j₁.hom) ≫
          (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom) ⊗ₘ
        (BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₃ m').hom ≫ (BimCat.adj j₃.hom ≫ j₃.hom) ≫
          (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₃ m').hom)) ≫ (D.appendIso (Detectors.Alpha.pw [true,
              false, true, false] m) (Detectors.Alpha.pw [true, false, true, false] m')).inv.hom) =
    mat (BimCat.adj (D.appendIso (Detectors.Alpha.pw [true, false, true, false] m) (Detectors.Alpha.pw [true, false,
        true, false] m')).inv.hom ≫
        ((BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom ≫ (BimCat.adj j₂.hom ≫ j₂.hom) ≫
          (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom) ⊗ₘ
        (BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₄ m').hom ≫ (BimCat.adj j₄.hom ≫ j₄.hom) ≫
          (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₄ m').hom)) ≫ (D.appendIso (Detectors.Alpha.pw [true,
              false, true, false] m) (Detectors.Alpha.pw [true, false, true, false] m')).inv.hom) *
      (wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] m ++
        Detectors.Alpha.pw [true, false, true, false] m')).U :=
  (Twisted.Hom.adj (twApp D uL _ _) ≫
    ((Twisted.Hom.adj T.twPowIncl ≫ T.twProj ≫ T.twPowIncl) ⊗ₘ (Twisted.Hom.adj U.twPowIncl ≫ U.twProj ≫ U.twPowIncl)) ≫
    twApp D uL _ _).comm

include T U in
/-- **The cable of the passages of the powers of two probes, cut by the range projections of two sub-objects and
carried to the realization words, is intertwined** with that of the images by the twisted unitaries of the words. -/
theorem pairPass_twist (W : List Bool) :
    ((wordTwist D D uL W).tensor (wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] m ++
      Detectors.Alpha.pw [true, false, true, false] m'))).U *
      mat (((BimCat.adj (D.appendIso (Detectors.Alpha.pw [true, false, true, false] m) (Detectors.Alpha.pw [true,
          false, true, false] m')).inv.hom ≫
          ((BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom ≫ (BimCat.adj j₁.hom ≫ j₁.hom)) ⊗ₘ
          (BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₃ m').hom ≫ (BimCat.adj j₃.hom ≫ j₃.hom))))
          ▷ SymPlGH.Decision.Spaces.Words.real read (D.wordObj W)) ≫
        (D.cablePassage (fun b => ((S k₁).powerPassage b m).tensorLeft ((S k₃).powerPassage b m')) W).map.hom ≫
        (SymPlGH.Decision.Spaces.Words.real read (D.wordObj W) ◁
          ((((BimCat.adj j₁.hom ≫ j₁.hom) ≫ (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom) ⊗ₘ
            ((BimCat.adj j₃.hom ≫ j₃.hom) ≫ (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₃ m').hom)) ≫
              (D.appendIso (Detectors.Alpha.pw [true, false, true, false] m) (Detectors.Alpha.pw [true, false, true,
                  false] m')).inv.hom))) =
    mat (((BimCat.adj (D.appendIso (Detectors.Alpha.pw [true, false, true, false] m) (Detectors.Alpha.pw [true,
        false, true, false] m')).inv.hom ≫
          ((BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom ≫ (BimCat.adj j₂.hom ≫ j₂.hom)) ⊗ₘ
          (BimCat.adj (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₄ m').hom ≫ (BimCat.adj j₄.hom ≫ j₄.hom))))
          ▷ SymPlGH.Decision.Spaces.Words.real read (D.wordObj W)) ≫
        (D.cablePassage (fun b => ((S k₂).powerPassage b m).tensorLeft ((S k₄).powerPassage b m')) W).map.hom ≫
        (SymPlGH.Decision.Spaces.Words.real read (D.wordObj W) ◁
          ((((BimCat.adj j₂.hom ≫ j₂.hom) ≫ (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom) ⊗ₘ
            ((BimCat.adj j₄.hom ≫ j₄.hom) ≫ (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₄ m').hom)) ≫
              (D.appendIso (Detectors.Alpha.pw [true, false, true, false] m) (Detectors.Alpha.pw [true, false, true,
                  false] m')).inv.hom))) *
      ((wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] m ++
        Detectors.Alpha.pw [true, false, true, false] m')).tensor (wordTwist D D uL W)).U := by
  have hp : ∀ b, ((uL b).tensor ((powTwist D T.uP m).tensor (powTwist D U.uP m'))).U *
      mat (((S k₁).powerPassage b m).tensorLeft ((S k₃).powerPassage b m')).map.hom =
        mat (((S k₂).powerPassage b m).tensorLeft ((S k₄).powerPassage b m')).map.hom *
          (((powTwist D T.uP m).tensor (powTwist D U.uP m')).tensor (uL b)).U := fun b =>
    ((α_ (twPow D T.uP m) (twPow D U.uP m') (twLetter D D uL b)).hom ≫ (twPow D T.uP m ◁ U.twPowPass b) ≫
      (α_ (twPow D T.uP m) (twLetter D D uL b) (twPow D U.uP m')).inv ≫ (T.twPowPass b ▷ twPow D U.uP m') ≫
      (α_ (twLetter D D uL b) (twPow D T.uP m) (twPow D U.uP m')).hom).comm
  exact (((Twisted.Hom.adj (twApp D uL _ _) ≫
      ((Twisted.Hom.adj T.twPowIncl ≫ T.twProj) ⊗ₘ (Twisted.Hom.adj U.twPowIncl ≫ U.twProj))) ▷ twWord D D uL W) ≫
    (⟨_, _, cablePassage_twist (X₁ := (S k₁).power m ⊗ (S k₃).power m') (X₂ := (S k₂).power m ⊗ (S k₄).power m')
      D D uL (fun b => ((S k₁).powerPassage b m).tensorLeft ((S k₃).powerPassage b m'))
      (fun b => ((S k₂).powerPassage b m).tensorLeft ((S k₄).powerPassage b m'))
      ((powTwist D T.uP m).tensor (powTwist D U.uP m')) hp W⟩ :
      (twPow D T.uP m ⊗ twPow D U.uP m') ⊗ twWord D D uL W ⟶ twWord D D uL W ⊗ (twPow D T.uP m ⊗ twPow D U.uP m')) ≫
    (twWord D D uL W ◁ (((T.twProj ≫ T.twPowIncl) ⊗ₘ (U.twProj ≫ U.twPowIncl)) ≫ twApp D uL _ _))).comm

end LiftTwist

end BimCat

end SymPlGH.Evaluation.Odd.Chains
