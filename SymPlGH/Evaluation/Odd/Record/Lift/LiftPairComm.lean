module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairRays
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Braided commutativity of an algebra on two lift ranges, read on the words (Lemma 15.17)

Lemma 15.17 and Section 44.

`liftPair_cable_mul`: the self-crossing of the word of two lift ranges in `Tc` fixing the product of the algebra of
the self-adjoint ranges gives, on the block of the lift word, that the cable of the passages of the two lift
detectors through the lift word fixes the product of the algebra on the lift word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric
  Envelope.uniqueEntE Envelope.uniqueEntU Envelope.uniqueEntT

universe u v

section LiftPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

open scoped Notation.E Notation.XsL Record.Notation.GsL Notation.RL

variable {x₁ x₂ : Ξ}

/-- **Braided commutativity of an algebra on two lift ranges, read on the words**: when the cabled self-crossing of
the word of the two lift ranges fixes the product of the algebra of the self-adjoint ranges of `Tc`, the cable of
the passages of the two lift detectors through the lift word fixes the product of the algebra on the lift word. -/
theorem liftPair_cable_mul {B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))} (L : LiftPairLaws X B)
    (hcomm : (RL).tcRangeCentralLetters.crossing (.tensor (.letter x₁) (.letter x₂))
        (SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂))) ≫
          (liftPairRange real ru hru fix hut law symm L).mul = (liftPairRange real ru hru fix hut law symm L).mul) :
    (Envelope.ent (((liftPairCmp X x₁ x₂).inv ⊗ₘ (liftPairCmp X x₁ x₂).inv) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom))).hom ≫ B.mul = B.mul := by
  have h1 : liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫ (liftPairAmb X B).mul = (liftPairAmb X B).mul :=
    congrArg rangeUnd hcomm
  have hV := liftPairCmp_adjoint (d := d) X (x₁ := x₁) (x₂ := x₂)
  have e1 : (liftPairAmb X B).mul = ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom) ≫
      (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul ≫ (liftPairCmp X x₁ x₂).inv := by
    change ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom) ≫
      (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul ≫
        (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom = _
    rw [hV]
  rw [e1] at h1
  have h2 : (((liftPairCmp X x₁ x₂).inv ⊗ₘ (liftPairCmp X x₁ x₂).inv) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom)) ≫
      (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul =
      (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul := by
    have h3 := congrArg (fun t => ((liftPairCmp X x₁ x₂).inv ⊗ₘ (liftPairCmp X x₁ x₂).inv) ≫ t ≫
      (liftPairCmp X x₁ x₂).hom) h1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at h3
    simpa only [Category.assoc] using h3
  have h4 := congrArg Envelope.ent h2
  rw [Envelope.ent_comp] at h4
  exact congrArg InducedCategory.Hom.hom h4

end LiftPair

end SymPlGH.Evaluation.Odd.Detectors.Alpha
