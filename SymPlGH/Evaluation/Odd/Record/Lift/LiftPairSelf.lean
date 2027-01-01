module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairComm
public import SymPlGH.Evaluation.Odd.Codes.TwistSelfCross
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The self-crossing of the word of two lift ranges as the cable of the four crossings (Lemma 15.16
preamble, Lemma 15.17)

Lemma 15.16 preamble (the passage of a detector through a word is cabled from its passages
through the letters), Lemma 15.17.

* `Codes.detectorCable_eq_pairSelfCross`: the cable of the passages of a pair of detectors through a pair is the
  self-crossing `pairSelfCross` of the four crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {R L : C}

/-- **The cable of the passages of a pair through a pair is the self-crossing of the pair**: passing the second
letter of the first pair through the second pair and then the first letter is passing the first pair through the
first letter of the second pair and then through its second letter. -/
theorem detectorCable_eq_pairSelfCross (cRR : R ⊗ R ⟶ R ⊗ R) (cLR : L ⊗ R ⟶ R ⊗ L) (cRL : R ⊗ L ⟶ L ⊗ R)
    (cLL : L ⊗ L ⟶ L ⊗ L) :
    (α_ R L (R ⊗ L)).hom ≫ (R ◁ ((α_ L R L).inv ≫ (cLR ▷ L) ≫ (α_ R L L).hom ≫ (R ◁ cLL) ≫ (α_ R L L).inv)) ≫
        (α_ R (R ⊗ L) L).inv ≫ (((α_ R R L).inv ≫ (cRR ▷ L) ≫ (α_ R R L).hom ≫ (R ◁ cRL) ≫ (α_ R L R).inv) ▷ L) ≫
        (α_ (R ⊗ L) R L).hom =
      pairSelfCross cRR cLR cRL cLL := by
  have hx : ((R ⊗ R) ◁ cLL) ≫ (cRR ▷ (L ⊗ L)) = (cRR ▷ (L ⊗ L)) ≫ ((R ⊗ R) ◁ cLL) :=
    MonoidalCategory.whisker_exchange cRR cLL
  calc _ = 𝟙 _ ⊗≫ (R ◁ cLR ▷ L) ⊗≫ (((R ⊗ R) ◁ cLL) ≫ (cRR ▷ (L ⊗ L))) ⊗≫ (R ◁ cRL ▷ L) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (R ◁ cLR ▷ L) ⊗≫ ((cRR ▷ (L ⊗ L)) ≫ ((R ⊗ R) ◁ cLL)) ⊗≫ (R ◁ cRL ▷ L) ⊗≫ 𝟙 _ := by
        rw [hx]
    _ = pairSelfCross cRR cLR cRL cLL := by
        unfold pairSelfCross pairCross
        monoidal

end SymPlGH.Evaluation.Odd.Codes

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

/-- The block of the inverse comparison with the one-word object is the identity. -/
theorem ent_liftPairCmp_inv : Envelope.ent (liftPairCmp X x₁ x₂).inv = 𝟙 _ := by
  have e : Envelope.ent (liftPairCmp X x₁ x₂).inv =
      (AWords.dagger d (lobj X)).adjoint (Envelope.ent (liftPairCmp X x₁ x₂).hom) := by
    rw [← liftPairCmp_adjoint (d := d) X (x₁ := x₁) (x₂ := x₂)]
    rfl
  rw [e, ent_liftPairCmp_hom]
  exact (AWords.dagger d (lobj X)).adjoint_id _

/-- **The block of the conjugated self-crossing of the word of two lift ranges is the self-crossing of the four
crossings of the lifts** (Lemma 15.16 preamble). -/
theorem ent_liftPairCross_hom :
    (Envelope.ent (((liftPairCmp X x₁ x₂).inv ⊗ₘ (liftPairCmp X x₁ x₂).inv) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
        ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom))).hom =
      Codes.pairSelfCross (liftCross real X x₁ x₁) (liftCross real X x₂ x₁) (liftCross real X x₁ x₂)
        (liftCross real X x₂ x₂) := by
  have h1 : Envelope.ent (liftPairCmp X x₁ x₂).inv ⊗ₘ Envelope.ent (liftPairCmp X x₁ x₂).inv = 𝟙 _ := by
    rw [ent_liftPairCmp_inv]
    exact MonoidalCategory.id_tensorHom_id _ _
  have h2 : Envelope.ent (liftPairCmp X x₁ x₂).hom ⊗ₘ Envelope.ent (liftPairCmp X x₁ x₂).hom = 𝟙 _ := by
    rw [ent_liftPairCmp_hom]
    exact MonoidalCategory.id_tensorHom_id _ _
  rw [liftPairCrossE_eq, Envelope.ent_comp, Envelope.ent_comp, Envelope.ent_tensorHom, Envelope.ent_tensorHom, h1, h2]
  erw [Category.id_comp, Category.comp_id]
  simp only [Envelope.ent_comp, Envelope.ent_associator_hom, Envelope.ent_associator_inv, Envelope.ent_whiskerLeft,
    Envelope.ent_whiskerRight, ent_liftPassE, InducedCategory.comp_hom]
  exact Codes.detectorCable_eq_pairSelfCross (liftCross real X x₁ x₁) (liftCross real X x₂ x₁)
    (liftCross real X x₁ x₂) (liftCross real X x₂ x₂)

end LiftPair

end SymPlGH.Evaluation.Odd.Detectors.Alpha
