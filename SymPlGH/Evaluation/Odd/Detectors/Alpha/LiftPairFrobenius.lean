module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Ranges
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.EmbedRangeFrobenius
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusPull
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusTc
public import SymPlGH.Evaluation.Odd.Fine.RangeKaroubi
public import SymPlGH.Evaluation.Odd.Detectors.CentralReduction
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# A range Frobenius algebra on two lift ranges as an algebra of the detector ranges (Lemma 15.17 and Section 44)

Lemma 15.17 (`J` a range in `X_t ⊗ X_f`, a special dagger Frobenius algebra with the
unscaled unit `ι ⊗ ι`), Lemma 15.16 (a map of words carrying the product state to the product
state, with an actual realization, is natural for every detector), Section 44.

For a range Frobenius algebra `B` on the tensor `X₁ ⊗ X₂` of the ranges of two total-zero lifts whose product and unit
are multiples of an unscaled product `m₀` and an unscaled unit `u₀`, where `u₀` is the tensor of the states of the two
lifts, fixed by the projection, the unit of `m₀`, and the projection, `m₀` and `u₀` are actual:

* `liftPairAmb`: the algebra in the ambient on the tensor of the two one-letter objects, the embedding of `B` pulled
  back along the comparison `E X₁ ⊗ E X₂ ≅ E (X₁ ⊗ X₂)`; its projection, product and unit are natural for every
  detector (`liftPairAmb_e_natural`, `liftPairAmb_mul_natural`, `liftPairAmb_unit_natural`);
* `liftPairTc`: the algebra of `Tc` on the tensor of the two detector objects;
* `liftPairRange`: **the algebra of the self-adjoint ranges of `Tc` on the reading of the word of the two detector
  ranges**, the form consumed by the compression to the simple-unit corners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile.Bal
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

universe u v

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

/-- The word of two lift letters. -/
abbrev liftPairWord (x₁ x₂ : Ξ) : AWords (lobj X) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))

/-- **The hypotheses on an algebra on two lift ranges**: its product and unit are multiples of an unscaled product and
an unscaled unit; the unscaled unit is the tensor of the states of the lifts, fixed by the projection and a unit of
the unscaled product; the projection, the unscaled product and the unscaled unit are actual. -/
structure LiftPairLaws {x₁ x₂ : Ξ} (B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))) where
  m₀ : aread (lobj X) (liftPairWord X x₁ x₂) ⊗ aread (lobj X) (liftPairWord X x₁ x₂) ⟶
    aread (lobj X) (liftPairWord X x₁ x₂)
  u₀ : 𝟙_ C ⟶ aread (lobj X) (liftPairWord X x₁ x₂)
  a : ℂ
  b : ℂ
  hmul : B.mul = a • m₀
  hunit : B.unit = b • u₀
  hstate : u₀ = (λ_ (𝟙_ C)).inv ≫ (lstate X (.inr (.inr x₁)) ⊗ₘ lstate X (.inr (.inr x₂)))
  he : u₀ ≫ B.e = u₀
  hm : (λ_ (𝟙_ C)).inv ≫ (u₀ ⊗ₘ u₀) ≫ m₀ = u₀
  ea : B.e ∈ act.actual
  ma : m₀ ∈ act.actual
  ua : u₀ ∈ act.actual

variable {x₁ x₂ : Ξ} (B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂)))

/-- The comparison of the tensor of two one-letter objects with the one-word object of their tensor. -/
abbrev liftPairCmp (x₁ x₂ : Ξ) :=
  embeddingTensorIso (C := AWords (lobj X)) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁)))
    (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))

/-- The adjoint of the pair comparison of two lifts is its inverse. -/
theorem liftPairCmp_adjoint :
    (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom = (liftPairCmp X x₁ x₂).inv :=
  embeddingTensorIso_adjoint X _ _

/-- The pair comparison of two lifts is a coisometry in the envelope. -/
theorem liftPairCmp_proj :
    (Envelope.monoidalDagger (AWords.dagger d (lobj X))).adjoint (liftPairCmp X x₁ x₂).hom ≫
      (liftPairCmp X x₁ x₂).hom = 𝟙 _ := by
  have h := liftPairCmp_adjoint (d := d) X (x₁ := x₁) (x₂ := x₂)
  change (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom ≫ (liftPairCmp X x₁ x₂).hom = 𝟙 _
  rw [h, Iso.inv_hom_id]

/-- **The algebra on two lift ranges in the ambient**, on the tensor of the two one-letter objects. -/
def liftPairAmb : RangeFrobenius (aAmbientDagger d (lobj X))
    ((E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
      (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) :=
  (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).pull (liftPairCmp X x₁ x₂).hom
    (by rw [liftPairCmp_proj, Category.comp_id]) (by rw [reassoc_of% liftPairCmp_proj])

variable {X B} (L : LiftPairLaws X B)

include L in
/-- The word detectors are natural for the pair projection. -/
theorem liftPairWord_natural_e (y : Ξ) :
    (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
      (InducedCategory.homMk B.e : liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂) :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := liftPairWord X x₁ x₂)
    (V := liftPairWord X x₁ x₂) B.e
    (by
      change ((λ_ (𝟙_ C)).inv ≫ (lstate X _ ⊗ₘ lstate X _)) ≫ B.e = (λ_ (𝟙_ C)).inv ≫ (lstate X _ ⊗ₘ lstate X _)
      have h := L.he
      rw [L.hstate] at h
      exact h)
    (DetectorFamily.realize_actual L.ea) y

include L in
/-- The word detectors are natural for the pair multiplication. -/
theorem liftPairWord_natural_m₀ (y : Ξ) :
    (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
      (InducedCategory.homMk L.m₀ : liftPairWord X x₁ x₂ ⊗ liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂) :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (liftPairWord X x₁ x₂) (liftPairWord X x₁ x₂)) (V := liftPairWord X x₁ x₂) L.m₀
    (by
      change ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (lstate X _ ⊗ₘ lstate X _)) ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫ (lstate X _ ⊗ₘ lstate X _)))) ≫ L.m₀ = (λ_ (𝟙_ C)).inv ≫ (lstate X _ ⊗ₘ lstate X _)
      have h := L.hm
      rw [L.hstate] at h
      exact (Category.assoc _ _ _).trans h)
    (DetectorFamily.realize_actual L.ma) y

include L in
/-- The word detectors are natural for the pair unit. -/
theorem liftPairWord_natural_u₀ (y : Ξ) :
    (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
      (InducedCategory.homMk L.u₀ : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂) :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .unit) (V := liftPairWord X x₁ x₂) L.u₀
    (by
      change 𝟙 _ ≫ L.u₀ = (λ_ (𝟙_ C)).inv ≫ (lstate X _ ⊗ₘ lstate X _)
      exact (Category.id_comp _).trans L.hstate)
    (DetectorFamily.realize_actual L.ua) y

/-- The lift detectors are natural for the pair comparison. -/
theorem liftPairCmp_natural (y : Ξ) : (XsL y).Natural (liftPairCmp X x₁ x₂).hom :=
  aNatural_route _ _ _ (fun _ => DetectorPassage.natural_id _)

/-- The lift detectors are natural for the adjoint pair comparison. -/
theorem liftPairCmp_adjoint_natural (y : Ξ) :
    (XsL y).Natural ((aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom) :=
  DetectorPassage.natural_adjoint (liftPairCmp_natural real ru hru fix hut law y)

include L in
/-- **The projection of the algebra on two lift ranges is natural for every detector.** -/
theorem liftPairAmb_e_natural (y : Ξ) : (XsL y).Natural (liftPairAmb X B).e :=
  DetectorPassage.natural_comp (liftPairCmp_natural real ru hru fix hut law y)
    (DetectorPassage.natural_comp
      (aDetector_natural_of_entries _ _ fun _ _ => liftPairWord_natural_e real ru hru fix hut law L y)
      (liftPairCmp_adjoint_natural real ru hru fix hut law y))

include L in
/-- **The product of the algebra on two lift ranges is natural for every detector.** -/
theorem liftPairAmb_mul_natural (y : Ξ) : (XsL y).Natural (liftPairAmb X B).mul := by
  have hm : (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
      (InducedCategory.homMk B.mul : liftPairWord X x₁ x₂ ⊗ liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂) := by
    have e : (InducedCategory.homMk B.mul : liftPairWord X x₁ x₂ ⊗ liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂) =
        L.a • InducedCategory.homMk L.m₀ := by
      apply InducedCategory.hom_ext
      exact L.hmul
    rw [e]
    exact DetectorPassage.natural_smul _ (liftPairWord_natural_m₀ real ru hru fix hut law L y)
  exact DetectorPassage.natural_comp
    (DetectorPassage.natural_tensorHom (liftPairCmp_natural real ru hru fix hut law y)
      (liftPairCmp_natural real ru hru fix hut law y))
    (DetectorPassage.natural_comp (aDetector_natural_of_entries _ _ fun _ _ => hm)
      (liftPairCmp_adjoint_natural real ru hru fix hut law y))

include L in
/-- **The unit of the algebra on two lift ranges is natural for every detector.** -/
theorem liftPairAmb_unit_natural (y : Ξ) : (XsL y).Natural (liftPairAmb X B).unit := by
  have hu : (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
      (InducedCategory.homMk B.unit : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂) := by
    have e : (InducedCategory.homMk B.unit : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂) =
        L.b • InducedCategory.homMk L.u₀ := by
      apply InducedCategory.hom_ext
      exact L.hunit
    rw [e]
    exact DetectorPassage.natural_smul _ (liftPairWord_natural_u₀ real ru hru fix hut law L y)
  exact DetectorPassage.natural_comp (aDetector_natural_of_entries _ _ fun _ _ => hu)
    (liftPairCmp_adjoint_natural real ru hru fix hut law y)

/-- The projections of the lift detector ranges are identities. -/
theorem liftDetectorRanges_tcProj (x : Ξ) : (RL).tcProj x = 𝟙 _ :=
  (tcObj (XsL) (GsL)).ι.map_injective (WideSubcategory.hom_ext _ rfl)

/-- **The algebra on two lift ranges as an algebra of `Tc`**, on the tensor of the two detector objects. -/
def liftPairTc : RangeFrobenius (tcDagger (XsL) (GsL)) ((RL).tcObjOf x₁ ⊗ (RL).tcObjOf x₂) :=
  RangeFrobenius.toTc (T := (RL).tcObjOf x₁ ⊗ (RL).tcObjOf x₂) (liftPairAmb X B)
    (liftPairAmb_e_natural real ru hru fix hut law L) (liftPairAmb_mul_natural real ru hru fix hut law L)
    (liftPairAmb_unit_natural real ru hru fix hut law L)

/-- **The algebra on two lift ranges as an algebra of the self-adjoint ranges of `Tc`**, on the reading of the word of
the two detector ranges (Lemma 15.17 and Section 44). -/
def liftPairRange : RangeFrobenius (DaggerKaroubi.monoidalDagger (tcDagger (XsL) (GsL)))
    (SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂))) :=
  (liftPairTc real ru hru fix hut law symm L).toKaroubi
    (X := SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)))
    (by
      change ((RL).tcProj x₁ ⊗ₘ (RL).tcProj x₂) ≫ _ = _
      rw [liftDetectorRanges_tcProj, liftDetectorRanges_tcProj, MonoidalCategory.id_tensorHom_id, Category.id_comp])

/-- The underlying projection of the pair range algebra is the ambient pair projection. -/
theorem rangeUnd_liftPairRange_e :
    rangeUnd (liftPairRange real ru hru fix hut law symm L).e = (liftPairAmb X B).e := rfl

/-- The underlying multiplication of the pair range algebra is the ambient pair multiplication. -/
theorem rangeUnd_liftPairRange_mul :
    rangeUnd (liftPairRange real ru hru fix hut law symm L).mul = (liftPairAmb X B).mul := rfl

/-- The underlying unit of the pair range algebra is the ambient pair unit. -/
theorem rangeUnd_liftPairRange_unit :
    rangeUnd (liftPairRange real ru hru fix hut law symm L).unit = (liftPairAmb X B).unit := rfl

end SymPlGH.Evaluation.Odd.Detectors.Alpha
