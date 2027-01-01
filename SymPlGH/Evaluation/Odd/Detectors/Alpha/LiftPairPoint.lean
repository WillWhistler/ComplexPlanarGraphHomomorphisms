module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairCentral
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.EmbedRangePoint
public import SymPlGH.Evaluation.Odd.Detectors.RangePointIdeal
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairRays
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation

/-!
# A central idempotent point of the algebra on two lift ranges, from its laws on the lift word (Lemma 15.17)

Lemma 15.17 (the inclusion of the units of the diagonal ideals is a central idempotent by the
product computation; the diagonal ideals are commutative), decision (Section 44).

A point `g` of the range of an algebra `B` on the word of two lift letters, natural for the lift detectors and passed
by the pair as through the unit, is a point of the range algebra `liftPairRange` of `Tc` (through the one-summand point
and the comparison with the one-word object). **When `g` is a central idempotent point with a braided commutative
ideal on the lift word**, with the self-crossing of the lift word read on the one-word object, and the unit of `B` a
map out of `g` through a natural endomorphism, **the same holds for its point of `liftPairRange`**
(`liftPairRange_pointIdeal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Words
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

open scoped Notation.E Notation.FL Notation.RL

/-- `((E).obj Y).ι` has exactly one element. -/
local instance uniqueEmbLPP (Y : AWords (lobj X)) : Unique ((E).obj Y).ι := inferInstanceAs (Unique Unit)

/-- `Unit × Unit` has exactly one element. -/
local instance uniqueUnitPairLPP : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩

/-- `(A ⊗ B).ι` has exactly one element. -/
local instance uniqueTensorLPP (A B : AAmbient (lobj X)) [Unique A.ι] [Unique B.ι] : Unique (A ⊗ B).ι := by
  change Unique (A.ι × B.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

variable {x₁ x₂ : Ξ}


/-- **The self-crossing of the lift word, read on the one-word object**: the block of the cabled self-crossing of the
word of two lift ranges conjugated by the comparison with the one-word object. -/
abbrev liftPairCrossW (x₁ x₂ : Ξ) :
    aread (lobj X) (liftPairWord X x₁ x₂) ⊗ aread (lobj X) (liftPairWord X x₁ x₂) ⟶
      aread (lobj X) (liftPairWord X x₁ x₂) ⊗ aread (lobj X) (liftPairWord X x₁ x₂) :=
  ((((aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom ⊗ₘ
      (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom) ≫
      liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫
      ((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom) : Mat_.Hom _ _) ((), ()) ((), ())).hom

/-- The ambient point of a point of the lift word: the one-block point through the comparison with the one-word
object. -/
abbrev liftPairPtAmb (g : 𝟙_ C ⟶ aread (lobj X) (liftPairWord X x₁ x₂)) :
    𝟙_ (AAmbient (lobj X)) ⟶ (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
      (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))) :=
  Envelope.embPt (InducedCategory.homMk g : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂) ≫
    (aAmbientDagger d (lobj X)).adjoint (liftPairCmp X x₁ x₂).hom

/-- **The ambient point of a point of the lift word is given summandwise.** -/
theorem liftPairPtAmb_route (g : 𝟙_ C ⟶ aread (lobj X) (liftPairWord X x₁ x₂)) :
    liftPairPtAmb X g = route (X := 𝟙_ (AAmbient (lobj X)))
      (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      (Equiv.prodUnique Unit Unit).symm
      (fun _ => (InducedCategory.homMk g : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂)) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  have hr : ∀ (g' : ∀ _ : Unit, 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂),
      route (X := 𝟙_ (AAmbient (lobj X)))
        (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
          (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) (Equiv.prodUnique Unit Unit).symm g' ()
        ((), ()) = g' () :=
    fun g' => by
      unfold route
      split_ifs with h
      · exact (congrArg (g' () ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
      · exact absurd rfl h
  rw [hr]
  change ((Envelope.unitMap fun _ => (InducedCategory.homMk g : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂)) ≫
    (Envelope.monoidalDagger (AWords.dagger d (lobj X))).adjoint (liftPairCmp X x₁ x₂).hom) () ((), ()) = _
  simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply,
    Envelope.monoidalDagger_adjoint_apply]
  apply InducedCategory.hom_ext
  change g ≫ d.adjoint (𝟙 _) = g
  rw [d.adjoint_id, Category.comp_id]

set_option maxHeartbeats 800000 in
/-- **A central idempotent point on the lift word gives one of the algebra on two lift ranges** (Lemma 15.17). -/
theorem liftPairRange_pointIdeal (B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))) (L : LiftPairLaws X B)
    (g : 𝟙_ C ⟶ aread (lobj X) (liftPairWord X x₁ x₂))
    (hgN : ∀ y, (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
        (InducedCategory.homMk g : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂))
    (hgu : ∀ v, ObjNatural (Passage.ofUnit (aread (lobj X) v)) (liftPairPass real ru X hru fix hut law x₁ x₂ v) g)
    (hq : g ≫ B.e = g) (hc : RangeFrobenius.carrierL B.mul g = RangeFrobenius.carrierR B.mul g)
    (hxx : g ≫ RangeFrobenius.carrierL B.mul g = g)
    (Xw : aread (lobj X) (liftPairWord X x₁ x₂) ⊗ aread (lobj X) (liftPairWord X x₁ x₂) ⟶
      aread (lobj X) (liftPairWord X x₁ x₂) ⊗ aread (lobj X) (liftPairWord X x₁ x₂))
    (hXw : Xw = liftPairCrossW real ru X hru fix hut law symm x₁ x₂)
    (hcomm : (RangeFrobenius.carrierL B.mul g ⊗ₘ RangeFrobenius.carrierL B.mul g) ≫ Xw ≫ B.mul =
      (RangeFrobenius.carrierL B.mul g ⊗ₘ RangeFrobenius.carrierL B.mul g) ≫ B.mul)
    (s : aread (lobj X) (liftPairWord X x₁ x₂) ⟶ aread (lobj X) (liftPairWord X x₁ x₂))
    (hsN : ∀ y, (aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((liftFamily real ru X hru fix hut law).letters y)).Natural
        (InducedCategory.homMk s : liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂))
    (hunit : B.unit = g ≫ s) :
    ∃ w : SymPlGH.Decision.Spaces.Words.real (RL).letter .empty ⟶
        SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)),
      IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂)) w ∧
      w ≫ (liftPairRange real ru hru fix hut law symm L).e = w ∧
      (liftPairRange real ru hru fix hut law symm L).wordPointL w =
        (liftPairRange real ru hru fix hut law symm L).wordPointR w ∧
      w ≫ (liftPairRange real ru hru fix hut law symm L).wordPointL w = w ∧
      (((liftPairRange real ru hru fix hut law symm L).wordPointL w ⊗ₘ
          (liftPairRange real ru hru fix hut law symm L).wordPointL w) ≫
          (RL).tcRangeCentralLetters.crossing (.tensor (.letter x₁) (.letter x₂))
            (SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂))) ≫
          (liftPairRange real ru hru fix hut law symm L).mul =
        ((liftPairRange real ru hru fix hut law symm L).wordPointL w ⊗ₘ
          (liftPairRange real ru hru fix hut law symm L).wordPointL w) ≫
          (liftPairRange real ru hru fix hut law symm L).mul) ∧
      ∃ s' : SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)) ⟶
          SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)),
        (liftPairRange real ru hru fix hut law symm L).unit = w ≫ s' := by
  set Bw := RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B with hBw
  set gw : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂ := InducedCategory.homMk g with hgw
  set sw : liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂ := InducedCategory.homMk s with hsw
  have hLw : RangeFrobenius.carrierL Bw.mul gw = InducedCategory.homMk (RangeFrobenius.carrierL B.mul g) := by
    apply InducedCategory.hom_ext
    simp only [RangeFrobenius.carrierL, InducedCategory.comp_hom, AWords.whiskerRight_hom,
      AWords.leftUnitor_inv_hom]
    rfl
  have hRw : RangeFrobenius.carrierR Bw.mul gw = InducedCategory.homMk (RangeFrobenius.carrierR B.mul g) := by
    apply InducedCategory.hom_ext
    simp only [RangeFrobenius.carrierR, InducedCategory.comp_hom, AWords.whiskerLeft_hom,
      AWords.rightUnitor_inv_hom]
    rfl
  set V := (liftPairCmp X x₁ x₂).hom with hV
  set Xm := ((aAmbientDagger d (lobj X)).adjoint V ⊗ₘ (aAmbientDagger d (lobj X)).adjoint V) ≫
    liftPairCrossE real ru X hru fix hut law symm x₁ x₂ ≫ (V ⊗ₘ V) with hXm
  have hE := Envelope.embedRange_pointLaws Bw gw (InducedCategory.hom_ext hq)
    (hLw.trans ((congrArg InducedCategory.homMk hc).trans hRw.symm))
    (by rw [hLw]; exact InducedCategory.hom_ext hxx) Xm
    (by rw [hLw]; subst hXw; exact InducedCategory.hom_ext hcomm) sw (InducedCategory.hom_ext hunit)
  have hP := (Envelope.embedRange Bw).pull_pointLaws V (by rw [liftPairCmp_proj, Category.comp_id])
    (by rw [reassoc_of% liftPairCmp_proj]) hE.1 hE.2.1 hE.2.2.1
    (liftPairCrossE real ru X hru fix hut law symm x₁ x₂) hE.2.2.2.1 _ hE.2.2.2.2
  have hW : (RL).projW (.tensor (.letter x₁) (.letter x₂)) = 𝟙 _ := by
    change (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
    exact MonoidalCategory.id_tensorHom_id _ _
  have hpN : ∀ y, (liftXs real ru X hru fix hut law y).Natural (liftPairPtAmb X g) := fun y =>
    DetectorPassage.natural_comp (aDetector_natural_of_entries _ _ fun _ _ => hgN y)
      (liftPairCmp_adjoint_natural real ru hru fix hut law y)
  have hpc : ∀ T, (liftPairPtAmb X g ▷ T) ≫ (RL).ambCable (.tensor (.letter x₁) (.letter x₂)) T =
      (RL).ambCable .empty T ≫ (T ◁ liftPairPtAmb X g) := fun T => by
    have hW' := liftPairCable_routePass real ru X hru fix hut law symm (x₁ := x₁) (x₂ := x₂)
    have hc' := routePass_comm routePass_unit hW' (Equiv.prodUnique Unit Unit).symm
      (fun _ => (InducedCategory.homMk g : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂)) (fun _ v => by
        apply InducedCategory.hom_ext
        have h := hgu v
        unfold ObjNatural at h
        simp only [Passage.ofUnit] at h
        simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
          AWords.leftUnitor_hom_hom, AWords.rightUnitor_inv_hom]
        exact h) T
    rw [liftPairPtAmb_route]
    exact hc'
  have hsN : ∀ y, (liftXs real ru X hru fix hut law y).Natural
      (V ≫ Envelope.blockMap (X := (E).obj (liftPairWord X x₁ x₂)) (Y := (E).obj (liftPairWord X x₁ x₂))
        (fun _ _ => sw) ≫ (aAmbientDagger d (lobj X)).adjoint V) := fun y =>
    DetectorPassage.natural_comp (liftPairCmp_natural real ru hru fix hut law y)
      (DetectorPassage.natural_comp (aDetector_natural_of_entries _ _ fun _ _ => hsN y)
        (liftPairCmp_adjoint_natural real ru hru fix hut law y))
  let sT : SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)) ⟶
      SymPlGH.Decision.Spaces.Words.real (RL).letter (.tensor (.letter x₁) (.letter x₂)) :=
    RangeMaps.rangeHom (ObjectProperty.homMk ⟨_, hsN⟩) (by
      apply (tcObj _ _).ι.map_injective
      apply WideSubcategory.hom_ext
      change (RL).projW _ ≫ _ ≫ (RL).projW _ = _
      rw [hW, Category.id_comp, Category.comp_id]
      rfl)
  exact (RL).pointIdeal_of_amb (liftPairRange real ru hru fix hut law symm L) hW (liftPairPtAmb X g) hpN hpc
    hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 sT hP.2.2.2.2

end SymPlGH.Evaluation.Odd.Detectors.Alpha
