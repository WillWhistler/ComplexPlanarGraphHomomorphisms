module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairCentral
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation

/-!
# The code squares of a pair of lifts at every letter from those at `W` and `Wᵛ` (Lemmas 15.17 and 15.16)

Lemma 15.17 (the structure maps of a code intertwine the passages of its word, checked at `W`
and `Wᵛ`), Lemma 15.16 (the passage of a lift through a letter is its cabled passage through the
realization word of the letter, compressed to the letter).

* `objNatural_pairRestrict`, `objNatural_pairRestrict_mul`, `objNatural_pairRestrict_unit`: a map natural for the
  passages of a pair through a carrier is natural for their compressions to a range of the carrier;
* `objNatural_cablePair`, `objNatural_cablePair_mul`, `objNatural_cablePair_unit`: natural at `W` and `Wᵛ`, it is
  natural for the cabled passages through every word in `W` and `Wᵛ`;
* `liftPairRange_central_of_wires`: **the projection, the product and the unit of the algebra on two lift ranges are
  central for the detector ranges when they intertwine the passages of the pair through `W` and `Wᵛ`**.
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
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

section Restrict

variable {X₁ X₂ T L : C} (r₁ : Passage d X₁ T) (r₂ : Passage d X₂ T) (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
  (rp₁ : (X₁ ◁ (d.adjoint u ≫ u)) ≫ r₁.map = r₁.map ≫ ((d.adjoint u ≫ u) ▷ X₁))
  (rp₂ : (X₂ ◁ (d.adjoint u ≫ u)) ≫ r₂.map = r₂.map ≫ ((d.adjoint u ≫ u) ▷ X₂))

/-- An endomorphism of a pair natural for its passages is natural for their compressions. -/
theorem objNatural_pairRestrict (g : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂)
    (hg : ObjNatural (r₁.tensorLeft r₂) (r₁.tensorLeft r₂) g) :
    ObjNatural ((r₁.restrictCarrier u iso rp₁).tensorLeft (r₂.restrictCarrier u iso rp₂))
      ((r₁.restrictCarrier u iso rp₁).tensorLeft (r₂.restrictCarrier u iso rp₂)) g :=
  ObjNatural.congr (Passage.restrictCarrier_tensorLeft r₁ r₂ u iso rp₁ rp₂ (Passage.rule_tensorLeft r₁ r₂ u rp₁ rp₂))
    (Passage.restrictCarrier_tensorLeft r₁ r₂ u iso rp₁ rp₂ (Passage.rule_tensorLeft r₁ r₂ u rp₁ rp₂))
    (ObjNatural.restrictCarrier u iso _ _ hg)

/-- A product on a pair natural for the passages of its square and of the pair is natural for their compressions. -/
theorem objNatural_pairRestrict_mul (g : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂)
    (hg : ObjNatural ((r₁.tensorLeft r₂).tensorLeft (r₁.tensorLeft r₂)) (r₁.tensorLeft r₂) g) :
    ObjNatural (((r₁.restrictCarrier u iso rp₁).tensorLeft (r₂.restrictCarrier u iso rp₂)).tensorLeft
        ((r₁.restrictCarrier u iso rp₁).tensorLeft (r₂.restrictCarrier u iso rp₂)))
      ((r₁.restrictCarrier u iso rp₁).tensorLeft (r₂.restrictCarrier u iso rp₂)) g := by
  have rT := Passage.rule_tensorLeft r₁ r₂ u rp₁ rp₂
  have rTT := Passage.rule_tensorLeft _ _ u rT rT
  have e₁ := Passage.restrictCarrier_tensorLeft r₁ r₂ u iso rp₁ rp₂ rT
  exact ObjNatural.congr
    ((Passage.restrictCarrier_tensorLeft _ _ u iso rT rT rTT).trans (Structure.tensorLeft_maps_congr e₁ e₁)) e₁
    (ObjNatural.restrictCarrier u iso rTT rT hg)

/-- A point of a pair passed as through the unit by its passages is passed so by their compressions. -/
theorem objNatural_pairRestrict_unit (g : 𝟙_ C ⟶ X₁ ⊗ X₂)
    (hg : ObjNatural (Passage.ofUnit T) (r₁.tensorLeft r₂) g) :
    ObjNatural (Passage.ofUnit L) ((r₁.restrictCarrier u iso rp₁).tensorLeft (r₂.restrictCarrier u iso rp₂)) g :=
  ObjNatural.congr (Passage.ofUnit_restrictCarrier_map u iso)
    (Passage.restrictCarrier_tensorLeft r₁ r₂ u iso rp₁ rp₂ (Passage.rule_tensorLeft r₁ r₂ u rp₁ rp₂))
    (ObjNatural.restrictCarrier u iso (Passage.rule_ofUnit u) _ hg)

end Restrict

section Cables

variable {act : ActualClass d} (D : ChainData d act) {X₁ X₂ : C} (p₁ : ∀ b, Passage d X₁ (D.letter b))
  (p₂ : ∀ b, Passage d X₂ (D.letter b))

/-- An endomorphism of a pair natural for its passages through `W` and `Wᵛ` is natural for the cabled passages
through every word. -/
theorem objNatural_cablePair (g : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂)
    (h : ∀ b, ObjNatural ((p₁ b).tensorLeft (p₂ b)) ((p₁ b).tensorLeft (p₂ b)) g) :
    ∀ w, ObjNatural ((D.cablePassage p₁ w).tensorLeft (D.cablePassage p₂ w))
      ((D.cablePassage p₁ w).tensorLeft (D.cablePassage p₂ w)) g
  | [] => ObjNatural.congr (tensorLeft_throughUnit_map _ _).symm (tensorLeft_throughUnit_map _ _).symm
      (ObjNatural.throughUnit g)
  | b :: w => ObjNatural.congr (tensorLeft_cable_map _ _ _ _).symm (tensorLeft_cable_map _ _ _ _).symm
      (ObjNatural.cable (h b) (objNatural_cablePair g h w))

/-- A product on a pair natural for the passages of its square and of the pair through `W` and `Wᵛ` is natural for
the cabled passages through every word. -/
theorem objNatural_cablePair_mul (g : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂)
    (h : ∀ b, ObjNatural (((p₁ b).tensorLeft (p₂ b)).tensorLeft ((p₁ b).tensorLeft (p₂ b)))
      ((p₁ b).tensorLeft (p₂ b)) g) :
    ∀ w, ObjNatural (((D.cablePassage p₁ w).tensorLeft (D.cablePassage p₂ w)).tensorLeft
        ((D.cablePassage p₁ w).tensorLeft (D.cablePassage p₂ w)))
      ((D.cablePassage p₁ w).tensorLeft (D.cablePassage p₂ w)) g
  | [] => ObjNatural.congr
      ((Structure.tensorLeft_maps_congr (tensorLeft_throughUnit_map _ _) (tensorLeft_throughUnit_map _ _)).trans
        (tensorLeft_throughUnit_map _ _)).symm
      (tensorLeft_throughUnit_map _ _).symm (ObjNatural.throughUnit g)
  | b :: w => ObjNatural.congr
      ((Structure.tensorLeft_maps_congr (tensorLeft_cable_map _ _ _ _) (tensorLeft_cable_map _ _ _ _)).trans
        (tensorLeft_cable_map _ _ _ _)).symm
      (tensorLeft_cable_map _ _ _ _).symm (ObjNatural.cable (h b) (objNatural_cablePair_mul g h w))

/-- A point of a pair passed as through the unit at `W` and `Wᵛ` is passed so through every word. -/
theorem objNatural_cablePair_unit (g : 𝟙_ C ⟶ X₁ ⊗ X₂)
    (h : ∀ b, ObjNatural (Passage.ofUnit (D.letter b)) ((p₁ b).tensorLeft (p₂ b)) g) :
    ∀ w, ObjNatural (Passage.ofUnit (D.wordObj w)) ((D.cablePassage p₁ w).tensorLeft (D.cablePassage p₂ w)) g
  | [] => ObjNatural.congr rfl (tensorLeft_throughUnit_map _ _).symm (ObjNatural.ofUnit_throughUnit g)
  | b :: w => ObjNatural.congr rfl (tensorLeft_cable_map _ _ _ _).symm
      (ObjNatural.cable_ofUnit (h b) (objNatural_cablePair_unit g h w))

end Cables

section Lifts

variable {act : ActualClass d} {D : ChainData d act}
variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

open scoped Notation.FL Notation.RL

variable {x₁ x₂ : Ξ}

/-- **The projection, the product and the unit of the algebra on two lift ranges are central for the detector
ranges** when they intertwine the passages of the pair of lifts through `W` and `Wᵛ` (Lemmas 15.17 and 15.16). -/
theorem liftPairRange_central_of_wires (B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂)))
    (L : LiftPairLaws X B)
    (he : ∀ b, ObjNatural (((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b))
      (((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b)) B.e)
    (hm : ∀ b, ObjNatural ((((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b)).tensorLeft
      (((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b)))
      (((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b)) B.mul)
    (hu : ∀ b, ObjNatural (Passage.ofUnit (D.letter b))
      (((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b)) B.unit) :
    IsCentral (RL).tcRangeCentralLetters (U := .tensor (.letter x₁) (.letter x₂))
        (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).e ∧
      IsCentral (RL).tcRangeCentralLetters
        (U := .tensor (.tensor (.letter x₁) (.letter x₂)) (.tensor (.letter x₁) (.letter x₂)))
        (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).mul ∧
      IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂))
        (liftPairRange real ru hru fix hut law symm L).unit :=
  liftPairRange_central_of_letters real ru X hru fix hut law symm B L
    (fun l => objNatural_pairRestrict _ _ _ ((liftAlphabet real ru X hru fix).ι_iso l)
      ((FL).rule x₁ l) ((FL).rule x₂ l) B.e (objNatural_cablePair D _ _ B.e he _))
    (fun l => objNatural_pairRestrict_mul _ _ _ ((liftAlphabet real ru X hru fix).ι_iso l)
      ((FL).rule x₁ l) ((FL).rule x₂ l) B.mul (objNatural_cablePair_mul D _ _ B.mul hm _))
    (fun l => objNatural_pairRestrict_unit _ _ _ ((liftAlphabet real ru X hru fix).ι_iso l)
      ((FL).rule x₁ l) ((FL).rule x₂ l) B.unit (objNatural_cablePair_unit D _ _ B.unit hu _))

end Lifts

end SymPlGH.Evaluation.Odd.Detectors.Alpha
