module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.AmbientDuals
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairSymm

/-!
# Units of one-letter objects of the ambient passed literally by their detectors (Section 44 and Lemma 15.16)

Section 44 and Lemma 15.16 (the state of a lift flips through the passages of
the lift).

* `ambUnit`: a map from the unit to a one-summand object of the ambient, with one block;
* `objNatural_ofUnit_restrictCarrier`, `objNatural_ofUnit_word`: a state of the passing object passed as through
  the unit passes the compressed passages and the cabled passages through every word;
* `liftState_letters`, `liftStateW`, `liftState_pass`: the state of a lift is passed literally by the passage of
  its detector through every object of the ambient;
* `ambUnit_pass`: **a state passed literally by the cabled passages of its object through every word is passed
  literally through every object of the ambient**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

variable {L : Type} {f : L → C}

local notation "E" => Mat_.embedding (AWords f)

/-- `((E).obj Y).ι` has exactly one element. -/
local instance uniqueEmbU (Y : AWords f) : Unique ((E).obj Y).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (AAmbient f)).ι` has exactly one element. -/
local instance uniqueUnitU : Unique (𝟙_ (AAmbient f)).ι := inferInstanceAs (Unique Unit)

/-- A map from the unit to a one-summand object, with one block. -/
def ambUnit {w : AWords f} (η : 𝟙_ (AWords f) ⟶ w) : 𝟙_ (AAmbient f) ⟶ (E).obj w :=
  route (X := 𝟙_ (AAmbient f)) (Y := (E).obj w) (Equiv.ofUnique _ _) (fun _ => η)

/-- **A state passed literally by the cabled passages of its object through every word is passed literally through
every object of the ambient.** -/
theorem ambUnit_pass {w : AWords f} (p : ALetters d f (aread f w)) (η : 𝟙_ (AWords f) ⟶ w)
    (h : ∀ v, ObjNatural (Passage.ofUnit (aread f v)) (p.word v) η.hom) (T : AAmbient f) :
    ambUnit η ▷ T ≫ (aDetector p).pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ambUnit η := by
  have hl : (λ_ T).hom = route (X := 𝟙_ (AAmbient f) ⊗ T) (Y := T) (Equiv.uniqueProd T.ι Unit)
      (fun i => (λ_ (T.X i.2)).hom) := rfl
  have hr : (ρ_ T).inv = route (X := T) (Y := T ⊗ 𝟙_ (AAmbient f)) (Equiv.prodUnique T.ι Unit).symm
      (fun j => eqToHom (congrArg T.X ((Equiv.prodUnique T.ι Unit).apply_symm_apply j).symm) ≫
        (ρ_ (T.X ((Equiv.prodUnique T.ι Unit).symm j).1)).inv) := rfl
  unfold ambUnit aDetector aAmbientPassIso routeIso
  dsimp only
  rw [hl, hr, aWhiskerRight_route, aWhiskerLeft_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, k⟩
    rfl
  · rintro ⟨⟨⟩, k⟩
    apply heq_of_eq
    have hk := h (T.X k)
    unfold ObjNatural at hk
    simp only [Passage.ofUnit] at hk
    change (η ⊗ₘ 𝟙 (T.X k)) ≫ (aWordPassIso p (T.X k)).hom =
      (λ_ (T.X k)).hom ≫ (eqToHom rfl ≫ (ρ_ (T.X k)).inv) ≫ (𝟙 (T.X k) ⊗ₘ η)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    ext
    simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
      AWords.leftUnitor_hom_hom, AWords.rightUnitor_inv_hom, aWordPassIso, Category.assoc] at hk ⊢
    exact hk

/-- **A state passed through a passage as through the unit is passed through its compression to a range of the
carrier.** -/
theorem objNatural_ofUnit_restrictCarrier {X T L : C} (r : Passage d X T) (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X)) {g : 𝟙_ C ⟶ X}
    (h : ObjNatural (Passage.ofUnit T) r g) : ObjNatural (Passage.ofUnit L) (r.restrictCarrier u iso rule) g := by
  unfold ObjNatural at *
  simp only [Passage.restrictCarrier, Passage.ofUnit] at *
  calc (g ▷ L) ≫ (X ◁ u) ≫ r.map ≫ (d.adjoint u ▷ X)
      = (𝟙_ C ◁ u) ≫ ((g ▷ T) ≫ r.map) ≫ (d.adjoint u ▷ X) := by
        rw [← whisker_exchange_assoc]
        simp only [Category.assoc]
    _ = (𝟙_ C ◁ u) ≫ (((λ_ T).hom ≫ (ρ_ T).inv) ≫ (T ◁ g)) ≫ (d.adjoint u ▷ X) := by rw [h]
    _ = ((λ_ L).hom ≫ (ρ_ L).inv) ≫ (L ◁ g) := by
        simp only [Category.assoc]
        rw [← Category.assoc (𝟙_ C ◁ u), leftUnitor_naturality, Category.assoc, ← Category.assoc u,
          rightUnitor_inv_naturality, Category.assoc, ← whisker_exchange_assoc, ← comp_whiskerRight, iso,
          id_whiskerRight, Category.comp_id]

/-- **A state passed through the letter passages as through the unit is passed through the cabled passage through
every word.** -/
theorem objNatural_ofUnit_word {X : C} (p : ALetters d f X) {g : 𝟙_ C ⟶ X}
    (h : ∀ l, ObjNatural (Passage.ofUnit (f l)) (p l) g) :
    ∀ w, ObjNatural (Passage.ofUnit (aread f w)) (p.word w) g
  | .of l => h l
  | .unit => by
      unfold ObjNatural
      change (g ▷ 𝟙_ C) ≫ (ρ_ X).hom ≫ (λ_ X).inv = ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) ≫ (𝟙_ C ◁ g)
      rw [← Category.assoc, rightUnitor_naturality, Category.assoc, leftUnitor_inv_naturality, unitors_equal]
      simp only [Category.assoc]
      rw [unitors_inv_equal]
  | .tensor A B => by
      have hc := ObjNatural.cable (objNatural_ofUnit_word p h A) (objNatural_ofUnit_word p h B)
      change ObjNatural (Passage.ofUnit (aread f A ⊗ aread f B)) ((p.word A).cable (p.word B)) g
      unfold ObjNatural at hc ⊢
      rw [← ofUnit_cable_map]
      exact hc

section Lifts

variable {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The state of a lift is passed through the passages of the lift through the realized letters as through the
unit** (Section 15): the state flips through the cabled passage through every realization word. -/
theorem liftState_letters (x : Ξ) (l : Bool ⊕ (Pk ⊕ Ξ)) :
    ObjNatural (Passage.ofUnit (lobj X l)) ((liftFamily real ru X hru fix hut law).letters x l)
      ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) :=
  objNatural_ofUnit_restrictCarrier ((X x).wordPassage ((liftAlphabet real ru X hru fix).word l))
    ((liftAlphabet real ru X hru fix).ι l) ((liftAlphabet real ru X hru fix).ι_iso l)
    ((liftFamily real ru X hru fix hut law).rule x l)
    ((X x).state_flip (ChainData.FamilyLaws.laws (S := S) (side x)) _)

/-- The state of a lift as a map of words over the alphabet of the lifts. -/
def liftStateW (x : Ξ) : 𝟙_ (AWords (lobj X)) ⟶ (FreeMonoidalCategory.of (.inr (.inr x)) : AWords (lobj X)) :=
  InducedCategory.homMk ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl)

set_option maxHeartbeats 950000 in
/-- **The state of a lift is passed literally by the passage of its detector through every object of the ambient**
(Lemma 15.16 and Section 44). -/
theorem liftState_pass (x : Ξ) (T : AAmbient (lobj X)) :
    ambUnit (liftStateW X x) ▷ T ≫ (aDetector ((liftFamily real ru X hru fix hut law).letters x)).pass T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ambUnit (liftStateW X x) :=
  ambUnit_pass ((liftFamily real ru X hru fix hut law).letters x) (liftStateW X x)
    (fun v => objNatural_ofUnit_word _ (liftState_letters real ru X hru fix hut law x) v) T

end Lifts

end SymPlGH.Evaluation.Odd.Detectors.Alpha
