module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDualPass
public import SymPlGH.Decision.Spaces.Pair.RangeDuals

/-!
# The conjugate detectors of the lifts (Section 44)

Section 44 (just the detector `X = Z_P` and its dual are used; the
conjugate passages and their cups and caps are the restricted genuine mates of Lemma 15.16).

For lifts whose range projections are self-mates (`SelfMate`), each lift detector is its own conjugate:
the cups and caps of the lifts on one-summand objects of the ambient (`ambCup`, `ambCap`) satisfy the
snake equations, the naturality equation for every detector, and pass every object of the ambient through the cabled
passages (`ambCup_pass`, `ambCap_pass`). This is `AmbientDuals` of the lift detector ranges with the
identity as conjugation (`liftAmbientDuals`), hence the conjugates of the detector ranges required by the
pair criterion (`liftCentralDuals`, Lemma 43.6).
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

section Generic

variable {L : Type} {f : L → C}

local notation "E" => Mat_.embedding (AWords f)

/-- `((E).obj Y).ι` has exactly one element. -/
local instance uniqueEmbA (Y : AWords f) : Unique ((E).obj Y).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (AAmbient f)).ι` has exactly one element. -/
local instance uniqueUnitA : Unique (𝟙_ (AAmbient f)).ι := inferInstanceAs (Unique Unit)

/-- `(Y ⊗ Y').ι` has exactly one element. -/
local instance uniqueTensorA (Y Y' : AAmbient f) [Unique Y.ι] [Unique Y'.ι] : Unique (Y ⊗ Y').ι := by
  change Unique (Y.ι × Y'.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- Right whiskering of a route is a route. -/
theorem aWhiskerRight_route {Y Y' : AAmbient f} (e : Y.ι ≃ Y'.ι) (g : ∀ i, Y.X i ⟶ Y'.X (e i))
    (Z : AAmbient f) : route e g ▷ Z = route (X := Y ⊗ Z) (Y := Y' ⊗ Z) (e.prodCongr (Equiv.refl Z.ι))
      (fun i => g i.1 ⊗ₘ 𝟙 (Z.X i.2)) := by
  change MatrixEnvelope.tensorHom (route e g) (𝟙 Z) = _
  rw [← route_refl Z, tensorHom_route]
  rfl

/-- Left whiskering of a route is a route. -/
theorem aWhiskerLeft_route (Z : AAmbient f) {Y Y' : AAmbient f} (e : Y.ι ≃ Y'.ι)
    (g : ∀ i, Y.X i ⟶ Y'.X (e i)) : Z ◁ route e g = route (X := Z ⊗ Y) (Y := Z ⊗ Y')
      ((Equiv.refl Z.ι).prodCongr e) (fun i => 𝟙 (Z.X i.1) ⊗ₘ g i.2) := by
  change MatrixEnvelope.tensorHom (𝟙 Z) (route e g) = _
  rw [← route_refl Z, tensorHom_route]
  rfl

/-- The associator of the ambient category is a route. -/
theorem aAssoc_hom_route (A B C' : AAmbient f) : (α_ A B C').hom =
    route (X := (A ⊗ B) ⊗ C') (Y := A ⊗ (B ⊗ C')) (Equiv.prodAssoc A.ι B.ι C'.ι)
      (fun i => (α_ (A.X i.1.1) (B.X i.1.2) (C'.X i.2)).hom) := rfl

/-- The inverse associator of the ambient category is a route. -/
theorem aAssoc_inv_route (A B C' : AAmbient f) : (α_ A B C').inv =
    route (X := A ⊗ (B ⊗ C')) (Y := (A ⊗ B) ⊗ C') (Equiv.prodAssoc A.ι B.ι C'.ι).symm
      (fun i => (α_ (A.X i.1) (B.X i.2.1) (C'.X i.2.2)).inv) := by
  change route (X := A ⊗ (B ⊗ C')) (Y := (A ⊗ B) ⊗ C') (Equiv.prodAssoc A.ι B.ι C'.ι).symm
      (fun i => 𝟙 _ ≫ (α_ (A.X i.1) (B.X i.2.1) (C'.X i.2.2)).inv) = _
  apply congrArg _
  funext i
  exact Category.id_comp _

/-- A map from the unit to a product of two one-summand objects, with one block. -/
def ambState {w w' : AWords f} (η : 𝟙_ (AWords f) ⟶ w ⊗ w') : 𝟙_ (AAmbient f) ⟶ (E).obj w ⊗ (E).obj w' :=
  route (X := 𝟙_ (AAmbient f)) (Y := (E).obj w ⊗ (E).obj w') (Equiv.ofUnique _ _) (fun _ => η)

/-- A map from a product of two one-summand objects to the unit, with one block. -/
def ambCostate {w w' : AWords f} (ε : w ⊗ w' ⟶ 𝟙_ (AWords f)) : (E).obj w ⊗ (E).obj w' ⟶ 𝟙_ (AAmbient f) :=
  route (X := (E).obj w ⊗ (E).obj w') (Y := 𝟙_ (AAmbient f)) (Equiv.ofUnique _ _) (fun _ => ε)

/-- **A state passed literally by the cabled passages through every word is passed literally through
every object of the ambient.** -/
theorem ambState_pass {w w' : AWords f} (p : ALetters d f (aread f w)) (q : ALetters d f (aread f w'))
    (η : 𝟙_ (AWords f) ⟶ w ⊗ w')
    (h : ∀ v, ObjNatural (Passage.ofUnit (aread f v)) ((p.word v).tensorLeft (q.word v)) η.hom)
    (T : AAmbient f) :
    ambState η ▷ T ≫ DetectorPassage.cablePass (aDetector p) (aDetector q) T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ambState η := by
  have hl : (λ_ T).hom = route (X := 𝟙_ (AAmbient f) ⊗ T) (Y := T) (Equiv.uniqueProd T.ι Unit)
      (fun i => (λ_ (T.X i.2)).hom) := rfl
  have hr : (ρ_ T).inv = route (X := T) (Y := T ⊗ 𝟙_ (AAmbient f)) (Equiv.prodUnique T.ι Unit).symm
      (fun j => eqToHom (congrArg T.X ((Equiv.prodUnique T.ι Unit).apply_symm_apply j).symm) ≫
        (ρ_ (T.X ((Equiv.prodUnique T.ι Unit).symm j).1)).inv) := rfl
  unfold ambState DetectorPassage.cablePass aDetector aAmbientPassIso routeIso
  dsimp only
  rw [hl, hr, aWhiskerRight_route, aWhiskerLeft_route, aWhiskerLeft_route, aWhiskerRight_route,
    aAssoc_hom_route, aAssoc_inv_route, aAssoc_hom_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, k⟩
    rfl
  · rintro ⟨⟨⟩, k⟩
    apply heq_of_eq
    have hk := h (T.X k)
    unfold ObjNatural at hk
    simp only [Passage.tensorLeft, Passage.ofUnit] at hk
    change (η ⊗ₘ 𝟙 (T.X k)) ≫ (α_ w w' (T.X k)).hom ≫ (𝟙 w ⊗ₘ (aWordPassIso q (T.X k)).hom) ≫
      (α_ w (T.X k) w').inv ≫ ((aWordPassIso p (T.X k)).hom ⊗ₘ 𝟙 w') ≫ (α_ (T.X k) w w').hom =
        (λ_ (T.X k)).hom ≫ (eqToHom rfl ≫ (ρ_ (T.X k)).inv) ≫ (𝟙 (T.X k) ⊗ₘ η)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    ext
    simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
      AWords.associator_hom_hom, AWords.associator_inv_hom, AWords.leftUnitor_hom_hom,
      AWords.rightUnitor_inv_hom, aWordPassIso, Category.assoc] at hk ⊢
    exact hk

/-- **A costate passed literally by the cabled passages through every word is passed literally through
every object of the ambient.** -/
theorem ambCostate_pass {w w' : AWords f} (p : ALetters d f (aread f w)) (q : ALetters d f (aread f w'))
    (ε : w ⊗ w' ⟶ 𝟙_ (AWords f))
    (h : ∀ v, ObjNatural ((p.word v).tensorLeft (q.word v)) (Passage.ofUnit (aread f v)) ε.hom)
    (T : AAmbient f) :
    ambCostate ε ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv =
      DetectorPassage.cablePass (aDetector p) (aDetector q) T ≫ T ◁ ambCostate ε := by
  have hl : (λ_ T).hom = route (X := 𝟙_ (AAmbient f) ⊗ T) (Y := T) (Equiv.uniqueProd T.ι Unit)
      (fun i => (λ_ (T.X i.2)).hom) := rfl
  have hr : (ρ_ T).inv = route (X := T) (Y := T ⊗ 𝟙_ (AAmbient f)) (Equiv.prodUnique T.ι Unit).symm
      (fun j => eqToHom (congrArg T.X ((Equiv.prodUnique T.ι Unit).apply_symm_apply j).symm) ≫
        (ρ_ (T.X ((Equiv.prodUnique T.ι Unit).symm j).1)).inv) := rfl
  unfold ambCostate DetectorPassage.cablePass aDetector aAmbientPassIso routeIso
  dsimp only
  rw [hl, hr, aWhiskerRight_route, aWhiskerLeft_route, aWhiskerLeft_route, aWhiskerRight_route,
    aAssoc_hom_route, aAssoc_inv_route, aAssoc_hom_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟨⟩, ⟨⟩⟩, k⟩
    rfl
  · rintro ⟨⟨⟨⟩, ⟨⟩⟩, k⟩
    apply heq_of_eq
    have hk := h (T.X k)
    unfold ObjNatural at hk
    simp only [Passage.tensorLeft, Passage.ofUnit] at hk
    change (ε ⊗ₘ 𝟙 (T.X k)) ≫ (λ_ (T.X k)).hom ≫ (eqToHom rfl ≫ (ρ_ (T.X k)).inv) =
      ((α_ w w' (T.X k)).hom ≫ (𝟙 w ⊗ₘ (aWordPassIso q (T.X k)).hom) ≫
        (α_ w (T.X k) w').inv ≫ ((aWordPassIso p (T.X k)).hom ⊗ₘ 𝟙 w') ≫ (α_ (T.X k) w w').hom) ≫
          (𝟙 (T.X k) ⊗ₘ ε)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    ext
    simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
      AWords.associator_hom_hom, AWords.associator_inv_hom, AWords.leftUnitor_hom_hom,
      AWords.rightUnitor_inv_hom, aWordPassIso, Category.assoc] at hk ⊢
    exact hk

/-- The snake on a one-summand object, from the snake of its words. -/
theorem amb_zig {w : AWords f} (η : 𝟙_ (AWords f) ⟶ w ⊗ w) (ε : w ⊗ w ⟶ 𝟙_ (AWords f))
    (hz : w ◁ η ≫ (α_ w w w).inv ≫ ε ▷ w = (ρ_ w).hom ≫ (λ_ w).inv) :
    (E).obj w ◁ ambState η ≫ (α_ _ _ _).inv ≫ ambCostate ε ▷ (E).obj w = (ρ_ _).hom ≫ (λ_ _).inv := by
  have hr : (ρ_ ((E).obj w)).hom = route (X := (E).obj w ⊗ 𝟙_ (AAmbient f)) (Y := (E).obj w)
      (Equiv.prodUnique ((E).obj w).ι Unit) (fun i => (ρ_ w).hom) := rfl
  have hl : (λ_ ((E).obj w)).inv = route (X := (E).obj w) (Y := 𝟙_ (AAmbient f) ⊗ (E).obj w)
      (Equiv.uniqueProd ((E).obj w).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj w).X ((Equiv.uniqueProd ((E).obj w).ι Unit).apply_symm_apply j).symm) ≫
        (λ_ w).inv) := rfl
  unfold ambState ambCostate
  rw [hr, hl, aWhiskerLeft_route, aWhiskerRight_route, aAssoc_inv_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change (𝟙 w ⊗ₘ η) ≫ (α_ w w w).inv ≫ (ε ⊗ₘ 𝟙 w) = (ρ_ w).hom ≫ (eqToHom rfl ≫ (λ_ w).inv)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hz

/-- The other snake on a one-summand object. -/
theorem amb_zag {w : AWords f} (η : 𝟙_ (AWords f) ⟶ w ⊗ w) (ε : w ⊗ w ⟶ 𝟙_ (AWords f))
    (hz : η ▷ w ≫ (α_ w w w).hom ≫ w ◁ ε = (λ_ w).hom ≫ (ρ_ w).inv) :
    ambState η ▷ (E).obj w ≫ (α_ _ _ _).hom ≫ (E).obj w ◁ ambCostate ε = (λ_ _).hom ≫ (ρ_ _).inv := by
  have hl : (λ_ ((E).obj w)).hom = route (X := 𝟙_ (AAmbient f) ⊗ (E).obj w) (Y := (E).obj w)
      (Equiv.uniqueProd ((E).obj w).ι Unit) (fun i => (λ_ w).hom) := rfl
  have hr : (ρ_ ((E).obj w)).inv = route (X := (E).obj w) (Y := (E).obj w ⊗ 𝟙_ (AAmbient f))
      (Equiv.prodUnique ((E).obj w).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj w).X ((Equiv.prodUnique ((E).obj w).ι Unit).apply_symm_apply j).symm) ≫
        (ρ_ w).inv) := rfl
  unfold ambState ambCostate
  rw [hr, hl, aWhiskerLeft_route, aWhiskerRight_route, aAssoc_hom_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change (η ⊗ₘ 𝟙 w) ≫ (α_ w w w).hom ≫ (𝟙 w ⊗ₘ ε) = (λ_ w).hom ≫ (eqToHom rfl ≫ (ρ_ w).inv)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hz

end Generic

/-! ### The lifts -/

variable {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

/-- **The conjugate detectors of the lifts** (Section 44): each lift detector is its own
conjugate, with the cup and cap of the lift. -/
def liftAmbientDuals (mate : SelfMate (d := d) X) :
    (liftDetectorRanges real ru X hru fix hut law symm).AmbientDuals id where
  cup x := ambState (liftCup (d := d) X x)
  cap x := ambCostate (liftCap (d := d) X x)
  cup_natural x y := aNatural_route _ _ _ (fun _ => liftCup_natural real ru X hru fix hut law x y)
  cap_natural x y := aNatural_route _ _ _ (fun _ => liftCap_natural real ru X hru fix hut law x y)
  cup_proj x := by
    change _ ≫ 𝟙 _ ▷ _ = _ ≫ _ ◁ 𝟙 _
    simp
  cap_proj x := by
    change 𝟙 _ ▷ _ ≫ _ = _ ◁ 𝟙 _ ≫ _
    simp
  zig x := amb_zig _ _ (liftCup_zig X mate x)
  zag x := amb_zag _ _ (liftCup_zag X mate x)
  cup_pass x T := ambState_pass _ _ _ (liftCup_pass_word X real ru hru fix hut law x) T
  cap_pass x T := ambCostate_pass _ _ _ (liftCap_pass_word X real ru hru fix hut law x) T

section Central

open CategoryTheory.Idempotents SymPlGH.IdempotentCompletion SymPlGH.CompactOpening

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- **The conjugates of the lift detector ranges** (Sections 43 and 44). -/
def liftCentralDuals (mate : SelfMate (d := d) X) :
    CentralDuals (liftDetectorRanges real ru X hru fix hut law symm).tcRangeCentralLetters :=
  (liftAmbientDuals real ru X hru fix hut law symm mate).centralDuals

end Central

end SymPlGH.Evaluation.Odd.Detectors.Alpha
