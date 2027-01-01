module

public import SymPlGH.Evaluation.Odd.Detectors.DensityChannel

/-!
# The vacuum reads of a host and of the powers of a probe (Lemma 15.16 at the padded ordinary passage; Lemma 15.17)

Lemma 15.16 (the padding: on a tensor product the left changes are applied from left to right and the right changes
from right to left, so the presentations iterate on `Pⁿ`; the vacuum flip), Lemma 15.17 (the vacuum
`C_0 = D_0 ⊗_τ A_0` of the host of two probes).

For padded presentations `P₁`, `P₂` of two probes with the same pads:

* `PresCommute P₁ P₂`: the left presentation of the first probe and the right presentation of the second commute
  across a carrier (both orders of presenting `X₁ ⊗ Z ⊗ X₂` agree);
* `tensor_readSq`: then the ordinary reading of the passage of `X₁ ⊗ X₂` cabled from passages of the two probes is
  the cabled ordinary reading (`tensorLeftMap`);
* `mateBend_tensorLeft`: the bend of a cabled map is the cable of the bends (the snake of the duality straightens the
  inner cup and cap), so the genuine mate of a cabled passage is the cable of the genuine mates
  (`mateMap_tensorLeft`);
* `tensorLeftMap_passCableMap`: the cabled map of two cables is the cable over two carriers of the cabled maps;
* `vacuumReads_tensor`: the vacuum reads of the bent densities at the two strands give those at the host, on the
  tensor product of the two vacua.

For the powers `Pⁿ` of a probe (`P⁰` the unit, `Pⁿ⁺¹ = P ⊗ Pⁿ`):

* `presCommute_unit`, `presCommute_tensor`, `presCommute_power`: the presentations of the unit commute with every
  left presentation, commuting is stable under the tensor product of the second probe, so the presentations of the
  powers commute with those of the probe when those of the probe commute with themselves;
* `unit_ordinaryPassage_map`, `mateBend_unitors`, `vacuumReads_unit`: the ordinary passage of the unit and its mate
  are the unitor passages, which read every vector as itself;
* `powerVacuum`, `vacuumReads_power`: the vacuum reads at the probe, on `V`, give those at every power, on
  `V^{⊗ n}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Cables of cabled maps -/

/-- **The cabled map of two cables is the cable over two carriers of the cabled maps** (the map form of
`tensorLeft_cable_map`). -/
theorem tensorLeftMap_passCableMap {A B Z₁ Z₂ : C} (p₁ : A ⊗ Z₁ ⟶ Z₁ ⊗ A) (q₁ : A ⊗ Z₂ ⟶ Z₂ ⊗ A)
    (p₂ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (q₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B) :
    tensorLeftMap (passCableMap p₁ q₁) (passCableMap p₂ q₂) =
      passCableMap (tensorLeftMap p₁ p₂) (tensorLeftMap q₁ q₂) := by
  simp only [passCableMap, tensorLeftMap]
  calc _ = 𝟙 _ ⊗≫ (A ◁ p₂) ▷ Z₂ ⊗≫ ((A ⊗ Z₁) ◁ q₂ ≫ p₁ ▷ (Z₂ ⊗ B)) ⊗≫ (Z₁ ◁ q₁) ▷ B ⊗≫
        𝟙 ((Z₁ ⊗ Z₂) ⊗ (A ⊗ B)) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The cable of two unitor passages of the unit is the unitor passage. -/
theorem passCableMap_unitors (Z₁ Z₂ : C) :
    passCableMap ((λ_ Z₁).hom ≫ (ρ_ Z₁).inv) ((λ_ Z₂).hom ≫ (ρ_ Z₂).inv) =
      (λ_ (Z₁ ⊗ Z₂)).hom ≫ (ρ_ (Z₁ ⊗ Z₂)).inv := by
  unfold passCableMap
  monoidal

/-! ### The bend of a cabled map -/

section Bend

variable {Z Zd : C} (η : 𝟙_ C ⟶ Zd ⊗ Z) (ε : Z ⊗ Zd ⟶ 𝟙_ C)
  (zig : Z ◁ η ≫ (α_ Z Zd Z).inv ≫ ε ▷ Z = (ρ_ Z).hom ≫ (λ_ Z).inv)

include zig in
/-- **The bend of a cabled map is the cable of the bends**: passing `Z` through `A` and then `B`, bent by the
duality, is the bend through `B` followed by the bend through `A`; the inner cup and cap meet in a snake. -/
theorem mateBend_tensorLeft {A B : C} (m₁ : Z ⊗ A ⟶ A ⊗ Z) (m₂ : Z ⊗ B ⟶ B ⊗ Z) :
    mateBend η ε ((α_ Z A B).inv ≫ (m₁ ▷ B) ≫ (α_ A Z B).hom ≫ (A ◁ m₂) ≫ (α_ A B Z).inv) =
      tensorLeftMap (mateBend η ε m₁) (mateBend η ε m₂) := by
  unfold mateBend tensorLeftMap
  symm
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (A ◁ (𝟙 (B ⊗ Zd) ⊗≫ η ▷ (B ⊗ Zd) ⊗≫ Zd ◁ (m₂ ▷ Zd) ⊗≫ Zd ◁ B ◁ ε ⊗≫
          𝟙 (Zd ⊗ B))) ≫ η ▷ (A ⊗ (Zd ⊗ B))) ⊗≫ Zd ◁ (m₁ ▷ (Zd ⊗ B)) ⊗≫ Zd ◁ A ◁ ε ▷ B ⊗≫
        𝟙 (Zd ⊗ (A ⊗ B)) := by monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ (A ⊗ (B ⊗ Zd)) ≫ (Zd ⊗ Z) ◁ (A ◁ (𝟙 (B ⊗ Zd) ⊗≫ η ▷ (B ⊗ Zd) ⊗≫ Zd ◁ (m₂ ▷ Zd) ⊗≫
          Zd ◁ B ◁ ε ⊗≫ 𝟙 (Zd ⊗ B)))) ⊗≫ Zd ◁ (m₁ ▷ (Zd ⊗ B)) ⊗≫ Zd ◁ A ◁ ε ▷ B ⊗≫
        𝟙 (Zd ⊗ (A ⊗ B)) := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η ▷ (A ⊗ (B ⊗ Zd)) ⊗≫ Zd ◁ ((Z ⊗ A) ◁ (𝟙 (B ⊗ Zd) ⊗≫ η ▷ (B ⊗ Zd) ⊗≫ Zd ◁ (m₂ ▷ Zd) ⊗≫
          Zd ◁ B ◁ ε ⊗≫ 𝟙 (Zd ⊗ B)) ≫ m₁ ▷ (Zd ⊗ B)) ⊗≫ Zd ◁ A ◁ ε ▷ B ⊗≫
        𝟙 (Zd ⊗ (A ⊗ B)) := by monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (A ⊗ (B ⊗ Zd)) ⊗≫ Zd ◁ (m₁ ▷ (B ⊗ Zd) ≫ (A ⊗ Z) ◁ (𝟙 (B ⊗ Zd) ⊗≫ η ▷ (B ⊗ Zd) ⊗≫
          Zd ◁ (m₂ ▷ Zd) ⊗≫ Zd ◁ B ◁ ε ⊗≫ 𝟙 (Zd ⊗ B))) ⊗≫ Zd ◁ A ◁ ε ▷ B ⊗≫
        𝟙 (Zd ⊗ (A ⊗ B)) := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η ▷ (A ⊗ (B ⊗ Zd)) ⊗≫ Zd ◁ m₁ ▷ (B ⊗ Zd) ⊗≫ Zd ◁ A ◁ (Z ◁ η) ▷ (B ⊗ Zd) ⊗≫
        Zd ◁ A ◁ ((Z ⊗ Zd) ◁ (𝟙 (Z ⊗ (B ⊗ Zd)) ⊗≫ m₂ ▷ Zd ⊗≫ B ◁ ε ⊗≫ 𝟙 B) ≫ ε ▷ B) ⊗≫
        𝟙 (Zd ⊗ (A ⊗ B)) := by monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (A ⊗ (B ⊗ Zd)) ⊗≫ Zd ◁ m₁ ▷ (B ⊗ Zd) ⊗≫ Zd ◁ A ◁ (Z ◁ η) ▷ (B ⊗ Zd) ⊗≫
        Zd ◁ A ◁ (ε ▷ (Z ⊗ (B ⊗ Zd)) ≫ 𝟙_ C ◁ (𝟙 (Z ⊗ (B ⊗ Zd)) ⊗≫ m₂ ▷ Zd ⊗≫ B ◁ ε ⊗≫ 𝟙 B)) ⊗≫
        𝟙 (Zd ⊗ (A ⊗ B)) := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η ▷ (A ⊗ (B ⊗ Zd)) ⊗≫ Zd ◁ m₁ ▷ (B ⊗ Zd) ⊗≫
        Zd ◁ A ◁ (Z ◁ η ≫ (α_ Z Zd Z).inv ≫ ε ▷ Z) ▷ (B ⊗ Zd) ⊗≫
        Zd ◁ A ◁ (𝟙 (Z ⊗ (B ⊗ Zd)) ⊗≫ m₂ ▷ Zd ⊗≫ B ◁ ε ⊗≫ 𝟙 B) ⊗≫ 𝟙 (Zd ⊗ (A ⊗ B)) := by monoidal
    _ = _ := by rw [zig]; monoidal

include zig in
/-- **The genuine mate of a cabled passage is the cable of the genuine mates.** -/
theorem mateMap_tensorLeft {A B : C} (r₁ : Passage d A Z) (r₂ : Passage d B Z) (r : Passage d (A ⊗ B) Z)
    (hr : r.map = tensorLeftMap r₁.map r₂.map) :
    mateMap η ε r = tensorLeftMap (mateMap η ε r₁) (mateMap η ε r₂) := by
  have ha : d.adjoint r.map = (α_ Z A B).inv ≫ (d.adjoint r₁.map ▷ B) ≫ (α_ A Z B).hom ≫
      (A ◁ d.adjoint r₂.map) ≫ (α_ A B Z).inv := by
    rw [hr]
    simp only [tensorLeftMap, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
  rw [mateMap_eq_mateBend, ha, mateBend_tensorLeft η ε zig, ← mateMap_eq_mateBend, ← mateMap_eq_mateBend]

/-- **The bend of the unitor passage is the unitor passage**: the other snake of the duality. -/
theorem mateBend_unitors (zag : η ▷ Zd ≫ (α_ Zd Z Zd).hom ≫ Zd ◁ ε = (λ_ Zd).hom ≫ (ρ_ Zd).inv) :
    mateBend η ε ((ρ_ Z).hom ≫ (λ_ Z).inv) = (λ_ Zd).hom ≫ (ρ_ Zd).inv := by
  unfold mateBend
  calc _ = 𝟙 _ ⊗≫ (η ▷ Zd ≫ (α_ Zd Z Zd).hom ≫ Zd ◁ ε) ⊗≫ 𝟙 (Zd ⊗ 𝟙_ C) := by monoidal
    _ = _ := by rw [zag]; monoidal

end Bend

/-! ### Presentations of a host -/

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The left presentation of the first probe and the right presentation of the second commute** across a carrier
`Z`: presenting `X₁ ⊗ Z ⊗ X₂` first on the left and then on the right, or the other way, gives the same coordinates. -/
def PresCommute {X₁ X₂ : C} (P₁ : PaddingPresentations κ M H X₁) (P₂ : PaddingPresentations κ M H X₂) : Prop :=
  ∀ Z : C, (P₁.presL (Z ⊗ X₂)).inv ≫ κ.map ((M ◁ (α_ X₁ Z X₂).inv) ▷ H) ≫ (P₂.presR (X₁ ⊗ Z)).hom =
    (P₁.Xo ◁ (P₂.presR Z).hom) ≫ (α_ P₁.Xo (κ.obj ((M ⊗ Z) ⊗ H)) P₂.Xo).inv ≫ ((P₁.presL Z).inv ▷ P₂.Xo)

/-- **The ordinary reading of a cabled square of a host is the cabled ordinary reading**, when the two presentations
commute. -/
theorem tensor_readSq {X₁ X₂ : C} (P₁ : PaddingPresentations κ M H X₁) (P₂ : PaddingPresentations κ M H X₂)
    (hc : PresCommute P₁ P₂) {Z : C} (F₁ : X₁ ⊗ Z ⟶ Z ⊗ X₁) (F₂ : X₂ ⊗ Z ⟶ Z ⊗ X₂) :
    (tensor P₁ P₂).toPaddingData.readSq (tensorLeftMap F₁ F₂) =
      tensorLeftMap (P₁.toPaddingData.readSq F₁) (P₂.toPaddingData.readSq F₂) := by
  have hcomb : κ.map ((M ◁ (α_ X₁ X₂ Z).inv) ▷ H) ≫ κ.map ((M ◁ tensorLeftMap F₁ F₂) ▷ H) ≫
      κ.map ((M ◁ (α_ Z X₁ X₂).inv) ▷ H) =
      κ.map ((M ◁ (X₁ ◁ F₂)) ▷ H) ≫ κ.map ((M ◁ (α_ X₁ Z X₂).inv) ▷ H) ≫ κ.map ((M ◁ (F₁ ▷ X₂)) ▷ H) := by
    rw [κ.map_pad_comp_assoc, κ.map_pad_comp, κ.map_pad_comp_assoc, κ.map_pad_comp]
    exact congrArg (fun k => κ.map ((M ◁ k) ▷ H)) (by unfold tensorLeftMap; monoidal)
  have hL := P₁.presL_natural F₂
  have hR := P₂.presR_natural F₁
  change ((κ.mapIso (padIso M H (α_ X₁ X₂ Z)) ≪≫ P₁.presL (X₂ ⊗ Z) ≪≫ whiskerLeftIso P₁.Xo (P₂.presL Z) ≪≫
      (α_ P₁.Xo P₂.Xo _).symm).inv) ≫ κ.map ((M ◁ tensorLeftMap F₁ F₂) ▷ H) ≫
    ((κ.mapIso (padIso M H (α_ Z X₁ X₂).symm) ≪≫ P₂.presR (Z ⊗ X₁) ≪≫ whiskerRightIso (P₁.presR Z) P₂.Xo ≪≫
      α_ _ P₁.Xo P₂.Xo).hom) =
    tensorLeftMap ((P₁.presL Z).inv ≫ κ.map ((M ◁ F₁) ▷ H) ≫ (P₁.presR Z).hom)
      ((P₂.presL Z).inv ≫ κ.map ((M ◁ F₂) ▷ H) ≫ (P₂.presR Z).hom)
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, PadCoordReading.mapIso_inv, PadCoordReading.mapIso_hom, Category.assoc]
  rw [reassoc_of% hcomb, hL, hR]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hc' := hc Z
  rw [reassoc_of% hc']
  unfold tensorLeftMap
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-! ### The powers of a probe -/

/-- The inverse left padded presentation is natural. -/
theorem presL_inv_natural {X : C} (P : PaddingPresentations κ M H X) {A B : C} (f : A ⟶ B) :
    (P.presL A).inv ≫ κ.map ((M ◁ (X ◁ f)) ▷ H) = (P.Xo ◁ κ.map ((M ◁ f) ▷ H)) ≫ (P.presL B).inv := by
  rw [P.presL_natural f, Iso.inv_hom_id_assoc]

/-- The right padded presentation is natural. -/
theorem presR_hom_natural {X : C} (P : PaddingPresentations κ M H X) {A B : C} (f : A ⟶ B) :
    κ.map ((M ◁ (f ▷ X)) ▷ H) ≫ (P.presR B).hom = (P.presR A).hom ≫ (κ.map ((M ◁ f) ▷ H) ▷ P.Xo) := by
  rw [P.presR_natural f]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The presentations of the unit commute with every left presentation.** -/
theorem presCommute_unit {X₁ : C} (P₁ : PaddingPresentations κ M H X₁)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) :
    PresCommute P₁ (unit (κ := κ) lc rc) := by
  intro Z
  change (P₁.presL (Z ⊗ 𝟙_ C)).inv ≫ κ.map ((M ◁ (α_ X₁ Z (𝟙_ C)).inv) ▷ H) ≫
      (κ.map ((M ◁ (ρ_ (X₁ ⊗ Z)).hom) ▷ H) ≫ (ρ_ _).inv) =
    (P₁.Xo ◁ (κ.map ((M ◁ (ρ_ Z).hom) ▷ H) ≫ (ρ_ _).inv)) ≫
      (α_ P₁.Xo (κ.obj ((M ⊗ Z) ⊗ H)) (𝟙_ Coord)).inv ≫ ((P₁.presL Z).inv ▷ 𝟙_ Coord)
  rw [κ.map_pad_comp_assoc, ← MonoidalCategory.whiskerLeft_rightUnitor, reassoc_of% (presL_inv_natural P₁ (ρ_ Z).hom)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **Commuting presentations are stable under the tensor product of the second probe.** -/
theorem presCommute_tensor {X₁ X₂ X₃ : C} (P₁ : PaddingPresentations κ M H X₁)
    (P₂ : PaddingPresentations κ M H X₂) (P₃ : PaddingPresentations κ M H X₃) (h₂ : PresCommute P₁ P₂)
    (h₃ : PresCommute P₁ P₃) : PresCommute P₁ (tensor P₂ P₃) := by
  intro Z
  change (P₁.presL (Z ⊗ (X₂ ⊗ X₃))).inv ≫ κ.map ((M ◁ (α_ X₁ Z (X₂ ⊗ X₃)).inv) ▷ H) ≫
      (κ.map ((M ◁ (α_ (X₁ ⊗ Z) X₂ X₃).inv) ▷ H) ≫ (P₃.presR ((X₁ ⊗ Z) ⊗ X₂)).hom ≫
        ((P₂.presR (X₁ ⊗ Z)).hom ▷ P₃.Xo) ≫ (α_ _ P₂.Xo P₃.Xo).hom) =
    (P₁.Xo ◁ (κ.map ((M ◁ (α_ Z X₂ X₃).inv) ▷ H) ≫ (P₃.presR (Z ⊗ X₂)).hom ≫
        ((P₂.presR Z).hom ▷ P₃.Xo) ≫ (α_ _ P₂.Xo P₃.Xo).hom)) ≫
      (α_ P₁.Xo (κ.obj ((M ⊗ Z) ⊗ H)) (P₂.Xo ⊗ P₃.Xo)).inv ≫ ((P₁.presL Z).inv ▷ (P₂.Xo ⊗ P₃.Xo))
  have hpent : κ.map ((M ◁ (α_ X₁ Z (X₂ ⊗ X₃)).inv) ▷ H) ≫ κ.map ((M ◁ (α_ (X₁ ⊗ Z) X₂ X₃).inv) ▷ H) =
      κ.map ((M ◁ (X₁ ◁ (α_ Z X₂ X₃).inv)) ▷ H) ≫ κ.map ((M ◁ (α_ X₁ (Z ⊗ X₂) X₃).inv) ▷ H) ≫
        κ.map ((M ◁ ((α_ X₁ Z X₂).inv ▷ X₃)) ▷ H) := by
    rw [κ.map_pad_comp_assoc, κ.map_pad_comp, κ.map_pad_comp]
    exact congrArg (fun k => κ.map ((M ◁ k) ▷ H)) (by monoidal)
  have e₂ : ((P₁.presL (Z ⊗ X₂)).inv ▷ P₃.Xo) ≫ (κ.map ((M ◁ (α_ X₁ Z X₂).inv) ▷ H) ▷ P₃.Xo) ≫
      ((P₂.presR (X₁ ⊗ Z)).hom ▷ P₃.Xo) =
      ((P₁.Xo ◁ (P₂.presR Z).hom) ≫ (α_ _ _ _).inv ≫ ((P₁.presL Z).inv ▷ P₂.Xo)) ▷ P₃.Xo := by
    rw [← h₂ Z]
    simp only [comp_whiskerRight]
  rw [reassoc_of% hpent, reassoc_of% (presL_inv_natural P₁ (α_ Z X₂ X₃).inv),
    reassoc_of% (presR_hom_natural P₃ (α_ X₁ Z X₂).inv), reassoc_of% (h₃ (Z ⊗ X₂)), reassoc_of% e₂]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- **The ordinary passage of the unit through a carrier is the unitor passage.** -/
theorem unit_ordinaryPassage_map (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (Z : C) :
    ((unit (κ := κ) lc rc).toPaddingData.ordinaryPassage (Passage.ofUnit Z)).map =
      (λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv := by
  change ((λ_ _).hom ≫ κ.map ((M ◁ (λ_ Z).inv) ▷ H)) ≫ κ.map ((M ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv)) ▷ H) ≫
      (κ.map ((M ◁ (ρ_ Z).hom) ▷ H) ≫ (ρ_ _).inv) = _
  rw [Category.assoc, κ.map_pad_comp_assoc, κ.map_pad_comp_assoc]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, κ.map_id, Category.id_comp]

/-- **The presentations of the powers commute with those of the probe**, when those of the probe commute with
themselves. -/
theorem presCommute_power {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide)
    (Pr : PaddingPresentations κ M H s.probe.obj) (hPP : PresCommute Pr Pr) :
    ∀ n, PresCommute Pr (power s Pr n)
  | 0 => presCommute_unit Pr Pr.left_cancel Pr.right_cancel
  | n + 1 => presCommute_tensor Pr Pr (power s Pr n) hPP (presCommute_power s Pr hPP n)

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
