module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingReading
public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Literature.NeutralReconstructionPolar

/-!
# The padded presentations of the powers of the probe and of its lifts (Lemma 15.16)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection that `P_B` induces on the corresponding word
in `P`; the padding: the free presentations of the probe through the padded words).

For a coordinate reading `κ` and two pads `M`, `H` of a monoidal dagger category:

* `PadCoordReading.mapIso`, `mapIso_isUnitary`, `map_pad_comp`: the coordinate isomorphism of an
  isomorphism, unitary with it, and the composition of padded maps;
* `PaddingPresentations.unit`: the presentations of the unit object;
* `PaddingPresentations.tensor`: those of `X₁ ⊗ X₂` from those of `X₁` and `X₂`, through the
  associators;
* `PaddingPresentations.restrict`: those of an isometric sub-object `ι : X → X'`, from those of `X'` and
  a coordinate isometry `u : Xo → X'o` whose range projection reads `ι^* ι` in both presentations;
* `PaddingPresentations.power`, `PaddingPresentations.lift`: those of the powers `Pⁿ` of the probe of a
  side of the chains, and of a lift `X ⊂ Pⁿ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.NeutralReconstruction
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PadCoordReading

variable (κ : PadCoordReading d)

/-- The coordinate isomorphism of an isomorphism. -/
def mapIso {A B : C} (e : A ≅ B) : κ.obj A ≅ κ.obj B where
  hom := κ.map e.hom
  inv := κ.map e.inv
  hom_inv_id := by rw [← κ.map_comp, e.hom_inv_id, κ.map_id]
  inv_hom_id := by rw [← κ.map_comp, e.inv_hom_id, κ.map_id]

/-- The forward map of the image of an isomorphism is the image of its forward map. -/
@[simp] theorem mapIso_hom {A B : C} (e : A ≅ B) : (κ.mapIso e).hom = κ.map e.hom := rfl

/-- The inverse map of the image of an isomorphism is the image of its inverse. -/
@[simp] theorem mapIso_inv {A B : C} (e : A ≅ B) : (κ.mapIso e).inv = κ.map e.inv := rfl

/-- The image of a unitary isomorphism is unitary. -/
theorem mapIso_isUnitary {A B : C} (e : A ≅ B) (he : IsUnitary d.toComplexDagger e) :
    IsUnitary Coord.dagger.toComplexDagger (κ.mapIso e) := by
  change Coord.dagger.adjoint (κ.map e.hom) = κ.map e.inv
  rw [← κ.map_adjoint]
  exact congrArg _ he

/-- The padded maps compose. -/
theorem map_pad_comp (M H : C) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    κ.map ((M ◁ f) ▷ H) ≫ κ.map ((M ◁ g) ▷ H) = κ.map ((M ◁ (f ≫ g)) ▷ H) := by
  rw [← κ.map_comp, ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]

/-- Padded images of two maps compose to the padded image of the composite, in composite form. -/
theorem map_pad_comp_assoc (M H : C) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) {Z : Coord}
    (h : κ.obj ((M ⊗ E) ⊗ H) ⟶ Z) :
    κ.map ((M ◁ f) ▷ H) ≫ κ.map ((M ◁ g) ▷ H) ≫ h = κ.map ((M ◁ (f ≫ g)) ▷ H) ≫ h := by
  rw [← Category.assoc, κ.map_pad_comp]

end PadCoordReading

/-- The padding of an isomorphism. -/
abbrev padIso (M H : C) {A B : C} (e : A ≅ B) : (M ⊗ A) ⊗ H ≅ (M ⊗ B) ⊗ H :=
  whiskerRightIso (whiskerLeftIso M e) H

/-- Padding a unitary isomorphism gives a unitary. -/
theorem padIso_isUnitary (M H : C) {A B : C} (e : A ≅ B) (he : IsUnitary d.toComplexDagger e) :
    IsUnitary d.toComplexDagger (padIso M H e) :=
  IsUnitary.whiskerRight d H (IsUnitary.whiskerLeft d M he)

/-- Associators are unitary. -/
theorem associator_isUnitary (X Y Z : C) : IsUnitary d.toComplexDagger (α_ X Y Z) :=
  d.adjoint_associator X Y Z

/-- Left unitors are unitary. -/
theorem leftUnitor_isUnitary (X : C) : IsUnitary d.toComplexDagger (λ_ X) :=
  d.adjoint_leftUnitor X

/-- Right unitors are unitary. -/
theorem rightUnitor_isUnitary (X : C) : IsUnitary d.toComplexDagger (ρ_ X) :=
  d.adjoint_rightUnitor X

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The padded presentations of the unit object.** -/
def unit (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) :
    PaddingPresentations κ M H (𝟙_ C) where
  left_cancel := lc
  right_cancel := rc
  Xo := 𝟙_ Coord
  presL A := κ.mapIso (padIso M H (λ_ A)) ≪≫ (λ_ _).symm
  presR A := κ.mapIso (padIso M H (ρ_ A)) ≪≫ (ρ_ _).symm
  presL_unitary A := IsUnitary.trans (κ.mapIso_isUnitary _ (padIso_isUnitary M H _ (leftUnitor_isUnitary A)))
    (IsUnitary.symm (leftUnitor_isUnitary (d := Coord.dagger) _))
  presR_unitary A := IsUnitary.trans (κ.mapIso_isUnitary _ (padIso_isUnitary M H _ (rightUnitor_isUnitary A)))
    (IsUnitary.symm (rightUnitor_isUnitary (d := Coord.dagger) _))
  presL_natural {A B} f := by
    change _ = (κ.map ((M ◁ (λ_ A).hom) ▷ H) ≫ (λ_ _).inv) ≫ (𝟙_ Coord ◁ κ.map ((M ◁ f) ▷ H)) ≫
      ((λ_ _).hom ≫ κ.map ((M ◁ (λ_ B).inv) ▷ H))
    rw [Category.assoc, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc, κ.map_pad_comp,
      κ.map_pad_comp, ← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  presR_natural {A B} f := by
    change _ = (κ.map ((M ◁ (ρ_ A).hom) ▷ H) ≫ (ρ_ _).inv) ≫ (κ.map ((M ◁ f) ▷ H) ▷ 𝟙_ Coord) ≫
      ((ρ_ _).hom ≫ κ.map ((M ◁ (ρ_ B).inv) ▷ H))
    rw [Category.assoc, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc, κ.map_pad_comp,
      κ.map_pad_comp, ← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The padded presentations of a tensor product of probes**, through the associators. -/
def tensor {X₁ X₂ : C} (P₁ : PaddingPresentations κ M H X₁) (P₂ : PaddingPresentations κ M H X₂) :
    PaddingPresentations κ M H (X₁ ⊗ X₂) where
  left_cancel := P₁.left_cancel
  right_cancel := P₁.right_cancel
  Xo := P₁.Xo ⊗ P₂.Xo
  presL A := κ.mapIso (padIso M H (α_ X₁ X₂ A)) ≪≫ P₁.presL (X₂ ⊗ A) ≪≫
    whiskerLeftIso P₁.Xo (P₂.presL A) ≪≫ (α_ P₁.Xo P₂.Xo _).symm
  presR A := κ.mapIso (padIso M H (α_ A X₁ X₂).symm) ≪≫ P₂.presR (A ⊗ X₁) ≪≫
    whiskerRightIso (P₁.presR A) P₂.Xo ≪≫ α_ _ P₁.Xo P₂.Xo
  presL_unitary A :=
    IsUnitary.trans (κ.mapIso_isUnitary _ (padIso_isUnitary M H _ (associator_isUnitary _ _ _)))
      (IsUnitary.trans (P₁.presL_unitary (X₂ ⊗ A))
        (IsUnitary.trans (IsUnitary.whiskerLeft Coord.dagger P₁.Xo (P₂.presL_unitary A))
          (IsUnitary.symm (associator_isUnitary (d := Coord.dagger) _ _ _))))
  presR_unitary A :=
    IsUnitary.trans (κ.mapIso_isUnitary _ (padIso_isUnitary M H _
        (IsUnitary.symm (associator_isUnitary _ _ _))))
      (IsUnitary.trans (P₂.presR_unitary (A ⊗ X₁))
        (IsUnitary.trans (IsUnitary.whiskerRight Coord.dagger P₂.Xo (P₁.presR_unitary A))
          (associator_isUnitary (d := Coord.dagger) _ _ _)))
  presL_natural {A B} f := by
    have e : (α_ X₁ X₂ A).hom ≫ (X₁ ◁ X₂ ◁ f) ≫ (α_ X₁ X₂ B).inv = (X₁ ⊗ X₂) ◁ f := by
      rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PadCoordReading.mapIso_hom,
      PadCoordReading.mapIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Category.assoc]
    rw [← e, ← κ.map_pad_comp, ← κ.map_pad_comp, P₁.presL_natural, P₂.presL_natural]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]
  presR_natural {A B} f := by
    have e : (α_ A X₁ X₂).inv ≫ ((f ▷ X₁) ▷ X₂) ≫ (α_ B X₁ X₂).hom = f ▷ (X₁ ⊗ X₂) := by
      rw [associator_naturality_left, Iso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PadCoordReading.mapIso_hom,
      PadCoordReading.mapIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Category.assoc]
    rw [← e, ← κ.map_pad_comp, ← κ.map_pad_comp, P₂.presR_natural, P₁.presR_natural]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

/-- **The padded presentations of an isometric sub-object of a probe** (Lemma 15.16: the lift `X ⊂ Pⁿ`):
an isometry `ι : X → X'` into a probe with padded presentations, and a coordinate isometry
`u : Xo → X'o` whose range projection is the reading of the range projection `ι^* ι` in both
presentations. -/
def restrict {X X' : C} (P' : PaddingPresentations κ M H X') (ι : X ⟶ X')
    (iso : ι ≫ d.adjoint ι = 𝟙 X) {Xo : Coord} (u : Xo ⟶ P'.Xo)
    (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
    (hL : ∀ A, κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) =
      (P'.presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ (P'.presL A).inv)
    (hR : ∀ A, κ.map ((M ◁ (A ◁ (d.adjoint ι ≫ ι))) ▷ H) =
      (P'.presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ (P'.presR A).inv) :
    PaddingPresentations κ M H X where
  left_cancel := P'.left_cancel
  right_cancel := P'.right_cancel
  Xo := Xo
  presL A :=
    { hom := κ.map ((M ◁ (ι ▷ A)) ▷ H) ≫ (P'.presL A).hom ≫ (Coord.dagger.adjoint u ▷ _)
      inv := (u ▷ _) ≫ (P'.presL A).inv ≫ κ.map ((M ◁ (d.adjoint ι ▷ A)) ▷ H)
      hom_inv_id := by
        have e1 : (P'.presL A).hom ≫ (Coord.dagger.adjoint u ▷ _) ≫ (u ▷ _) ≫ (P'.presL A).inv =
            κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) := by
          rw [hL, comp_whiskerRight, Category.assoc]
        have hι : (ι ≫ d.adjoint ι ≫ ι) ≫ d.adjoint ι = 𝟙 X := by
          rw [reassoc_of% iso, iso]
        simp only [Category.assoc]
        rw [reassoc_of% e1, κ.map_pad_comp_assoc, κ.map_pad_comp, ← comp_whiskerRight,
          ← comp_whiskerRight, hι, id_whiskerRight, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
          κ.map_id]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [κ.map_pad_comp_assoc, ← comp_whiskerRight, hL]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        simp only [← comp_whiskerRight, Category.assoc, reassoc_of% uiso, uiso, id_whiskerRight] }
  presR A :=
    { hom := κ.map ((M ◁ (A ◁ ι)) ▷ H) ≫ (P'.presR A).hom ≫ (_ ◁ Coord.dagger.adjoint u)
      inv := (_ ◁ u) ≫ (P'.presR A).inv ≫ κ.map ((M ◁ (A ◁ d.adjoint ι)) ▷ H)
      hom_inv_id := by
        have e1 : (P'.presR A).hom ≫ (_ ◁ Coord.dagger.adjoint u) ≫ (_ ◁ u) ≫ (P'.presR A).inv =
            κ.map ((M ◁ (A ◁ (d.adjoint ι ≫ ι))) ▷ H) := by
          rw [hR, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        have hι : (ι ≫ d.adjoint ι ≫ ι) ≫ d.adjoint ι = 𝟙 X := by
          rw [reassoc_of% iso, iso]
        simp only [Category.assoc]
        rw [reassoc_of% e1, κ.map_pad_comp_assoc, κ.map_pad_comp, ← MonoidalCategory.whiskerLeft_comp,
          ← MonoidalCategory.whiskerLeft_comp, hι, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.whiskerLeft_id, id_whiskerRight, κ.map_id]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [κ.map_pad_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, hR]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% uiso, uiso,
          MonoidalCategory.whiskerLeft_id] }
  presL_unitary A := by
    change Coord.dagger.adjoint (κ.map ((M ◁ (ι ▷ A)) ▷ H) ≫ (P'.presL A).hom ≫
      (Coord.dagger.adjoint u ▷ _)) = (u ▷ _) ≫ (P'.presL A).inv ≫ κ.map ((M ◁ (d.adjoint ι ▷ A)) ▷ H)
    rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerRight,
      Coord.dagger.adjoint_adjoint, P'.presL_unitary, ← κ.map_adjoint, d.adjoint_whiskerRight,
      d.adjoint_whiskerLeft, d.adjoint_whiskerRight, Category.assoc]
  presR_unitary A := by
    change Coord.dagger.adjoint (κ.map ((M ◁ (A ◁ ι)) ▷ H) ≫ (P'.presR A).hom ≫
      (_ ◁ Coord.dagger.adjoint u)) = (_ ◁ u) ≫ (P'.presR A).inv ≫ κ.map ((M ◁ (A ◁ d.adjoint ι)) ▷ H)
    rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft,
      Coord.dagger.adjoint_adjoint, P'.presR_unitary, ← κ.map_adjoint, d.adjoint_whiskerRight,
      d.adjoint_whiskerLeft, d.adjoint_whiskerLeft, Category.assoc]
  presL_natural {A B} f := by
    have e1 : (P'.presL B).hom ≫ (Coord.dagger.adjoint u ▷ _) ≫ (u ▷ _) ≫ (P'.presL B).inv =
        κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ B)) ▷ H) := by
      rw [hL, comp_whiskerRight, Category.assoc]
    have h1 : (P'.presL A).hom ≫ (P'.Xo ◁ κ.map ((M ◁ f) ▷ H)) =
        κ.map ((M ◁ (X' ◁ f)) ▷ H) ≫ (P'.presL B).hom := by
      rw [P'.presL_natural f]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have e2 : (((ι ▷ A) ≫ (X' ◁ f)) ≫ ((d.adjoint ι ≫ ι) ▷ B)) ≫ (d.adjoint ι ▷ B) = X ◁ f := by
      rw [← whisker_exchange]
      simp only [Category.assoc, ← comp_whiskerRight, reassoc_of% iso, iso, id_whiskerRight,
        Category.comp_id]
    change κ.map ((M ◁ (X ◁ f)) ▷ H) =
      (κ.map ((M ◁ (ι ▷ A)) ▷ H) ≫ (P'.presL A).hom ≫ (Coord.dagger.adjoint u ▷ _)) ≫
        (Xo ◁ κ.map ((M ◁ f) ▷ H)) ≫ ((u ▷ _) ≫ (P'.presL B).inv ≫ κ.map ((M ◁ (d.adjoint ι ▷ B)) ▷ H))
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% h1, reassoc_of% e1, κ.map_pad_comp_assoc,
      κ.map_pad_comp_assoc, κ.map_pad_comp, e2]
  presR_natural {A B} f := by
    have e1 : (P'.presR B).hom ≫ (_ ◁ Coord.dagger.adjoint u) ≫ (_ ◁ u) ≫ (P'.presR B).inv =
        κ.map ((M ◁ (B ◁ (d.adjoint ι ≫ ι))) ▷ H) := by
      rw [hR, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h1 : (P'.presR A).hom ≫ (κ.map ((M ◁ f) ▷ H) ▷ P'.Xo) =
        κ.map ((M ◁ (f ▷ X')) ▷ H) ≫ (P'.presR B).hom := by
      rw [P'.presR_natural f]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have e2 : (((A ◁ ι) ≫ (f ▷ X')) ≫ (B ◁ (d.adjoint ι ≫ ι))) ≫ (B ◁ d.adjoint ι) = f ▷ X := by
      rw [whisker_exchange]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% iso, iso,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    change κ.map ((M ◁ (f ▷ X)) ▷ H) =
      (κ.map ((M ◁ (A ◁ ι)) ▷ H) ≫ (P'.presR A).hom ≫ (_ ◁ Coord.dagger.adjoint u)) ≫
        (κ.map ((M ◁ f) ▷ H) ▷ Xo) ≫ ((_ ◁ u) ≫ (P'.presR B).inv ≫ κ.map ((M ◁ (B ◁ d.adjoint ι)) ▷ H))
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, reassoc_of% h1, reassoc_of% e1, κ.map_pad_comp_assoc,
      κ.map_pad_comp_assoc, κ.map_pad_comp, e2]

/-- **The padded presentations of the powers `Pⁿ` of a probe** (`P⁰` the unit). -/
def power {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide)
    (Pr : PaddingPresentations κ M H s.probe.obj) : ∀ n, PaddingPresentations κ M H (s.power n)
  | 0 => unit Pr.left_cancel Pr.right_cancel
  | n + 1 => tensor Pr (power s Pr n)

/-- **The padded presentations of a lift** (Lemma 15.16: `X` is the lift of `P_B B`, the range of the
projection that `P_B` induces on the corresponding word in `P`), from those of the probe and a
coordinate isometry whose range projection reads the projection `P_B` of the lift in both padded
presentations of `Pⁿ`. -/
def lift {act : ActualClass d} {D : ChainData d act} {s : D.ProbeSide}
    (Pr : PaddingPresentations κ M H s.probe.obj) (X : TotalZeroLift s) {Xo : Coord}
    (u : Xo ⟶ (power s Pr X.n).Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
    (hL : ∀ A, κ.map ((M ◁ (X.proj ▷ A)) ▷ H) =
      ((power s Pr X.n).presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ ((power s Pr X.n).presL A).inv)
    (hR : ∀ A, κ.map ((M ◁ (A ◁ X.proj)) ▷ H) =
      ((power s Pr X.n).presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ ((power s Pr X.n).presR A).inv) :
    PaddingPresentations κ M H X.range :=
  restrict (power s Pr X.n) X.incl X.incl_iso u uiso hL hR

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
