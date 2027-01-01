module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedVacuum
public import SymPlGH.Evaluation.Odd.Record.PadRestrict

/-!
# Cables of conjugated passages and the absorption of a self-crossing by a code product (Lemma 15.17)

Lemma 15.17 (the product of a lifted code after the induced self-crossing is the product),
Lemma 15.16 (the passages through words are cabled from the letters).

For maps of passages of one passing object `B` through two carriers:

* `passCableMap_conjPassing`: the cable of two maps conjugated by `u : B → B'` and `v : B' → B` is the cable
  conjugated by `u`, `v`, with `v ≫ u` inserted between the two letters; `passCableMap_ends`: maps on the input of the
  first letter and the output of the second pass out of the cable;
* `passCableMap_unit`, `passCableMap_passive`: the cable with the passage through the unit, and maps of the second
  carrier passing out of the cable; `passive_cable_eq`: the passage through a chain word `P ⊗ (P ⊗ 𝟙)` conjugated by
  an isometry `U` into it is the cable over `P ⊗ P` conjugated by `U (1 ⊗ ρ)`;
* `selfAbsorb_core`, `selfAbsorb_core_smul`: **a code product on a range absorbs the cut cable of a passage**, when
  its compression to the code is absorbed by the code product;
* `PaddingPresentations.readsL₂_throughUnit`: the passage through the unit is read as the unitors of the coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The cable of two conjugated maps of passages** is the conjugated cable, `v ≫ u` inserted between the letters. -/
theorem passCableMap_conjPassing {B B' Z₁ Z₂ : C} (u : B ⟶ B') (v : B' ⟶ B) (m₁ : B' ⊗ Z₁ ⟶ Z₁ ⊗ B')
    (m₂ : B' ⊗ Z₂ ⟶ Z₂ ⊗ B') :
    passCableMap ((u ▷ Z₁) ≫ m₁ ≫ (Z₁ ◁ v)) ((u ▷ Z₂) ≫ m₂ ≫ (Z₂ ◁ v)) =
      (u ▷ (Z₁ ⊗ Z₂)) ≫ passCableMap (m₁ ≫ (Z₁ ◁ (v ≫ u))) m₂ ≫ ((Z₁ ⊗ Z₂) ◁ v) := by
  unfold passCableMap
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_left_assoc]
  congr 2
  rw [associator_inv_naturality_right]
  simp only [associator_naturality_middle_assoc]

/-- **The cable of a map with the passage through the unit** is the map conjugated by the right unitor of the
carrier. -/
theorem passCableMap_unit {B Z : C} (m : B ⊗ Z ⟶ Z ⊗ B) :
    passCableMap m ((ρ_ B).hom ≫ (λ_ B).inv) = (B ◁ (ρ_ Z).hom) ≫ m ≫ ((ρ_ Z).inv ▷ B) := by
  unfold passCableMap
  rw [MonoidalCategory.whiskerRight_id]
  simp only [Category.assoc]
  monoidal

/-- **The cable is natural for maps of the carriers**: maps of the second carrier pass out of the cable. -/
theorem passCableMap_passive {B Z₁ Z₂ Z₂' : C} (m₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (m₂ : B ⊗ Z₂' ⟶ Z₂' ⊗ B)
    (f : Z₂ ⟶ Z₂') (g : Z₂' ⟶ Z₂) :
    passCableMap m₁ ((B ◁ f) ≫ m₂ ≫ (g ▷ B)) = (B ◁ (Z₁ ◁ f)) ≫ passCableMap m₁ m₂ ≫ ((Z₁ ◁ g) ▷ B) := by
  unfold passCableMap
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle]

/-- **Maps on the input of the first letter and on the output of the second pass out of the cable.** -/
theorem passCableMap_ends {B Z₁ Z₂ : C} (w w' : B ⟶ B) (m₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (m₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B) :
    passCableMap ((w ▷ Z₁) ≫ m₁) (m₂ ≫ (Z₂ ◁ w')) = (w ▷ (Z₁ ⊗ Z₂)) ≫ passCableMap m₁ m₂ ≫ ((Z₁ ⊗ Z₂) ◁ w') := by
  unfold passCableMap
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_left_assoc, associator_inv_naturality_right]

/-- **The absorption of a self-crossing by a product of a code on a range** (Lemma 15.17): for an isometry `J` of a
range `R` into `P ⊗ P` with range projection `Π`, a code with isometry `ι` into the range of `Π` and projection
`Q = ι^* ι`, a passage `K` of `P ⊗ P` through `P` passing `Π`, and a product `pm` restricting along `ι` to `μ`, if the
compression of the cable of `K` to the code is absorbed by `μ`, then the product on the range, cut by the code, absorbs
the cable of the cut of `K` through `R`, compressed by `J`. -/
theorem selfAbsorb_core {R P G : C} (J : R ⟶ P ⊗ P) (Jd : P ⊗ P ⟶ R) (iso : G ⟶ P ⊗ P) (isod : P ⊗ P ⟶ G)
    (Q : P ⊗ P ⟶ P ⊗ P) (Pi : P ⊗ P ⟶ P ⊗ P) (K : (P ⊗ P) ⊗ P ⟶ P ⊗ (P ⊗ P)) (pm : (P ⊗ P) ⊗ (P ⊗ P) ⟶ P ⊗ P)
    (μ : G ⊗ G ⟶ P ⊗ P) (hQ : Q = isod ≫ iso) (hJ : Jd ≫ J = Pi) (hPi : Pi ≫ Pi = Pi) (hiso : iso ≫ Pi = iso)
    (hisod : Pi ≫ isod = isod) (hisoiso : iso ≫ isod = 𝟙 G) (hcomm : (Pi ▷ P) ≫ K = K ≫ (P ◁ Pi))
    (hpm : (iso ⊗ₘ iso) ≫ pm = μ) (hσ : (iso ⊗ₘ iso) ≫ passCableMap K K ≫ (isod ⊗ₘ isod) ≫ μ = μ) :
    ((J ≫ Q ≫ Jd) ⊗ₘ (J ≫ Q ≫ Jd)) ≫
        ((J ⊗ₘ J) ≫ passCableMap ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) ≫ (Jd ⊗ₘ Jd)) ≫
        (J ⊗ₘ J) ≫ ((Q ⊗ₘ Q) ≫ pm ≫ Q) ≫ Jd =
      ((J ≫ Q ≫ Jd) ⊗ₘ (J ≫ Q ≫ Jd)) ≫ (J ⊗ₘ J) ≫ ((Q ⊗ₘ Q) ≫ pm ≫ Q) ≫ Jd := by
  subst hQ
  have hK1 : (Pi ▷ P) ≫ K ≫ (P ◁ Pi) = (Pi ▷ P) ≫ K := by
    rw [reassoc_of% hcomm, ← MonoidalCategory.whiskerLeft_comp, hPi, hcomm]
  have hK2 : (Pi ▷ P) ≫ K ≫ (P ◁ Pi) = K ≫ (P ◁ Pi) := by rw [hK1, hcomm]
  have hcab : passCableMap ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) =
      (Pi ▷ (P ⊗ P)) ≫ passCableMap K K ≫ ((P ⊗ P) ◁ Pi) := by
    exact (congrArg₂ passCableMap hK1 hK2).trans (passCableMap_ends Pi Pi K K)
  have hJ' : ∀ {Z : C} (h : P ⊗ P ⟶ Z), Jd ≫ J ≫ h = Pi ≫ h := fun h => by rw [← Category.assoc, hJ]

  have hiso' : ∀ {Z : C} (h : P ⊗ P ⟶ Z), iso ≫ Pi ≫ h = iso ≫ h := fun h => by rw [← Category.assoc, hiso]
  have hisod' : ∀ {Z : C} (h : G ⟶ Z), Pi ≫ isod ≫ h = isod ≫ h := fun h => by rw [← Category.assoc, hisod]
  have hisoiso' : ∀ {Z : C} (h : G ⟶ Z), iso ≫ isod ≫ h = h := fun h => by
    rw [← Category.assoc, hisoiso, Category.id_comp]
  have hA : ((J ≫ (isod ≫ iso) ≫ Jd) ⊗ₘ (J ≫ (isod ≫ iso) ≫ Jd)) ≫ (J ⊗ₘ J) ≫ (Pi ⊗ₘ 𝟙 (P ⊗ P)) =
      ((J ≫ isod) ⊗ₘ (J ≫ isod)) ≫ (iso ⊗ₘ iso) := by
    simp only [tensorHom_comp_tensorHom, Category.assoc, Category.comp_id, hJ', hJ, hiso', hiso]
  have hB : (𝟙 (P ⊗ P) ⊗ₘ Pi) ≫ (Jd ⊗ₘ Jd) ≫ (J ⊗ₘ J) ≫ ((isod ≫ iso) ⊗ₘ (isod ≫ iso)) =
      (isod ⊗ₘ isod) ≫ (iso ⊗ₘ iso) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, hJ', hisod']
  have hC : ((J ≫ (isod ≫ iso) ≫ Jd) ⊗ₘ (J ≫ (isod ≫ iso) ≫ Jd)) ≫ (J ⊗ₘ J) ≫
      ((isod ≫ iso) ⊗ₘ (isod ≫ iso)) = ((J ≫ isod) ⊗ₘ (J ≫ isod)) ≫ (iso ⊗ₘ iso) := by
    simp only [tensorHom_comp_tensorHom, Category.assoc, hJ', hiso', hisoiso']
  calc _ = (((J ≫ (isod ≫ iso) ≫ Jd) ⊗ₘ (J ≫ (isod ≫ iso) ≫ Jd)) ≫ (J ⊗ₘ J) ≫ (Pi ⊗ₘ 𝟙 (P ⊗ P))) ≫
        passCableMap K K ≫ ((𝟙 (P ⊗ P) ⊗ₘ Pi) ≫ (Jd ⊗ₘ Jd) ≫ (J ⊗ₘ J) ≫ ((isod ≫ iso) ⊗ₘ (isod ≫ iso))) ≫
          pm ≫ (isod ≫ iso) ≫ Jd := by
        rw [hcab, tensorHom_id, id_tensorHom]; simp only [Category.assoc]
    _ = ((J ≫ isod) ⊗ₘ (J ≫ isod)) ≫ μ ≫ (isod ≫ iso) ≫ Jd := by
        rw [hA, hB]; simp only [Category.assoc]; rw [reassoc_of% hpm, reassoc_of% hσ]
    _ = _ := by
        rw [← hpm]; simp only [← Category.assoc]; rw [← hC]; simp only [Category.assoc]

/-- **The cable of a conjugated passage over the chain word of a square**: for a passage `T` of `R` through `P`
conjugated from a passage `K'` of `P ⊗ P` along `J = U (1 ⊗ ρ)`, whose output is fixed by `Jᴰ J`, the passage of `R`
through `P ⊗ (P ⊗ 𝟙)`, letter after letter, compressed by `U`, is the cable of `K'` over `P ⊗ P` conjugated by `J`. -/
theorem passive_cable_eq {R P : C} (U : R ⟶ P ⊗ (P ⊗ 𝟙_ C)) (Ud : P ⊗ (P ⊗ 𝟙_ C) ⟶ R)
    (K' : (P ⊗ P) ⊗ P ⟶ P ⊗ (P ⊗ P))
    (hK : K' ≫ (P ◁ (((P ◁ (ρ_ P).inv) ≫ Ud) ≫ U ≫ (P ◁ (ρ_ P).hom))) = K') :
    (R ◁ U) ≫ passCableMap (((U ≫ (P ◁ (ρ_ P).hom)) ▷ P) ≫ K' ≫ (P ◁ ((P ◁ (ρ_ P).inv) ≫ Ud)))
        (passCableMap (((U ≫ (P ◁ (ρ_ P).hom)) ▷ P) ≫ K' ≫ (P ◁ ((P ◁ (ρ_ P).inv) ≫ Ud)))
          ((ρ_ R).hom ≫ (λ_ R).inv)) ≫ (Ud ▷ R) =
      ((U ≫ (P ◁ (ρ_ P).hom)) ⊗ₘ (U ≫ (P ◁ (ρ_ P).hom))) ≫ passCableMap K' K' ≫
        (((P ◁ (ρ_ P).inv) ≫ Ud) ⊗ₘ ((P ◁ (ρ_ P).inv) ≫ Ud)) := by
  rw [passCableMap_unit, passCableMap_passive, passCableMap_conjPassing, hK]
  simp only [MonoidalCategory.tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]


/-- A map conjugated by the right unitor on the passing square, then by `U`, is conjugated by `U (1 ⊗ ρ)`. -/
theorem unitorConj_whisker {R P : C} (U : R ⟶ P ⊗ (P ⊗ 𝟙_ C)) (Ud : P ⊗ (P ⊗ 𝟙_ C) ⟶ R)
    (C₀ C₁ : (P ⊗ P) ⊗ P ⟶ P ⊗ (P ⊗ P)) (h : C₀ = C₁) :
    (U ▷ P) ≫ (((P ◁ (ρ_ P).hom) ▷ P) ≫ C₀ ≫ (P ◁ (P ◁ (ρ_ P).inv))) ≫ (P ◁ Ud) =
      ((U ≫ (P ◁ (ρ_ P).hom)) ▷ P) ≫ C₁ ≫ (P ◁ ((P ◁ (ρ_ P).inv) ≫ Ud)) := by
  subst h
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A cut by an idempotent on the output absorbs a second cut. -/
theorem cut_idem_whisker {B P : C} (Pi : B ⟶ B) (K : B ⊗ P ⟶ P ⊗ B) (h : Pi ≫ Pi = Pi) :
    ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) ≫ (P ◁ Pi) = (Pi ▷ P) ≫ K ≫ (P ◁ Pi) := by
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h]

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- `selfAbsorb_core` with the restricted product a scalar multiple of a product absorbing the compressed cable. -/
theorem selfAbsorb_core_smul {R P G : C} (J : R ⟶ P ⊗ P) (Jd : P ⊗ P ⟶ R) (iso : G ⟶ P ⊗ P) (isod : P ⊗ P ⟶ G)
    (Q : P ⊗ P ⟶ P ⊗ P) (Pi : P ⊗ P ⟶ P ⊗ P) (K : (P ⊗ P) ⊗ P ⟶ P ⊗ (P ⊗ P)) (pm : (P ⊗ P) ⊗ (P ⊗ P) ⟶ P ⊗ P)
    (c : ℂ) (μ : G ⊗ G ⟶ P ⊗ P) (hQ : Q = isod ≫ iso) (hJ : Jd ≫ J = Pi) (hPi : Pi ≫ Pi = Pi)
    (hiso : iso ≫ Pi = iso) (hisod : Pi ≫ isod = isod) (hisoiso : iso ≫ isod = 𝟙 G)
    (hcomm : (Pi ▷ P) ≫ K = K ≫ (P ◁ Pi)) (hpm : (iso ⊗ₘ iso) ≫ pm = c • μ)
    (hσ : (iso ⊗ₘ iso) ≫ passCableMap K K ≫ (isod ⊗ₘ isod) ≫ μ = μ) :
    ((J ≫ Q ≫ Jd) ⊗ₘ (J ≫ Q ≫ Jd)) ≫
        ((J ⊗ₘ J) ≫ passCableMap ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) ((Pi ▷ P) ≫ K ≫ (P ◁ Pi)) ≫ (Jd ⊗ₘ Jd)) ≫
        (J ⊗ₘ J) ≫ ((Q ⊗ₘ Q) ≫ pm ≫ Q) ≫ Jd =
      ((J ≫ Q ≫ Jd) ⊗ₘ (J ≫ Q ≫ Jd)) ≫ (J ⊗ₘ J) ≫ ((Q ⊗ₘ Q) ≫ pm ≫ Q) ≫ Jd :=
  selfAbsorb_core J Jd iso isod Q Pi K pm (c • μ) hQ hJ hPi hiso hisod hisoiso hcomm hpm
    (by simp only [Linear.comp_smul, hσ])

end Linear

section Reads

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

namespace PaddingPresentations

/-- **The passage through the unit is read as the unitors of the coordinates.** -/
theorem readsL₂_throughUnit {X : C} (P : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) :
    ReadsL₂ (tensor P (unit (κ := κ) lc rc)) (tensor (unit (κ := κ) lc rc) P) ((ρ_ X).hom ≫ (λ_ X).inv)
      ((ρ_ P.Xo).hom ≫ (λ_ P.Xo).inv) := by
  have h := readsL₂_adjoint (readsL₂_leftUnitor P lc rc)
  rw [d.adjoint_leftUnitor] at h
  exact readsL₂_comp (readsL₂_rightUnitor P lc rc)
    (readsL₂_coord_congr h (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_leftUnitor _))

end PaddingPresentations

end Reads

end SymPlGH.Evaluation.Odd.Detectors
