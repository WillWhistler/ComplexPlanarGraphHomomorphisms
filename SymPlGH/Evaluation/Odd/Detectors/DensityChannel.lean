module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedVacuum

/-!
# The initial reader and the vacuum flip from the density channel (Lemma 15.16, Steps 1–2)

Lemma 15.16: the same argument for `P^+`, with `P^+(z ⊗ η) = z p_t ⊗ η`, gives
`P^+ = Σ_g W_g ⊗ P_g` over the atoms `P_g` of `K_D`, with `W_g ∈ End(C)` and `W_0 = R_(p_t)`;
evaluating `P^+` at the host unit, `R^*(I_Y ⊗ d) = d ⊗ I_Y` gives the initial reader
`R(d ⊗ p_t) = Σ_g z_g ⊗ P_g d`, `z_g := W_g(I_Y)`, with `z_0 = p_t`; for `d` in the vacuum range `P_0 D` this is
`R(d ⊗ p_t) = p_t ⊗ d`.

For a passage `R` of the probe `A` through a carrier `C` (the cable through `Y ⊗ Yᵛ`), a map `Rp` of `C` (the right
multiplication by the density) and the density channel `P⁺ = R^* (1 ⊗ Rp) R` (`densityPlus`):

* `densityPlus_at_unit`: when a vector `iY` of `C` (the identity of `Y`) passes `R` literally and `iY Rp = δ`,
  `P⁺(iY ⊗ d) = R(d ⊗ δ)`;
* `initialReader_of_code`: if `P⁺ = ∑_g W_g ⊗ P_g`, the initial reader `R(d ⊗ δ) = ∑_g z_g ⊗ P_g d` holds with
  `z_g = iY W_g`;
* `vacuumFlip_of_code`: for orthogonal atoms and `W_vac = Rp`, the density `δ` passes literally on the range of the
  vacuum atom.

Conjugation of the passing object by a map `w` with a left inverse `w'`: `readsOn_conj`, `readsOn_of_conj` (a literal
reading on `Q` becomes one on `w Q w'`), `passCableMap_conj` (the cable of conjugates is the conjugate of the cable),
`mateMap_conj` (the genuine mate of a conjugate by `w` and `w' = w^*` is the conjugate of the genuine mate).

At the padded ordinary passage, for the padded presentations of a probe power of length one
(`PaddingPresentations.power s Pr 1`, the probe tensored with the unit presentation):

* `tensor_unit_readSq`, `power_one_ordinaryPassage_map`, `power_one_mate_map`: the ordinary passage of the power
  of length one and its genuine mate are those of the probe conjugated by the right unitor;
* `vacuumReads_power_one`: the vacuum reads of the bent densities at the probe give those at the power of length one,
  on the vacuum conjugated by the right unitor.

At the probe (`PaddingPresentations P'` of the probe, with unitary genuine mates of its ordinary passages):

* `coordCap_adjoint`, `coord_zag`: the standard duality of a coordinate space is a dagger duality with both snakes;
* `bentPassage i j`: the passage of the probe through the bent carrier `Zᵢᵛ ⊗ Zⱼ` and its dual, the cable of the
  genuine mates and the ordinary passages; `bentUnit_transparent`: the nested standard cup, the identity vector of the
  bent carrier, passes it literally;
* `vacuumReads_of_code`: from the code decomposition of the density channel of every bent passage at the bent
  densities (Step 1), the vacuum reads of the bent densities hold on the range of the vacuum atom (Step 2).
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

/-! ### The density channel -/

section Channel

variable {A Cc : C} (R : Passage d A Cc)

/-- **The density channel** `P⁺ = R^* (1 ⊗ Rp) R` on `C ⊗ A` (Lemma 15.16, Step 1), for a map `Rp` of the carrier. -/
def densityPlus (Rp : Cc ⟶ Cc) : Cc ⊗ A ⟶ Cc ⊗ A := d.adjoint R.map ≫ (A ◁ Rp) ≫ R.map

variable {S : Type} [Fintype S] (P : S → (A ⟶ A)) (W : S → (Cc ⟶ Cc))

end Channel

/-! ### Conjugation of the passing object -/

/-- **A literal reading survives conjugation of the passing object** by a map `w` with a left inverse `w'`
(`w' w = 1`). -/
theorem readsOn_conj {B B' Z : C} (w : B' ⟶ B) (w' : B ⟶ B') (hw : w' ≫ w = 𝟙 B) (m : B ⊗ Z ⟶ Z ⊗ B)
    {Q : B ⟶ B} {δ : 𝟙_ C ⟶ Z} (h : ReadsOn m Q δ δ) :
    ReadsOn ((w ▷ Z) ≫ m ≫ (Z ◁ w')) (w ≫ Q ≫ w') δ δ := by
  unfold ReadsOn at h ⊢
  have e1 : (ρ_ B').inv ≫ B' ◁ δ ≫ (w ▷ Z) = w ≫ (ρ_ B).inv ≫ B ◁ δ := by
    rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc]
  have e2 : w' ≫ (λ_ B').inv ≫ δ ▷ B' = (λ_ B).inv ≫ δ ▷ B ≫ (Z ◁ w') := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% hw, reassoc_of% h, e2]

/-- `readsOn_conj` for a map given as a conjugate. -/
theorem readsOn_of_conj {B B' Z : C} (w : B' ⟶ B) (w' : B ⟶ B') (hw : w' ≫ w = 𝟙 B) {m : B ⊗ Z ⟶ Z ⊗ B}
    {m' : B' ⊗ Z ⟶ Z ⊗ B'} (hm : m' = (w ▷ Z) ≫ m ≫ (Z ◁ w')) {Q : B ⟶ B} {δ : 𝟙_ C ⟶ Z}
    (h : ReadsOn m Q δ δ) : ReadsOn m' (w ≫ Q ≫ w') δ δ := by
  rw [hm]
  exact readsOn_conj w w' hw m h

/-- **The cable of two conjugates is the conjugate of the cable**, for `u` with a left inverse `u'` (`u' u = 1`). -/
theorem passCableMap_conj {B Xo Z₁ Z₂ : C} (u : Xo ⟶ B) (u' : B ⟶ Xo) (hu : u' ≫ u = 𝟙 B)
    (m₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (m₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B) :
    passCableMap ((u ▷ Z₁) ≫ m₁ ≫ (Z₁ ◁ u')) ((u ▷ Z₂) ≫ m₂ ≫ (Z₂ ◁ u')) =
      (u ▷ (Z₁ ⊗ Z₂)) ≫ passCableMap m₁ m₂ ≫ ((Z₁ ⊗ Z₂) ◁ u') := by
  simp only [passCableMap]
  calc _ = 𝟙 _ ⊗≫ (u ▷ Z₁) ▷ Z₂ ⊗≫ m₁ ▷ Z₂ ⊗≫ Z₁ ◁ ((u' ≫ u) ▷ Z₂) ⊗≫ Z₁ ◁ m₂ ⊗≫
        Z₁ ◁ Z₂ ◁ u' ⊗≫ 𝟙 ((Z₁ ⊗ Z₂) ⊗ Xo) := by monoidal
    _ = _ := by rw [hu]; monoidal

/-- **The genuine mate of a conjugate is the conjugate of the genuine mate**, for a conjugation by `w` and
`w' = w^*`. -/
theorem mateMap_conj {Z Zd X X' : C} (η : 𝟙_ C ⟶ Zd ⊗ Z) (ε : Z ⊗ Zd ⟶ 𝟙_ C) (r : Passage d X' Z)
    (r' : Passage d X Z) (w : X ⟶ X') (w' : X' ⟶ X) (hw : d.adjoint w = w')
    (h : r'.map = (w ▷ Z) ≫ r.map ≫ (Z ◁ w')) :
    mateMap η ε r' = (w ▷ Zd) ≫ mateMap η ε r ≫ (Zd ◁ w') := by
  subst hw
  exact mateMap_restrict η ε r r' w h

/-! ### The power of length one -/

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The ordinary reading of the passage of `P ⊗ 1`** (the probe tensored with the unit presentation) is the ordinary
reading of the passage of `P` conjugated by the right unitor. -/
theorem tensor_unit_readSq {X₁ : C} (P₁ : PaddingPresentations κ M H X₁) {Z : C} (F₁ : X₁ ⊗ Z ⟶ Z ⊗ X₁) :
    (tensor P₁ (unit P₁.left_cancel P₁.right_cancel)).toPaddingData.readSq
        ((α_ X₁ (𝟙_ C) Z).hom ≫ X₁ ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ (α_ X₁ Z (𝟙_ C)).inv ≫ F₁ ▷ 𝟙_ C ≫
          (α_ Z X₁ (𝟙_ C)).hom) =
      ((ρ_ P₁.Xo).hom ▷ _) ≫ P₁.toPaddingData.readSq F₁ ≫ (_ ◁ (ρ_ P₁.Xo).inv) := by
  have hL := P₁.presL_natural (λ_ Z).hom
  have hcomb : κ.map ((M ◁ (α_ X₁ (𝟙_ C) Z).inv) ▷ H) ≫
      κ.map ((M ◁ ((α_ X₁ (𝟙_ C) Z).hom ≫ X₁ ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ (α_ X₁ Z (𝟙_ C)).inv ≫
        F₁ ▷ 𝟙_ C ≫ (α_ Z X₁ (𝟙_ C)).hom)) ▷ H) ≫
      κ.map ((M ◁ (α_ Z X₁ (𝟙_ C)).inv) ▷ H) ≫ κ.map ((M ◁ (ρ_ (Z ⊗ X₁)).hom) ▷ H) =
      κ.map ((M ◁ (X₁ ◁ (λ_ Z).hom)) ▷ H) ≫ κ.map ((M ◁ F₁) ▷ H) := by
    rw [κ.map_pad_comp_assoc, κ.map_pad_comp_assoc, κ.map_pad_comp, κ.map_pad_comp]
    exact congrArg (fun k => κ.map ((M ◁ k) ▷ H)) (by monoidal)
  change ((κ.mapIso (padIso M H (α_ X₁ (𝟙_ C) Z)) ≪≫ P₁.presL (𝟙_ C ⊗ Z) ≪≫
      whiskerLeftIso P₁.Xo (κ.mapIso (padIso M H (λ_ Z)) ≪≫ (λ_ _).symm) ≪≫ (α_ P₁.Xo (𝟙_ Coord) _).symm).inv) ≫
    κ.map ((M ◁ ((α_ X₁ (𝟙_ C) Z).hom ≫ X₁ ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ (α_ X₁ Z (𝟙_ C)).inv ≫ F₁ ▷ 𝟙_ C ≫
      (α_ Z X₁ (𝟙_ C)).hom)) ▷ H) ≫
    ((κ.mapIso (padIso M H (α_ Z X₁ (𝟙_ C)).symm) ≪≫ (κ.mapIso (padIso M H (ρ_ (Z ⊗ X₁))) ≪≫ (ρ_ _).symm) ≪≫
      whiskerRightIso (P₁.presR Z) (𝟙_ Coord) ≪≫ α_ _ P₁.Xo (𝟙_ Coord)).hom) =
    ((ρ_ P₁.Xo).hom ▷ _) ≫ ((P₁.presL Z).inv ≫ κ.map ((M ◁ F₁) ▷ H) ≫ (P₁.presR Z).hom) ≫ (_ ◁ (ρ_ P₁.Xo).inv)
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    PadCoordReading.mapIso_inv, PadCoordReading.mapIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    Category.assoc]
  rw [reassoc_of% hcomb, hL]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, κ.map_pad_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, κ.map_id, Category.comp_id]
  monoidal

variable {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide) (Pr : PaddingPresentations κ M H s.probe.obj)

/-- **The ordinary passage of the power of length one** is that of the probe conjugated by the right unitor. -/
theorem power_one_ordinaryPassage_map {Y : C} (c : Passage d s.probe.obj Y) :
    ((power s Pr 1).toPaddingData.ordinaryPassage (s.powerThrough c 1)).map =
      ((ρ_ Pr.Xo).hom ▷ _) ≫ (Pr.toPaddingData.ordinaryPassage c).map ≫ (_ ◁ (ρ_ Pr.Xo).inv) :=
  tensor_unit_readSq Pr c.map

/-- The genuine mate of the ordinary passage of the power of length one is that of the probe conjugated by the right
unitor. -/
theorem power_one_mate_map {Y : C} (c : Passage d s.probe.obj Y) :
    mateMap (coordCup _) (coordCap _) ((power s Pr 1).toPaddingData.ordinaryPassage (s.powerThrough c 1)) =
      ((ρ_ Pr.Xo).hom ▷ _) ≫ mateMap (coordCup _) (coordCap _) (Pr.toPaddingData.ordinaryPassage c) ≫
        (_ ◁ (ρ_ Pr.Xo).inv) :=
  mateMap_conj (coordCup _) (coordCap _) _ _ (ρ_ Pr.Xo).hom (ρ_ Pr.Xo).inv (adjoint_rightUnitor_hom Coord.dagger Pr.Xo)
    (power_one_ordinaryPassage_map s Pr c)

/-- **The vacuum reads at the probe give those at the power of length one**, on the vacuum conjugated by the right
unitor. -/
theorem vacuumReads_power_one {ι : Type} {obj : ι → C} (c : ∀ i, Passage d s.probe.obj (obj i)) {V : Pr.Xo ⟶ Pr.Xo}
    {S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop} (h : VacuumReads Pr c V S) :
    VacuumReads (power s Pr 1) (fun i => s.powerThrough (c i) 1) ((ρ_ Pr.Xo).hom ≫ V ≫ (ρ_ Pr.Xo).inv) S := by
  have hw : (ρ_ Pr.Xo).inv ≫ (ρ_ Pr.Xo).hom = 𝟙 Pr.Xo := Iso.inv_hom_id _
  have key : ∀ i j, passCableMap
      (passCableMap (mateMap (coordCup _) (coordCap _) ((power s Pr 1).toPaddingData.ordinaryPassage
          (s.powerThrough (c i) 1)))
        ((power s Pr 1).toPaddingData.ordinaryPassage (s.powerThrough (c j) 1)).map)
      (passCableMap (mateMap (coordCup _) (coordCap _) ((power s Pr 1).toPaddingData.ordinaryPassage
          (s.powerThrough (c j) 1)))
        ((power s Pr 1).toPaddingData.ordinaryPassage (s.powerThrough (c i) 1)).map) =
      ((ρ_ Pr.Xo).hom ▷ _) ≫ passCableMap
        (passCableMap (mateMap (coordCup _) (coordCap _) (Pr.toPaddingData.ordinaryPassage (c i)))
          (Pr.toPaddingData.ordinaryPassage (c j)).map)
        (passCableMap (mateMap (coordCup _) (coordCap _) (Pr.toPaddingData.ordinaryPassage (c j)))
          (Pr.toPaddingData.ordinaryPassage (c i)).map) ≫ (_ ◁ (ρ_ Pr.Xo).inv) := fun i j =>
    (congrArg₂ passCableMap
      (congrArg₂ passCableMap (power_one_mate_map s Pr (c i)) (power_one_ordinaryPassage_map s Pr (c j)))
      (congrArg₂ passCableMap (power_one_mate_map s Pr (c j)) (power_one_ordinaryPassage_map s Pr (c i)))).trans
    ((congrArg₂ passCableMap (passCableMap_conj _ _ hw _ _) (passCableMap_conj _ _ hw _ _)).trans
      (passCableMap_conj _ _ hw _ _))
  intro i j f hf
  obtain ⟨h1, h2⟩ := h i j f hf
  exact ⟨readsOn_of_conj _ _ hw (key i j) h1, readsOn_of_conj _ _ hw (key j i) h2⟩

end PaddingPresentations

/-! ### The bent carriers at the probe -/

/-- The cup of the standard duality is the adjoint of its cap. -/
theorem coordCap_adjoint (Z : Coord) : Coord.dagger.adjoint (coordCap Z) = coordCup Z := by
  ext p x
  change star (Coord.mat (coordCap Z) x p) = Coord.mat (coordCup Z) p x
  simp [coordCap, coordCup]

/-- The adjoint of the coordinate cup is the coordinate cap. -/
theorem coordCup_adjoint (Z : Coord) : Coord.dagger.adjoint (coordCup Z) = coordCap Z := by
  rw [← coordCap_adjoint, Coord.dagger.adjoint_adjoint]

/-- **The second snake of the standard duality**, the adjoint of the first. -/
theorem coord_zag (Z : Coord) :
    coordCup Z ▷ Z ≫ (α_ Z Z Z).hom ≫ Z ◁ coordCap Z = (λ_ Z).hom ≫ (ρ_ Z).inv := by
  have h := congrArg Coord.dagger.adjoint (coord_zig Z)
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_inv,
    adjoint_leftUnitor_inv, adjoint_rightUnitor_hom, coordCap_adjoint, coordCup_adjoint, Category.assoc] at h
  exact h

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C} {Y : C} (P' : PaddingPresentations κ M H Y) {ι : Type} {obj : ι → C}
  (c : ∀ i, Passage d Y (obj i))
  (mate_left : ∀ i, mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)) ≫
    Coord.dagger.adjoint (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i))) = 𝟙 _)
  (mate_right : ∀ i, Coord.dagger.adjoint (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i))) ≫
    mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)) = 𝟙 _)

/-- The genuine mate of the ordinary passage through `obj i`, a passage when it is unitary. -/
def matePassage (i : ι) : Passage Coord.dagger P'.Xo (P'.toPaddingData.padObj (obj i)) :=
  ⟨mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)), mate_left i, mate_right i⟩

/-- **The passage of the probe through the bent carrier** `Zᵢᵛ ⊗ Zⱼ` and its dual `Zⱼᵛ ⊗ Zᵢ`: the cable of the
genuine mates and of the ordinary passages. -/
def bentPassage (i j : ι) : Passage Coord.dagger P'.Xo
    ((P'.toPaddingData.padObj (obj i) ⊗ P'.toPaddingData.padObj (obj j)) ⊗
      (P'.toPaddingData.padObj (obj j) ⊗ P'.toPaddingData.padObj (obj i))) :=
  ((matePassage P' c mate_left mate_right i).cable (P'.toPaddingData.ordinaryPassage (c j))).cable
    ((matePassage P' c mate_left mate_right j).cable (P'.toPaddingData.ordinaryPassage (c i)))

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
