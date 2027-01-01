module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingLift
public import SymPlGH.Evaluation.Odd.Detectors.MateDuality
public import SymPlGH.Evaluation.Odd.Detectors.WordDensity
public import SymPlGH.Evaluation.Odd.Detectors.DensityGrading

/-!
# The padded densities of a lift under the ordinary vacuum (Lemma 15.16 at one letter, on the padded ordinary spaces)

Lemma 15.16 and its proof: a total-zero projection `P_B` (the vacuum projection when `B` is one letter); for `d` in
the vacuum range `P_0 D`, `R(d ⊗ p_t) = p_t ⊗ d`; (o) for `X` and `t_f`, unbent by the genuine mate, gives the density
law on the ordinary spaces of the padded passage; for an isometric inclusion `i` with projection `i i^*` read on the
corresponding coordinate ranges on both sides, each presentation is restricted by inserting `i` and then the adjoint
coordinate inclusion.

For the padded presentations `P'` of a probe power and the presentations of a lift restricted along a coordinate
isometry `u` (`PaddingPresentations.restrict`, `PaddingPresentations.lift`):

* `restrict_readSq_compress`, `restrict_readSq`: the restricted presentations read the compression
  `(ι ⊗ 1) F (1 ⊗ ι^*)` of a square as the compression along `u` of its reading; `readSq_comm`: the range
  projection `u^* u` commutes with the reading of a square that commutes with `ι^* ι`;
  `lift_ordinaryPassage_map`: so the ordinary passage of the lift through a word is the restriction along `u` of
  the ordinary passage of the power;
* `mateBend` (the bend of a map by a duality; the genuine mate is the bend of the adjoint, `mateMap_eq_mateBend`) and
  its naturality on both sides (`whiskerRight_mateBend`, `mateBend_whiskerLeft`): the genuine mate of a restricted
  passage is the restriction of the genuine mate (`mateMap_restrict`), and a self-adjoint map commuting with a
  passage commutes with its mate (`mateMap_comm`);
* `passCableMap` (the map of `Passage.cable`): the cable of restrictions is the restriction of the cable
  (`passCableMap_restrict`), and a map commuting with both factors commutes with the cable (`passCableMap_comm`);
* `restrict_transparent_of_readsOn`: a state read literally on the range of `V` passes literally through the
  restriction along `u` when `u` lies under `V`;
* `VacuumReads`: on the range of `V`, the cables of the ordinary passages of the power and of their genuine mates
  pass the bent densities `t_f ⊗ t̄_f` of the padded maps literally, in both orders (the vacuum flip at the bent
  carriers, `t̄_f` the conjugate state of `t_f`, `coordConjSwap`);
* `lift_densityPasses_of_vacuum`: for a lift whose coordinate range lies under `V`, the padded densities pass
  literally (`PaddedReading.DensityPasses`, the input of `anchorLaw_of_paddedDensity`).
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

/-! ### Cables of maps -/

section Cables

/-- **The map of the cable of two passages** (`Passage.cable`), for two maps of one passing object. -/
def passCableMap {B Z₁ Z₂ : C} (m₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (m₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B) :
    B ⊗ (Z₁ ⊗ Z₂) ⟶ (Z₁ ⊗ Z₂) ⊗ B :=
  (α_ B Z₁ Z₂).inv ≫ (m₁ ▷ Z₂) ≫ (α_ Z₁ B Z₂).hom ≫ (Z₁ ◁ m₂) ≫ (α_ Z₁ Z₂ B).inv

/-- **The cable of two restrictions is the restriction of the cable**, when the range projection commutes with the
second map. -/
theorem passCableMap_restrict {B Xo Z₁ Z₂ : C} (u : Xo ⟶ B) (uiso : u ≫ d.adjoint u = 𝟙 Xo)
    (m₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (m₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B)
    (c₂ : ((d.adjoint u ≫ u) ▷ Z₂) ≫ m₂ = m₂ ≫ (Z₂ ◁ (d.adjoint u ≫ u))) :
    passCableMap ((u ▷ Z₁) ≫ m₁ ≫ (Z₁ ◁ d.adjoint u)) ((u ▷ Z₂) ≫ m₂ ≫ (Z₂ ◁ d.adjoint u)) =
      (u ▷ (Z₁ ⊗ Z₂)) ≫ passCableMap m₁ m₂ ≫ ((Z₁ ⊗ Z₂) ◁ d.adjoint u) := by
  have ii : d.adjoint u ≫ u ≫ d.adjoint u = d.adjoint u := by
    rw [uiso, Category.comp_id]
  simp only [passCableMap]
  calc _ = 𝟙 _ ⊗≫ (u ▷ Z₁) ▷ Z₂ ⊗≫ m₁ ▷ Z₂ ⊗≫ Z₁ ◁ (((d.adjoint u ≫ u) ▷ Z₂) ≫ m₂) ⊗≫
        Z₁ ◁ Z₂ ◁ d.adjoint u ⊗≫ 𝟙 ((Z₁ ⊗ Z₂) ⊗ Xo) := by monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ Z₁) ▷ Z₂ ⊗≫ m₁ ▷ Z₂ ⊗≫ Z₁ ◁ m₂ ⊗≫
        Z₁ ◁ Z₂ ◁ (d.adjoint u ≫ u ≫ d.adjoint u) ⊗≫ 𝟙 ((Z₁ ⊗ Z₂) ⊗ Xo) := by
        rw [c₂]; monoidal
    _ = _ := by rw [ii]; monoidal

/-- A map of the passing object commuting with both maps commutes with their cable. -/
theorem passCableMap_comm {B Z₁ Z₂ : C} {m₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B} {m₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B} {g : B ⟶ B}
    (h₁ : (g ▷ Z₁) ≫ m₁ = m₁ ≫ (Z₁ ◁ g)) (h₂ : (g ▷ Z₂) ≫ m₂ = m₂ ≫ (Z₂ ◁ g)) :
    (g ▷ (Z₁ ⊗ Z₂)) ≫ passCableMap m₁ m₂ = passCableMap m₁ m₂ ≫ ((Z₁ ⊗ Z₂) ◁ g) := by
  simp only [passCableMap, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- **A state read literally on the range of `V` passes literally through the restriction along `u`**, `u` lying
under `V`. -/
theorem restrict_transparent_of_readsOn {B Xo Z : C} (u : Xo ⟶ B) (uiso : u ≫ d.adjoint u = 𝟙 Xo)
    (m : B ⊗ Z ⟶ Z ⊗ B) {V : B ⟶ B} (hu : u ≫ V = u) {δ : 𝟙_ C ⟶ Z} (h : ReadsOn m V δ δ) :
    (ρ_ Xo).inv ≫ Xo ◁ δ ≫ ((u ▷ Z) ≫ m ≫ (Z ◁ d.adjoint u)) = (λ_ Xo).inv ≫ δ ▷ Xo := by
  unfold ReadsOn at h
  have e1 : (ρ_ Xo).inv ≫ Xo ◁ δ ≫ (u ▷ Z) = u ≫ V ≫ (ρ_ B).inv ≫ B ◁ δ := by
    rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc, ← Category.assoc u V, hu]
  have e2 : u ≫ (λ_ B).inv ≫ δ ▷ B ≫ (Z ◁ d.adjoint u) = (λ_ Xo).inv ≫ δ ▷ Xo := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, uiso,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% e1, reassoc_of% h, ← Category.assoc u V, hu, e2]

end Cables

/-! ### The bend of a map by a duality -/

section Bend

variable {Z Zd : C} (η : 𝟙_ C ⟶ Zd ⊗ Z) (ε : Z ⊗ Zd ⟶ 𝟙_ C)

/-- **The bend of a map `Z ⊗ X → X' ⊗ Z` by a duality of `Z`**, a map `X ⊗ Zd → Zd ⊗ X'`. -/
def mateBend {X X' : C} (m : Z ⊗ X ⟶ X' ⊗ Z) : X ⊗ Zd ⟶ Zd ⊗ X' :=
  (λ_ _).inv ≫ (η ▷ (X ⊗ Zd)) ≫ (α_ _ _ _).hom ≫ Zd ◁ (α_ _ _ _).inv ≫ Zd ◁ (m ▷ Zd) ≫
    Zd ◁ (α_ _ _ _).hom ≫ Zd ◁ X' ◁ ε ≫ Zd ◁ (ρ_ X').hom

/-- The mate of a passage is the bending of the adjoint passage map. -/
theorem mateMap_eq_mateBend {X : C} (r : Passage d X Z) : mateMap η ε r = mateBend η ε (d.adjoint r.map) := rfl

/-- **The bend is natural at its input.** -/
theorem whiskerRight_mateBend {W X X' : C} (a : W ⟶ X) (m : Z ⊗ X ⟶ X' ⊗ Z) :
    (a ▷ Zd) ≫ mateBend η ε m = mateBend η ε ((Z ◁ a) ≫ m) := by
  unfold mateBend
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (a ▷ Zd) ≫ η ▷ (X ⊗ Zd)) ⊗≫ Zd ◁ (m ▷ Zd) ⊗≫ Zd ◁ X' ◁ ε ⊗≫
        𝟙 (Zd ⊗ X') := by monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ (W ⊗ Zd) ≫ (Zd ⊗ Z) ◁ (a ▷ Zd)) ⊗≫ Zd ◁ (m ▷ Zd) ⊗≫ Zd ◁ X' ◁ ε ⊗≫
        𝟙 (Zd ⊗ X') := by rw [whisker_exchange]
    _ = _ := by simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal

/-- **The bend is natural at its output.** -/
theorem mateBend_whiskerLeft {X X' W : C} (m : Z ⊗ X ⟶ X' ⊗ Z) (b : X' ⟶ W) :
    mateBend η ε m ≫ (Zd ◁ b) = mateBend η ε (m ≫ (b ▷ Z)) := by
  unfold mateBend
  calc _ = 𝟙 _ ⊗≫ η ▷ (X ⊗ Zd) ⊗≫ Zd ◁ (m ▷ Zd) ⊗≫ Zd ◁ (X' ◁ ε ≫ b ▷ 𝟙_ C) ⊗≫
        𝟙 (Zd ⊗ W) := by monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (X ⊗ Zd) ⊗≫ Zd ◁ (m ▷ Zd) ⊗≫ Zd ◁ (b ▷ (Z ⊗ Zd) ≫ W ◁ ε) ⊗≫
        𝟙 (Zd ⊗ W) := by rw [whisker_exchange]
    _ = _ := by simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal

/-- **The genuine mate of a restricted passage is the restriction of the genuine mate.** -/
theorem mateMap_restrict {X X' : C} (r : Passage d X' Z) (r' : Passage d X Z) (w : X ⟶ X')
    (h : r'.map = (w ▷ Z) ≫ r.map ≫ (Z ◁ d.adjoint w)) :
    mateMap η ε r' = (w ▷ Zd) ≫ mateMap η ε r ≫ (Zd ◁ d.adjoint w) := by
  have ha : d.adjoint r'.map = (Z ◁ w) ≫ d.adjoint r.map ≫ (d.adjoint w ▷ Z) := by
    rw [h, adjoint_comp', adjoint_comp', adjoint_whiskerLeft', adjoint_adjoint', adjoint_whiskerRight',
      Category.assoc]
  rw [mateMap_eq_mateBend, mateMap_eq_mateBend, ha, mateBend_whiskerLeft, whiskerRight_mateBend]

/-- **A self-adjoint map commuting with a passage commutes with its genuine mate.** -/
theorem mateMap_comm {X : C} (r : Passage d X Z) {Q : X ⟶ X} (hQ : d.adjoint Q = Q)
    (h : (Q ▷ Z) ≫ r.map = r.map ≫ (Z ◁ Q)) :
    (Q ▷ Zd) ≫ mateMap η ε r = mateMap η ε r ≫ (Zd ◁ Q) := by
  have ha : (Z ◁ Q) ≫ d.adjoint r.map = d.adjoint r.map ≫ (Q ▷ Z) := by
    have e := congrArg d.adjoint h
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', hQ] at e
    exact e.symm
  rw [mateMap_eq_mateBend, whiskerRight_mateBend, ha, mateBend_whiskerLeft]

end Bend

/-! ### Restricted presentations -/

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

section Restrict

variable {X X' : C} (P' : PaddingPresentations κ M H X') (ι : X ⟶ X') (iso : ι ≫ d.adjoint ι = 𝟙 X)
  {Xo : Coord} (u : Xo ⟶ P'.Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
  (hL : ∀ A, κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) =
    (P'.presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ (P'.presL A).inv)
  (hR : ∀ A, κ.map ((M ◁ (A ◁ (d.adjoint ι ≫ ι))) ▷ H) =
    (P'.presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ (P'.presR A).inv)

/-- **The restricted presentations read a compressed square as the compressed reading** (the padding of Lemma 15.16):
`(ι ⊗ 1) F (1 ⊗ ι^*)` is read as `(u ⊗ 1) [F] (1 ⊗ u^*)`, `[F]` the reading of `F` by the presentations of `X'`, for
every square `F`. -/
theorem restrict_readSq_compress {A B : C} (F' : X' ⊗ A ⟶ B ⊗ X') :
    (P'.restrict ι iso u uiso hL hR).toPaddingData.readSq ((ι ▷ A) ≫ F' ≫ (B ◁ d.adjoint ι)) =
      (u ▷ _) ≫ P'.toPaddingData.readSq F' ≫ (_ ◁ Coord.dagger.adjoint u) := by
  have hu : u ≫ Coord.dagger.adjoint u ≫ u = u := by rw [← Category.assoc, uiso, Category.id_comp]
  have hu' : (Coord.dagger.adjoint u ≫ u) ≫ Coord.dagger.adjoint u = Coord.dagger.adjoint u := by
    rw [Category.assoc, uiso, Category.comp_id]
  have e : (d.adjoint ι ▷ A) ≫ ((ι ▷ A) ≫ F' ≫ (B ◁ d.adjoint ι)) ≫ (B ◁ ι) =
      ((d.adjoint ι ≫ ι) ▷ A) ≫ F' ≫ (B ◁ (d.adjoint ι ≫ ι)) := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have key : κ.map ((M ◁ (d.adjoint ι ▷ A)) ▷ H) ≫
      κ.map ((M ◁ ((ι ▷ A) ≫ F' ≫ (B ◁ d.adjoint ι))) ▷ H) ≫ κ.map ((M ◁ (B ◁ ι)) ▷ H) =
      (P'.presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ (P'.presL A).inv ≫ κ.map ((M ◁ F') ▷ H) ≫
        (P'.presR B).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ (P'.presR B).inv := by
    rw [κ.map_pad_comp, κ.map_pad_comp, e, ← κ.map_pad_comp, ← κ.map_pad_comp, hL, hR]
    simp only [Category.assoc]
  change ((u ▷ _) ≫ (P'.presL A).inv ≫ κ.map ((M ◁ (d.adjoint ι ▷ A)) ▷ H)) ≫
      κ.map ((M ◁ ((ι ▷ A) ≫ F' ≫ (B ◁ d.adjoint ι))) ▷ H) ≫
      (κ.map ((M ◁ (B ◁ ι)) ▷ H) ≫ (P'.presR B).hom ≫ (_ ◁ Coord.dagger.adjoint u)) =
    (u ▷ _) ≫ ((P'.presL A).inv ≫ κ.map ((M ◁ F') ▷ H) ≫ (P'.presR B).hom) ≫ (_ ◁ Coord.dagger.adjoint u)
  simp only [Category.assoc]
  rw [reassoc_of% key]
  simp only [Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, hu, ← MonoidalCategory.whiskerLeft_comp, hu']

/-- **The ordinary reading of a restricted square is the restriction along `u` of the ordinary reading**
(`restrict_readSq_compress` at a square commuting with `ι^* ι`). -/
theorem restrict_readSq {A B : C} (F : X' ⊗ A ⟶ B ⊗ X')
    (_hF : ((d.adjoint ι ≫ ι) ▷ A) ≫ F = F ≫ (B ◁ (d.adjoint ι ≫ ι))) :
    (P'.restrict ι iso u uiso hL hR).toPaddingData.readSq ((ι ▷ A) ≫ F ≫ (B ◁ d.adjoint ι)) =
      (u ▷ _) ≫ P'.toPaddingData.readSq F ≫ (_ ◁ Coord.dagger.adjoint u) :=
  P'.restrict_readSq_compress ι iso u uiso hL hR F

include hL hR in
/-- **The range projection `u^* u` commutes with the reading of a square commuting with `ι^* ι`.** -/
theorem readSq_comm {A B : C} (F : X' ⊗ A ⟶ B ⊗ X')
    (hF : ((d.adjoint ι ≫ ι) ▷ A) ≫ F = F ≫ (B ◁ (d.adjoint ι ≫ ι))) :
    ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ P'.toPaddingData.readSq F =
      P'.toPaddingData.readSq F ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) := by
  have eL : ((Coord.dagger.adjoint u ≫ u) ▷ _) =
      (P'.presL A).inv ≫ κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) ≫ (P'.presL A).hom := by
    rw [hL A]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have eR : (_ ◁ (Coord.dagger.adjoint u ≫ u)) =
      (P'.presR B).inv ≫ κ.map ((M ◁ (B ◁ (d.adjoint ι ≫ ι))) ▷ H) ≫ (P'.presR B).hom := by
    rw [hR B]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change ((Coord.dagger.adjoint u ≫ u) ▷ κ.obj ((M ⊗ A) ⊗ H)) ≫
      ((P'.presL A).inv ≫ κ.map ((M ◁ F) ▷ H) ≫ (P'.presR B).hom) =
    ((P'.presL A).inv ≫ κ.map ((M ◁ F) ▷ H) ≫ (P'.presR B).hom) ≫
      (κ.obj ((M ⊗ B) ⊗ H) ◁ (Coord.dagger.adjoint u ≫ u))
  rw [eL, eR]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [κ.map_pad_comp_assoc, hF, ← κ.map_pad_comp_assoc]

end Restrict

/-! ### The ordinary passages of a lift -/

section Lift

variable {act : ActualClass d} {D : ChainData d act} {s : D.ProbeSide} (Pr : PaddingPresentations κ M H s.probe.obj)
  (X : TotalZeroLift s) {Xo : Coord} (u : Xo ⟶ (power s Pr X.n).Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
  (hL : ∀ A, κ.map ((M ◁ (X.proj ▷ A)) ▷ H) =
    ((power s Pr X.n).presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ ((power s Pr X.n).presL A).inv)
  (hR : ∀ A, κ.map ((M ◁ (A ◁ X.proj)) ▷ H) =
    ((power s Pr X.n).presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ ((power s Pr X.n).presR A).inv)

/-- The ordinary passage of the probe power through a word, `(power s Pr X.n)` reading the passage of `Pⁿ`. -/
abbrev powerOrdinary (n : ℕ) (T : List Bool) : Passage Coord.dagger (power s Pr n).Xo
    ((power s Pr n).toPaddingData.padObj (D.wordObj T)) :=
  (power s Pr n).toPaddingData.ordinaryPassage (s.powerThrough (D.cablePassage s.letterPassage T) n)

include hR in
/-- **The ordinary passage of a lift through a word is the restriction along `u` of the ordinary passage of the
power.** -/
theorem lift_ordinaryPassage_map (T : List Bool) :
    ((lift Pr X u uiso hL hR).toPaddingData.ordinaryPassage (X.wordPassage T)).map =
      (u ▷ _) ≫ (powerOrdinary Pr X.n T).map ≫ (_ ◁ Coord.dagger.adjoint u) := by
  have h := X.passes_word T
  change (lift Pr X u uiso hL hR).toPaddingData.readSq (X.wordPassage T).map = _
  rw [← X.through_word_map T h]
  exact restrict_readSq (power s Pr X.n) X.incl X.incl_iso u uiso hL hR _ h

include hL hR in
/-- The ordinary passage of the power through a word commutes with the range projection of the lift. -/
theorem powerOrdinary_comm (T : List Bool) :
    ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ (powerOrdinary Pr X.n T).map =
      (powerOrdinary Pr X.n T).map ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) :=
  readSq_comm (power s Pr X.n) X.incl u hL hR _ (X.passes_word T)

end Lift

end PaddingPresentations

/-! ### The vacuum reads of the bent densities -/

/-- **The conjugate state with exchanged legs**: `t̄(b, a) = conj (t(a, b))`, the conjugate of a state of `A ⊗ B` for
the standard duality, a state of `B ⊗ A`. -/
def coordConjSwap {A B : Coord} (t : 𝟙_ Coord ⟶ A ⊗ B) : 𝟙_ Coord ⟶ B ⊗ A :=
  Coord.ofMat (Matrix.of fun (p : B.ι × A.ι) (x : PUnit) => star (Coord.mat t (p.2, p.1) x))

/-- The conjugate swap of a nonzero state is nonzero. -/
theorem coordConjSwap_ne_zero {A B : Coord} {t : 𝟙_ Coord ⟶ A ⊗ B} (h : t ≠ 0) : coordConjSwap t ≠ 0 := by
  intro h0
  apply h
  ext ⟨a, b⟩ x
  have e := congrFun (congrFun (congrArg Coord.mat h0) (b, a)) x
  simpa [coordConjSwap] using e

/-- **The bent state `η (1 ⊗ f⁺)` of a padded map** for the standard duality of the padded carrier. -/
abbrev paddedBent {X : C} (Pd : PaddingData d X) {A B : C} (f : A ⟶ B) :
    𝟙_ Coord ⟶ Pd.padObj A ⊗ Pd.padObj B :=
  coordCup _ ≫ (Pd.padObj A ◁ Pd.padMap f)

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The vacuum reads of the bent densities** (Lemma 15.16, at the bent carriers of the padded passage): on the range
of `V`, for every map `f : obj i → obj j` of the class `S`, the cable of the genuine mate of the ordinary passage
through `obj i`, the ordinary passage through `obj j`, and the same in the exchanged order, passes the density
`t_f ⊗ t̄_f` of the bent state literally, and the cable in the other order passes `t̄_f ⊗ t_f`. -/
def VacuumReads {Y : C} (P' : PaddingPresentations κ M H Y) {ι : Type} {obj : ι → C}
    (c : ∀ i, Passage d Y (obj i)) (V : P'.Xo ⟶ P'.Xo) (S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop) : Prop :=
  ∀ (i j : ι) (f : obj i ⟶ obj j), S f →
    ReadsOn (passCableMap
        (passCableMap (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)))
          (P'.toPaddingData.ordinaryPassage (c j)).map)
        (passCableMap (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c j)))
          (P'.toPaddingData.ordinaryPassage (c i)).map)) V
      ((λ_ _).inv ≫ (paddedBent P'.toPaddingData f ⊗ₘ coordConjSwap (paddedBent P'.toPaddingData f)))
      ((λ_ _).inv ≫ (paddedBent P'.toPaddingData f ⊗ₘ coordConjSwap (paddedBent P'.toPaddingData f))) ∧
    ReadsOn (passCableMap
        (passCableMap (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c j)))
          (P'.toPaddingData.ordinaryPassage (c i)).map)
        (passCableMap (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)))
          (P'.toPaddingData.ordinaryPassage (c j)).map)) V
      ((λ_ _).inv ≫ (coordConjSwap (paddedBent P'.toPaddingData f) ⊗ₘ paddedBent P'.toPaddingData f))
      ((λ_ _).inv ≫ (coordConjSwap (paddedBent P'.toPaddingData f) ⊗ₘ paddedBent P'.toPaddingData f))

variable {act : ActualClass d} {D : ChainData d act} {s : D.ProbeSide} (Pr : PaddingPresentations κ M H s.probe.obj)
  (X : TotalZeroLift s) {Xo : Coord} (u : Xo ⟶ (power s Pr X.n).Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
  (hL : ∀ A, κ.map ((M ◁ (X.proj ▷ A)) ▷ H) =
    ((power s Pr X.n).presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ ((power s Pr X.n).presL A).inv)
  (hR : ∀ A, κ.map ((M ◁ (A ◁ X.proj)) ▷ H) =
    ((power s Pr X.n).presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ ((power s Pr X.n).presR A).inv)

include hR in
/-- The genuine mate of the ordinary passage of a lift is the restriction of that of the power. -/
theorem lift_ordinaryMate_map (T : List Bool) :
    (lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T) =
      (u ▷ _) ≫ mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) ≫ (_ ◁ Coord.dagger.adjoint u) :=
  mateMap_restrict (coordCup _) (coordCap _) _ _ u (lift_ordinaryPassage_map Pr X u uiso hL hR T)

include hL hR in
/-- The genuine mate of the ordinary passage of the power commutes with the range projection of the lift. -/
theorem powerMate_comm (T : List Bool) :
    ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) =
      mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) :=
  mateMap_comm (coordCup _) (coordCap _) _ (by simp) (powerOrdinary_comm Pr X u hL hR T)

include hR in
/-- **The bent cable of a lift is the restriction of the bent cable of the power.** -/
theorem lift_bentCable_map (T T' : List Bool) :
    passCableMap (passCableMap ((lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T))
        ((lift Pr X u uiso hL hR).toPaddingData.ordinaryPassage (X.wordPassage T')).map)
      (passCableMap ((lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T'))
        ((lift Pr X u uiso hL hR).toPaddingData.ordinaryPassage (X.wordPassage T)).map) =
    (u ▷ _) ≫ passCableMap
        (passCableMap (mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T)) (powerOrdinary Pr X.n T').map)
        (passCableMap (mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T')) (powerOrdinary Pr X.n T).map) ≫
      (_ ◁ Coord.dagger.adjoint u) := by
  rw [lift_ordinaryMate_map Pr X u uiso hL hR T, lift_ordinaryMate_map Pr X u uiso hL hR T',
    lift_ordinaryPassage_map Pr X u uiso hL hR T, lift_ordinaryPassage_map Pr X u uiso hL hR T']
  exact (congrArg₂ passCableMap (passCableMap_restrict u uiso _ _ (powerOrdinary_comm Pr X u hL hR T'))
    (passCableMap_restrict u uiso _ _ (powerOrdinary_comm Pr X u hL hR T))).trans
    (passCableMap_restrict u uiso _ _ (passCableMap_comm (powerMate_comm Pr X u hL hR T')
      (powerOrdinary_comm Pr X u hL hR T)))

include hR in
/-- **The padded densities of a lift under the ordinary vacuum pass literally** (Lemma 15.16, for a lift whose
coordinate range lies under the vacuum `V` of the power, on the ordinary spaces of the padded passage): from the
vacuum reads of the bent densities on the range of `V`, the padded densities of every map of a class `S` (the actual
maps, or any class of maps whose bent densities are read on the vacuum) pass the padded passages of the lift and their
genuine mates literally, with the conjugate state `t̄_f` and the cable of the exchanged carriers. -/
theorem lift_densityPasses_of_vacuum
    (mate_left : ∀ T, (lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T) ≫
      Coord.dagger.adjoint ((lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T)) = 𝟙 _)
    (mate_right : ∀ T, Coord.dagger.adjoint ((lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T)) ≫
      (lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T) = 𝟙 _)
    {V : (power s Pr X.n).Xo ⟶ (power s Pr X.n).Xo} (hu : u ≫ V = u)
    {S : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop}
    (hV : VacuumReads (power s Pr X.n) (fun T => s.powerThrough (D.cablePassage s.letterPassage T) X.n) V S) :
    ((lift Pr X u uiso hL hR).toPaddingData.toPaddedReading D.wordObj X.wordPassage).DensityPasses
      ((lift Pr X u uiso hL hR).toPaddingData.paddedDuality D.wordObj X.wordPassage mate_left mate_right) S := by
  intro T T' f hf
  set Pl := (lift Pr X u uiso hL hR).toPaddingData
  by_cases h0 : Pl.padMap f = 0
  · have hz : (Pl.paddedDuality D.wordObj X.wordPassage mate_left mate_right).cup T ≫
        (Pl.paddedDuality D.wordObj X.wordPassage mate_left mate_right).Zd T ◁
          (Pl.toPaddedReading D.wordObj X.wordPassage).pad f = 0 := by
      change coordCup _ ≫ _ ◁ Pl.padMap f = 0
      rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    refine ⟨𝟙_ Coord, Passage.throughUnit _, 𝟙 _, ?_, ?_, ?_⟩
    · intro h1
      have e := congrFun (congrFun (congrArg Coord.mat h1) PUnit.unit) PUnit.unit
      simp at e
    · unfold Passage.Transparent
      rw [hz]
      simp
    · unfold Passage.Transparent
      rw [hz]
      simp
  · have ht : paddedBent Pl f ≠ 0 := fun h => h0 (bend_eq_zero (coordCup _) (coordCap _) (coord_zig _) h)
    obtain ⟨h1, h2⟩ := hV T T' f hf
    refine ⟨_, (⟨Pl.ordinaryMate (X.wordPassage T'), mate_left T', mate_right T'⟩ :
      Passage Coord.dagger Pl.Xo _).cable (Pl.ordinaryPassage (X.wordPassage T)),
      coordConjSwap (paddedBent Pl f), coordConjSwap_ne_zero ht, ?_, ?_⟩
    · unfold Passage.Transparent
      change (ρ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ (paddedBent Pl f ⊗ₘ coordConjSwap (paddedBent Pl f))) ≫
        passCableMap (passCableMap (Pl.ordinaryMate (X.wordPassage T)) (Pl.ordinaryPassage (X.wordPassage T')).map)
          (passCableMap (Pl.ordinaryMate (X.wordPassage T')) (Pl.ordinaryPassage (X.wordPassage T)).map) = _
      rw [lift_bentCable_map Pr X u uiso hL hR T T']
      exact restrict_transparent_of_readsOn u uiso _ hu h1
    · unfold Passage.Transparent
      change (ρ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ (coordConjSwap (paddedBent Pl f) ⊗ₘ paddedBent Pl f)) ≫
        passCableMap (passCableMap (Pl.ordinaryMate (X.wordPassage T')) (Pl.ordinaryPassage (X.wordPassage T)).map)
          (passCableMap (Pl.ordinaryMate (X.wordPassage T)) (Pl.ordinaryPassage (X.wordPassage T')).map) = _
      rw [lift_bentCable_map Pr X u uiso hL hR T' T]
      exact restrict_transparent_of_readsOn u uiso _ hu h2

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
