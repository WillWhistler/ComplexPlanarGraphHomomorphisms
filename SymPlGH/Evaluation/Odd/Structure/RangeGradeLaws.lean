module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusTc
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusPull
public import SymPlGH.Evaluation.Odd.Fine.RangeKaroubi

/-!
# The grade laws of a range Frobenius algebra, through pull-backs, words, `Tc` and ranges (Lemma 15.17)

See Lemma 15.17.

`RangeFrobenius.GradeLaws B p σ w c`: maps `p a` supported on the range of `B` summing to its projection, an involution
`σ` of the labels, points `w a` of the range and nonzero scalars `c a`, such that the counit kills the products of
grades not adding to zero, the products of opposite grades lie on the line of `w a` (with `c a` the squared norm), and
`w a` is a two-sided unit on the grade `a`. The laws pass

* to the pull-back along an isometry (`GradeLaws.pull`: `V p Vᴴ`, `w Vᴴ`);
* to the words over an alphabet (`GradeLaws.toAWords`);
* to `Tc`, for maps natural for every detector (`GradeLaws.toTc`);
* to the dagger Karoubi envelope on a range (`GradeLaws.toKaroubi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair RangeMaps

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- An additive map of groups preserves finite sums. -/
theorem map_finsum_of_add {α β : Type*} [AddCommGroup α] [AddCommGroup β] (F : α → β)
    (hadd : ∀ x y, F (x + y) = F x + F y) {ι : Type*} (s : Finset ι) (g : ι → α) :
    F (∑ i ∈ s, g i) = ∑ i ∈ s, F (g i) :=
  map_sum (AddMonoidHom.mk' F hadd) g s

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

/-- **The grade laws of a range Frobenius algebra** (Lemma 15.17): grade maps supported on the range summing to its
projection, an involution of the labels, points of the range and nonzero scalars, with the counit killing the
products of grades not adding to zero, the products of opposite grades on the line of the point of the grade, and the
point a two-sided unit on the grade. -/
structure GradeLaws {H : C} (B : RangeFrobenius D H) {Γ : Type} [Fintype Γ] (p : Γ → (H ⟶ H)) (σ : Γ → Γ)
    (w : Γ → (𝟙_ C ⟶ H)) (c : Γ → ℂ) : Prop where
  hp : ∀ a, B.e ≫ p a ≫ B.e = p a
  hw : ∀ a, w a ≫ B.e = w a
  hc : ∀ a, c a ≠ 0
  hsum : ∑ a, p a = B.e
  hσ : ∀ a, σ (σ a) = a
  hzero : ∀ a b, b ≠ σ a → (p a ⊗ₘ p b) ≫ B.mul ≫ D.adjoint B.unit = 0
  hlineL : ∀ a, (p a ⊗ₘ p (σ a)) ≫ B.mul ≫ D.adjoint (w a) ≫ w a = c a • ((p a ⊗ₘ p (σ a)) ≫ B.mul)
  hlineR : ∀ a, (p (σ a) ⊗ₘ p a) ≫ B.mul ≫ D.adjoint (w a) ≫ w a = c a • ((p (σ a) ⊗ₘ p a) ≫ B.mul)
  hunitL : ∀ a, p a ≫ (λ_ H).inv ≫ (w a ▷ H) ≫ B.mul = p a
  hunitR : ∀ a, p a ≫ (ρ_ H).inv ≫ (H ◁ w a) ≫ B.mul = p a

section Basic

variable {H : C} {B : RangeFrobenius D H} {Γ : Type} [Fintype Γ] {p : Γ → (H ⟶ H)} {σ : Γ → Γ}
  {w : Γ → (𝟙_ C ⟶ H)} {c : Γ → ℂ}

/-- Each grade projection absorbs the unit projection on the left. -/
theorem GradeLaws.e_comp (G : B.GradeLaws p σ w c) (a : Γ) : B.e ≫ p a = p a := by
  conv_lhs => rw [← G.hp a]
  rw [← Category.assoc, B.e_idem, G.hp a]

/-- Each grade projection absorbs the unit projection on the right. -/
theorem GradeLaws.comp_e (G : B.GradeLaws p σ w c) (a : Γ) : p a ≫ B.e = p a := by
  conv_lhs => rw [← G.hp a]
  simp only [Category.assoc, B.e_idem]
  exact G.hp a

end Basic

/-! ### Pull-backs along an isometry -/

section Pull

variable {H K : C} {B : RangeFrobenius D H} (V : K ⟶ H)
  (h1 : B.e ≫ D.adjoint V ≫ V = B.e) (h2 : D.adjoint V ≫ V ≫ B.e = B.e)
  {Γ : Type} [Fintype Γ] {p : Γ → (H ⟶ H)} {σ : Γ → Γ} {w : Γ → (𝟙_ C ⟶ H)} {c : Γ → ℂ}

include h1 h2 in
/-- **The grade laws pass to the pull-back along an isometry**, with the grade maps `V p Vᴴ` and the points `w Vᴴ`. -/
theorem GradeLaws.pull (G : B.GradeLaws p σ w c) :
    (B.pull V h1 h2).GradeLaws (fun a => V ≫ p a ≫ D.adjoint V) σ (fun a => w a ≫ D.adjoint V) c := by
  have pV : ∀ a, p a ≫ D.adjoint V ≫ V = p a := fun a => by
    conv_lhs => rw [← G.comp_e a]
    rw [Category.assoc, h1, G.comp_e a]
  have wV : ∀ a, w a ≫ D.adjoint V ≫ V = w a := fun a => by
    conv_lhs => rw [← G.hw a]
    rw [Category.assoc, h1, G.hw a]
  have hT : ∀ a b, ((V ≫ p a ≫ D.adjoint V) ⊗ₘ (V ≫ p b ≫ D.adjoint V)) ≫ (V ⊗ₘ V) =
      (V ⊗ₘ V) ≫ (p a ⊗ₘ p b) := fun a b => by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.assoc, pV]
  have hu : D.adjoint V ≫ V ≫ D.adjoint B.unit = D.adjoint B.unit := by
    have e := congrArg D.adjoint (B.unit_pullProj V h1)
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, Category.assoc] at e
    exact e
  refine ⟨fun a => ?_, fun a => ?_, G.hc, ?_, G.hσ, fun a b hb => ?_, fun a => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_⟩
  · rw [pull_e]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% (pV a), reassoc_of% (G.hp a)]
  · rw [pull_e]
    simp only [Category.assoc]
    rw [reassoc_of% (wV a), reassoc_of% (G.hw a)]
  · rw [pull_e, ← G.hsum, Preadditive.sum_comp, Preadditive.comp_sum]
  · rw [pull_mul, pull_unit, D.adjoint_comp, D.adjoint_adjoint]
    simp only [Category.assoc]
    rw [reassoc_of% (hT a b), hu, G.hzero a b hb, Limits.comp_zero]
  · rw [pull_mul, D.adjoint_comp, D.adjoint_adjoint]
    simp only [Category.assoc]
    rw [reassoc_of% (hT a (σ a)), reassoc_of% (B.mul_pullProj V h1), reassoc_of% (G.hlineL a)]
    simp only [Linear.smul_comp, Linear.comp_smul]
    rw [reassoc_of% (hT a (σ a))]
    simp only [Category.assoc]
  · rw [pull_mul, D.adjoint_comp, D.adjoint_adjoint]
    simp only [Category.assoc]
    rw [reassoc_of% (hT (σ a) a), reassoc_of% (B.mul_pullProj V h1), reassoc_of% (G.hlineR a)]
    simp only [Linear.smul_comp, Linear.comp_smul]
    rw [reassoc_of% (hT (σ a) a)]
    simp only [Category.assoc]
  · have hL : (λ_ K).inv ≫ ((w a ≫ D.adjoint V) ▷ K) ≫ (V ⊗ₘ V) = V ≫ (λ_ H).inv ≫ (w a ▷ H) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, wV a, Category.id_comp,
        MonoidalCategory.tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]
    rw [pull_mul]
    simp only [Category.assoc]
    rw [reassoc_of% hL, reassoc_of% (pV a), reassoc_of% (G.hunitL a)]
  · have hR : (ρ_ K).inv ≫ (K ◁ (w a ≫ D.adjoint V)) ≫ (V ⊗ₘ V) = V ≫ (ρ_ H).inv ≫ (H ◁ w a) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, wV a, Category.id_comp,
        MonoidalCategory.tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
    rw [pull_mul]
    simp only [Category.assoc]
    rw [reassoc_of% hR, reassoc_of% (pV a), reassoc_of% (G.hunitR a)]

end Pull

/-! ### Words over an alphabet -/

section Words

variable {L : Type} {f : L → C} (U : Detectors.Alpha.AWords f) {B : RangeFrobenius D (Detectors.Alpha.aread f U)}
  {Γ : Type} [Fintype Γ] {p : Γ → (Detectors.Alpha.aread f U ⟶ Detectors.Alpha.aread f U)} {σ : Γ → Γ}
  {w : Γ → (𝟙_ C ⟶ Detectors.Alpha.aread f U)} {c : Γ → ℂ}

/-- The underlying map of a finite sum of maps of words is the sum of the underlying maps. -/
theorem awords_hom_sum {X Y : Detectors.Alpha.AWords f} {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y)) :
    (∑ i ∈ s, g i).hom = ∑ i ∈ s, (g i).hom :=
  map_finsum_of_add (fun h : X ⟶ Y => h.hom) (fun _ _ => rfl) s g

/-- **The grade laws pass to the words over an alphabet.** -/
theorem GradeLaws.toAWords (G : B.GradeLaws p σ w c) :
    (toAWords U B).GradeLaws (fun a => InducedCategory.homMk (p a)) σ
      (fun a => (InducedCategory.homMk (w a) : 𝟙_ (Detectors.Alpha.AWords f) ⟶ U)) c := by
  refine ⟨fun a => InducedCategory.hom_ext (G.hp a), fun a => InducedCategory.hom_ext (G.hw a), G.hc, ?_, G.hσ,
    fun a b hb => InducedCategory.hom_ext (G.hzero a b hb), fun a => InducedCategory.hom_ext (G.hlineL a),
    fun a => InducedCategory.hom_ext (G.hlineR a), fun a => InducedCategory.hom_ext (G.hunitL a),
    fun a => InducedCategory.hom_ext (G.hunitR a)⟩
  apply InducedCategory.hom_ext
  rw [awords_hom_sum]
  exact G.hsum

end Words

/-! ### `Tc` -/

section Tc

variable {Ξ : Type} {Xs : Ξ → DetectorPassage D} {gens : Set (NaturalCat Xs)} {T : NaturalComponent Xs gens}
  {B : RangeFrobenius D T.obj.obj} (he : ∀ x, (Xs x).Natural B.e) (hm : ∀ x, (Xs x).Natural B.mul)
  (hu : ∀ x, (Xs x).Natural B.unit)
  {Γ : Type} [Fintype Γ] {p : Γ → (T.obj.obj ⟶ T.obj.obj)} {σ : Γ → Γ} {w : Γ → (𝟙_ C ⟶ T.obj.obj)} {c : Γ → ℂ}
  (hpn : ∀ a x, (Xs x).Natural (p a)) (hwn : ∀ a x, (Xs x).Natural (w a))

/-- The underlying map of a finite sum of maps in `Tc` is the sum of the underlying maps. -/
theorem tc_hom_sum {X Y : NaturalComponent Xs gens} {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y)) :
    (∑ i ∈ s, g i).hom.hom = ∑ i ∈ s, (g i).hom.hom :=
  map_finsum_of_add (fun h : X ⟶ Y => h.hom.hom) (fun _ _ => rfl) s g

/-- The grade map of `Tc` from a grade map natural for every detector. -/
def tcGradeMap (a : Γ) : T ⟶ T := ObjectProperty.homMk ⟨p a, hpn a⟩

/-- The grade point of `Tc` from a point natural for every detector. -/
def tcGradePoint (a : Γ) : 𝟙_ (NaturalComponent Xs gens) ⟶ T :=
  ObjectProperty.homMk (X := 𝟙_ _) ⟨w a, hwn a⟩

include he hm hu in
/-- **The grade laws pass to `Tc`** for grade maps and points natural for every detector. -/
theorem GradeLaws.toTc (G : B.GradeLaws p σ w c) :
    (B.toTc he hm hu).GradeLaws (tcGradeMap hpn) σ (tcGradePoint hwn) c := by
  refine ⟨fun a => ?_, fun a => ?_, G.hc, ?_, G.hσ, fun a b hb => ?_, fun a => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_⟩
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hp a))
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hw a))
  · apply (tcObj Xs gens).ι.map_injective
    apply WideSubcategory.hom_ext
    change (∑ a, tcGradeMap hpn a).hom.hom = B.e
    rw [tc_hom_sum]
    exact G.hsum
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hzero a b hb))
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hlineL a))
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hlineR a))
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hunitL a))
  · exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (G.hunitR a))

end Tc

/-! ### The dagger Karoubi envelope on a range -/

section Karoubi

variable {X : DaggerKaroubi D.toComplexDagger} {B : RangeFrobenius D X.obj.X} (hpe : X.obj.p ≫ B.e = B.e)
  {Γ : Type} [Fintype Γ] {p : Γ → (X.obj.X ⟶ X.obj.X)} {σ : Γ → Γ} {w : Γ → (𝟙_ C ⟶ X.obj.X)} {c : Γ → ℂ}

/-- The underlying map of a finite sum of maps of ranges is the sum of the underlying maps. -/
theorem karoubi_und_sum {Y Y' : DaggerKaroubi D.toComplexDagger} {ι : Type*} (s : Finset ι) (g : ι → (Y ⟶ Y')) :
    DaggerKaroubi.underlying D.toComplexDagger (∑ i ∈ s, g i) =
      ∑ i ∈ s, DaggerKaroubi.underlying D.toComplexDagger (g i) :=
  map_finsum_of_add (fun h : Y ⟶ Y' => DaggerKaroubi.underlying D.toComplexDagger h) (fun _ _ => rfl) s g

include hpe in
/-- Each grade projection is supported on the range object. -/
theorem GradeLaws.karoubi_supp (G : B.GradeLaws p σ w c) (a : Γ) : X.obj.p ≫ p a ≫ X.obj.p = p a := by
  conv_lhs => rw [← G.hp a]
  simp only [Category.assoc, B.e_karoubiProj hpe, reassoc_of% hpe]
  exact G.hp a

include hpe in
/-- Each grade point lands in the range object. -/
theorem GradeLaws.karoubi_point_supp (G : B.GradeLaws p σ w c) (a : Γ) :
    𝟙 (𝟙_ C) ≫ w a ≫ X.obj.p = w a := by
  conv_lhs => rw [← G.hw a]
  rw [Category.id_comp, Category.assoc, B.e_karoubiProj hpe, G.hw a]

/-- The grade map of the range from a grade map supported on it. -/
def karoubiGradeMap (G : B.GradeLaws p σ w c) (a : Γ) : X ⟶ X := rangeHom (p a) (G.karoubi_supp hpe a)

/-- The grade point of the range from a point of it. -/
def karoubiGradePoint (G : B.GradeLaws p σ w c) (a : Γ) : 𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ X :=
  rangeHom (A := 𝟙_ _) (w a) (G.karoubi_point_supp hpe a)

/-- **The grade laws pass to the dagger Karoubi envelope on a range** containing the range of the algebra. -/
theorem GradeLaws.toKaroubi (G : B.GradeLaws p σ w c) :
    (B.toKaroubi hpe).GradeLaws (karoubiGradeMap hpe G) σ (karoubiGradePoint hpe G) c := by
  have pX : ∀ a, X.obj.p ≫ p a = p a := fun a => by
    conv_lhs => rw [← G.e_comp a]
    rw [reassoc_of% hpe, G.e_comp a]
  have Xp : ∀ a, p a ≫ X.obj.p = p a := fun a => by
    conv_lhs => rw [← G.comp_e a]
    rw [Category.assoc, B.e_karoubiProj hpe, G.comp_e a]
  have wX : ∀ a, w a ≫ X.obj.p = w a := fun a => by
    conv_lhs => rw [← G.hw a]
    rw [Category.assoc, B.e_karoubiProj hpe, G.hw a]
  refine ⟨fun a => ?_, fun a => ?_, G.hc, ?_, G.hσ, fun a b hb => ?_, fun a => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_⟩
  · exact DaggerKaroubi.underlying_injective D.toComplexDagger (G.hp a)
  · exact DaggerKaroubi.underlying_injective D.toComplexDagger (G.hw a)
  · apply DaggerKaroubi.underlying_injective D.toComplexDagger
    rw [karoubi_und_sum]
    exact G.hsum
  · exact DaggerKaroubi.underlying_injective D.toComplexDagger (G.hzero a b hb)
  · exact DaggerKaroubi.underlying_injective D.toComplexDagger (G.hlineL a)
  · exact DaggerKaroubi.underlying_injective D.toComplexDagger (G.hlineR a)
  · apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change p a ≫ (X.obj.p ≫ (λ_ X.obj.X).inv) ≫ (w a ⊗ₘ X.obj.p) ≫ B.mul = p a
    rw [tensor_proj_right _ (B.karoubiProj_whiskerLeft_mul hpe)]
    simp only [Category.assoc]
    rw [reassoc_of% (Xp a)]
    exact G.hunitL a
  · apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change p a ≫ (X.obj.p ≫ (ρ_ X.obj.X).inv) ≫ (X.obj.p ⊗ₘ w a) ≫ B.mul = p a
    rw [tensor_proj_left _ (B.karoubiProj_whiskerRight_mul hpe)]
    simp only [Category.assoc]
    rw [reassoc_of% (Xp a)]
    exact G.hunitR a

end Karoubi

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
