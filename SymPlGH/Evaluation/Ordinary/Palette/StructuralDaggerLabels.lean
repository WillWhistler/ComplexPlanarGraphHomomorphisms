module

public import SymPlGH.Literature.CompactOpeningEvenUnitaryRows
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Literature.CompactOpeningDaggerStructure
public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed
public import SymPlGH.Evaluation.Symmetric.PositiveLabels
public import SymPlGH.Evaluation.Ordinary.Palette.StandardDecomposition

/-!
# The labels of the structural second opening with the dagger of unitary coordinates

Lemma 17.16 (`V` decomposes in the pointed category `D'`, whose unit is simple, into invertible simples `L_a`
with multiplicity spaces `M_a`, with unitary standard pairings of `L_a` with `L_(a^(-1))`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.CompactOpening.GradeProjectors SymPlGH.Evaluation.Symmetric
open SymPlGH.NeutralReconstruction SymPlGH.ComplexDagger
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (S : SymmetryInput G T monodromy) (d : MonoidalDagger C)

attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

local notation "J" => GradeProjectors.evenCenter G T
local notation "IN" => centralImage (GradeProjectors.evenCenter G T)
local notation "O" => Opened (centralImage (GradeProjectors.evenCenter G T)) S.fib

variable [S.fib.Faithful] {m : G.Even T → ℕ} (B : ∀ X, Module.Basis (Fin (m X)) ℂ (S.fib.obj X))
  (fibreAdjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y),
    physicalMapRead S.fib (B Y) (B X) ((G.evenDagger T d).adjoint f) = (physicalMapRead S.fib (B X) (B Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix S.fib B X Y)ᴴ * tensoratorMatrix S.fib B X Y = 1)
  (fibreUnit : ∀ v : S.fib.obj (𝟙_ (G.Even T)), (η S.fib v : ℂ) =
    star ((B (𝟙_ (G.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ (B (𝟙_ (G.Even T))).equivFun v)
  (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)

/-- The monoidal structure on `O`. -/
local instance structuralOpenedMonoidal : MonoidalCategory O := monoidalOpened J S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance structuralOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive J S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance structuralOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear J S.fib
/-- The monoidal structure on `Karoubi O`. -/
local instance structuralKaroubiMonoidal : MonoidalCategory (Karoubi O) := IdempotentCompletion.monoidal
/-- `Karoubi O` is a `ℂ`-linear category. -/
local instance structuralKaroubiLinear : Linear ℂ (Karoubi O) := karoubiLinear ℂ
/-- The tensor product on `Karoubi O` is additive in each variable. -/
local instance structuralKaroubiMonoidalPreadditive : MonoidalPreadditive (Karoubi O) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi O` is `ℂ`-linear in each variable. -/
local instance structuralKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi O) := karoubi_monoidal_linear

/-- **The dagger of the structural second opening** from the unitary coordinates of the even fibre. -/
def structuralOpenedDagger : MonoidalDagger O :=
  daggerMonoidalOpened (GradeProjectors.evenDaggerFibre G T d S.fib B fibreAdjoint fibreTensor fibreUnit)
    (fullSubcategoryCenter_passageUnitary (G.evenProperty T) d (fun X Y => unitaryBraiding X.obj Y))

/-! ## Positivity on projection objects -/

section Positive

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] (dQ : ComplexDagger Q)

/-- `Karoubi Q` is a `ℂ`-linear category. -/
local instance karoubiPositiveLinear : Linear ℂ (Karoubi Q) := karoubiLinear ℂ

/-- **The square of an arrow out of a scalar-simple projection object is a nonnegative scalar**, read by a row
state on the underlying object. -/
theorem projection_positive {X W : DaggerKaroubi dQ} (hX : ScalarSimple X) (ρ : dQ.RowState X.obj.X)
    (u : X ⟶ W) : ∃ r : ℝ, 0 ≤ r ∧ u ≫ (DaggerKaroubi.dagger dQ).adjoint u = (r : ℂ) • 𝟙 X := by
  obtain ⟨c, hc⟩ := hX.scalar (u ≫ (DaggerKaroubi.dagger dQ).adjoint u)
  have hu : DaggerKaroubi.underlying dQ u ≫ dQ.adjoint (DaggerKaroubi.underlying dQ u) = c • X.obj.p :=
    congrArg (DaggerKaroubi.underlying dQ) hc
  have hp : X.obj.p ≫ dQ.adjoint X.obj.p = X.obj.p := by rw [show dQ.adjoint X.obj.p = X.obj.p from X.property,
    X.obj.idem]
  have hreal : ∀ {Y : Q} (f : X.obj.X ⟶ Y), (ρ.functional (f ≫ dQ.adjoint f)).im = 0 := by
    intro Y f
    have h := ρ.hermitian (f ≫ dQ.adjoint f)
    rw [dQ.adjoint_comp, dQ.adjoint_adjoint] at h
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hpos : 0 < (ρ.functional X.obj.p).re := by
    have h0 := ρ.positive _ X.obj.p
    rw [hp] at h0
    refine lt_of_le_of_ne h0 fun h => hX.id_ne_zero ?_
    apply DaggerKaroubi.underlying_injective dQ
    have hz : ρ.functional (X.obj.p ≫ dQ.adjoint X.obj.p) = 0 := by
      rw [hp]
      apply Complex.ext
      · exact h.symm
      · have := hreal X.obj.p
        rw [hp] at this
        exact this
    exact ρ.faithful _ X.obj.p hz
  have hval : ρ.functional (DaggerKaroubi.underlying dQ u ≫ dQ.adjoint (DaggerKaroubi.underlying dQ u)) =
      c * ρ.functional X.obj.p := by
    rw [hu, map_smul, smul_eq_mul]
  have hcre : c.im = 0 := by
    have h1 := hreal (DaggerKaroubi.underlying dQ u)
    rw [hval, Complex.mul_im, (show (ρ.functional X.obj.p).im = 0 by
      have := hreal X.obj.p; rwa [hp] at this), mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hpos.ne'
  have hc0 : 0 ≤ c.re := by
    have h1 := ρ.positive _ (DaggerKaroubi.underlying dQ u)
    rw [hval, Complex.mul_re, hcre, zero_mul, sub_zero] at h1
    exact nonneg_of_mul_nonneg_left h1 hpos
  refine ⟨c.re, hc0, ?_⟩
  rw [hc]
  congr 1
  exact Complex.ext rfl (by simpa using hcre)

/-- **An arrow out of a projection object whose square vanishes is zero**, a row state on the underlying object
being faithful. -/
theorem projection_definite {X W : DaggerKaroubi dQ} (ρ : dQ.RowState X.obj.X) (u : X ⟶ W)
    (h : u ≫ (DaggerKaroubi.dagger dQ).adjoint u = 0) : u = 0 := by
  apply DaggerKaroubi.underlying_injective dQ
  apply ρ.faithful _ (DaggerKaroubi.underlying dQ u)
  have := congrArg (DaggerKaroubi.underlying dQ) h
  change DaggerKaroubi.underlying dQ u ≫ dQ.adjoint (DaggerKaroubi.underlying dQ u) = 0 at this
  rw [this, map_zero]

end Positive

/-! ## The labels of the structural second opening as projection objects -/

section Labels

variable (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)


include sourceRows finite unit sourceBounds sq in
/-- Every label of the completed second opening is isomorphic to a projection object on the same object. -/
theorem exists_labelCut (a : InvertibleLabel (Karoubi O)) :
    ∃ cut : Karoubi O, cut.X = a.obj.X ∧
      (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding).adjoint cut.p = cut.p ∧
        Nonempty (a.obj ≅ cut) :=
  evenOpenedKaroubi_exists_sameProjection G T d S.fib B fibreAdjoint fibreTensor fibreUnit sourceRows finite unit
    unitaryBraiding sourceBounds sq a.obj

/-- **The projection representative of a label.** -/
def labelCut (a : InvertibleLabel (Karoubi O)) : Karoubi O :=
  (exists_labelCut S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
    a).choose

/-- **The label as a projection object.** -/
def labelObj (a : InvertibleLabel (Karoubi O)) :
    DaggerKaroubi (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding).toComplexDagger :=
  ⟨labelCut S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq a,
    (exists_labelCut S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
      a).choose_spec.2.1⟩

/-- The label is isomorphic to its projection representative. -/
def labelIso (a : InvertibleLabel (Karoubi O)) :
    a.obj ≅
      labelCut S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq a :=
  Classical.choice (exists_labelCut S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq a).choose_spec.2.2

/-- **The row state of the structural second opening** at an object (the positive normalized expectation). -/
abbrev structuralRow (X : O) :
    (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding).toComplexDagger.RowState X :=
  evenOpenedRowStateOfUnitaryCoordinates G T d S.fib B fibreAdjoint fibreTensor fibreUnit sourceRows finite unit X

end Labels

section Simple

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q]

/-- Scalar simplicity passes along isomorphisms. -/
theorem scalarSimple_of_iso {X Y : Q} (e : X ≅ Y) (h : ScalarSimple X) : ScalarSimple Y where
  id_ne_zero z := h.id_ne_zero (by rw [← e.hom_inv_id, ← Category.id_comp e.inv, z, Limits.zero_comp,
    Limits.comp_zero])
  scalar f := by
    obtain ⟨c, hc⟩ := h.scalar (e.hom ≫ f ≫ e.inv)
    refine ⟨c, ?_⟩
    calc f = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by simp
      _ = c • 𝟙 Y := by rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]

/-- A projection object is scalar simple when its idempotent is. -/
theorem scalarSimple_fullSubcategory {P : ObjectProperty Q} {X : P.FullSubcategory} (h : ScalarSimple X.obj) :
    ScalarSimple X where
  id_ne_zero z := h.id_ne_zero (congrArg InducedCategory.Hom.hom z)
  scalar f := by
    obtain ⟨c, hc⟩ := h.scalar f.hom
    exact ⟨c, ObjectProperty.hom_ext _ (hc.trans rfl)⟩

end Simple

section PositiveLabelsSection

variable (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)

/-- **The labels as projection objects are scalar simple.** -/
theorem labelObj_scalarSimple (a : InvertibleLabel (Karoubi O)) :
    ScalarSimple (labelObj S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds
      sq a) :=
  scalarSimple_fullSubcategory (scalarSimple_of_iso
    (labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq a)
    (InvertibleLabel.scalarSimple_of_tensorInverse a.inverse (openedKaroubiUnit_scalarSimple J S.fib)))

/-- The arrows out of a projection object embed linearly into the arrows of the opening. -/
def underlyingLinear {X Y : DaggerKaroubi
    (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding).toComplexDagger} :
    (X ⟶ Y) →ₗ[ℂ] (X.obj.X ⟶ Y.obj.X) where
  toFun f := f.hom.f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The labels of the structural second opening, as projection objects, are positive labels** (Lemma 17.16):
scalar simple, without arrows between distinct labels, with nonnegative definite squares read by the
row states of the opening, finite-dimensional Hom spaces, and finite resolutions of every projection object. -/
def structuralPositiveLabels (hS : StructuralPointedPalette S) :
    PositiveLabels (DaggerKaroubi.monoidalDagger
      (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding))
      (InvertibleLabel (Karoubi O)) where
  obj := labelObj S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
  scalar a := (labelObj_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq a).scalar
  off {a b} hab f := by
    by_contra hf
    have ha := labelObj_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
      sourceBounds sq a
    have hb := labelObj_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
      sourceBounds sq b
    obtain ⟨r, hr0, hr⟩ := projection_positive _ ha (structuralRow S d B fibreAdjoint fibreTensor fibreUnit
      unitaryBraiding sourceRows finite unit _) f
    have hr' : r ≠ 0 := fun h0 => hf (projection_definite _ (structuralRow S d B fibreAdjoint fibreTensor fibreUnit
      unitaryBraiding sourceRows finite unit _) f (by rw [hr, h0, Complex.ofReal_zero, zero_smul]))
    set s : ℂ := (((Real.sqrt r)⁻¹ : ℝ) : ℂ)
    have hs : s * star s * (r : ℂ) = 1 := by
      have hsr : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hr0, inv_mul_cancel₀ hr']
      simp only [s, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast hsr
    have hg : (s • f) ≫ (DaggerKaroubi.dagger _).adjoint (s • f) = 𝟙 _ := by
      rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hr, smul_smul, smul_smul]
      change (s * star s * (r : ℂ)) • 𝟙 _ = 𝟙 _
      rw [hs, one_smul]
    have e := ha.isoOfRetract hb (s • f) ((DaggerKaroubi.dagger _).adjoint (s • f)) hg
    exact hab (InvertibleLabel.eq_iff_iso.mpr ⟨labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding
      sourceRows finite unit sourceBounds sq a ≪≫ (ObjectProperty.ι _).mapIso e ≪≫
      (labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
        b).symm⟩)
  id_ne a := (labelObj_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq a).id_ne_zero
  positive a W u := projection_positive _ (labelObj_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit
    unitaryBraiding sourceRows finite unit sourceBounds sq a) (structuralRow S d B fibreAdjoint fibreTensor fibreUnit
      unitaryBraiding sourceRows finite unit _) u
  definite a W u h := projection_definite _ (structuralRow S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding
    sourceRows finite unit _) u h
  finite a W := by
    let : RigidCategory C := BraidedCategory.rigidCategoryOfLeftRigidCategory
    have hO : FiniteDimensional ℂ ((labelObj S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite
        unit sourceBounds sq a).obj.X ⟶ W.obj.X) :=
      finiteDimensional_evenOpened_hom G T S.fib sq (fun A => Module.Finite.of_basis (B A)) _ _
    exact Module.Finite.of_injective (underlyingLinear S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding)
      (fun f g h => ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ h))
  resolution W := by
    obtain ⟨n, j, p, e, total⟩ := (hS.2.2.2.2.2 W.obj).of_label_iso id (fun a =>
      (Iso.refl _ : (IdempotentCompletion.liftFunctor (𝟭 O)).obj a.obj ≅ a.obj) ≪≫
        labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq a)
    refine ⟨n, j, fun i => ObjectProperty.homMk (p i), fun i => ObjectProperty.homMk (e i), ?_⟩
    apply (ObjectProperty.ι _).map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    exact total

end PositiveLabelsSection

end SymPlGH.Evaluation.Ordinary.Palette
