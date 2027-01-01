module

public import SymPlGH.Evaluation.Ordinary.Palette.StructuralDaggerLabels
public import SymPlGH.Decision.Spaces.Fibres.RangesBraided

/-!
# The structural strand decomposes with unitary cups

Lemma 17.16 (`V` decomposes in the pointed category `D'`, whose unit is simple, into invertible simples `L_a`
with multiplicity spaces `M_a`, with unitary standard pairings of `L_a` with `L_(a^(-1))`, so the native cup
pairs orthonormal isometries with orthonormal dual isometries, with weight one for every copy).

The labels of the completed structural second opening, taken as projection objects for the dagger of the unitary
coordinates (`structuralPositiveLabels`), carry unitary cups: the tensor inverse of a label gives an isomorphism from
the unit onto `L_a ⊗ L_(a⁻¹)`, and positivity on the scalar-simple unit normalizes it to a unitary
(`exists_unitary_of_iso`). With the vanishing of arrows from the unit into `L_a ⊗ L_b` for `b ≠ a⁻¹` these are
labels with unitary cups (`structuralUnitaryLabels`). Every projection object is the orthogonal sum of copies of
the labels (`positiveLabels_decomposition`), and the braiding is unitary. So a self-duality `ω` of a projection
object whose curl is unitary has unitary cup matrices on the copies and is their weighted sum of unitary cups
(`structural_standardDecomposition`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.CompactOpening.GradeProjectors SymPlGH.Evaluation.Symmetric
open SymPlGH.NeutralReconstruction SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Fibres
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix

universe u v w

/-! ## Orthogonal decompositions by positive labels -/

section Decomposition

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] {dQ : MonoidalDagger Q}
  {Lab : Type*} [Fintype Lab] (P : PositiveLabels dQ Lab)

/-- **Every object is the orthogonal sum of copies of finitely many positive labels**: orthonormal arrows out of
each label whose range projections sum to the identity. -/
theorem positiveLabels_decomposition (W : Q) :
    ∃ (n : Lab → ℕ) (u : ∀ a, Fin (n a) → (P.obj a ⟶ W)),
      (∀ a i j, u a i ≫ dQ.adjoint (u a j) = if i = j then 𝟙 _ else 0) ∧
        ∑ a, ∑ i, dQ.adjoint (u a i) ≫ u a i = 𝟙 W := by
  choose n v iso orth expand using fun a => P.exists_orthonormal a W
  let E : W ⟶ W := ∑ a, ∑ i, dQ.adjoint (v a i) ≫ v a i
  have fix : ∀ (b : Lab) (u : P.obj b ⟶ W), u ≫ E = u := by
    intro b u
    simp only [E, Preadditive.comp_sum]
    rw [Finset.sum_eq_single b]
    · simpa only [Category.assoc] using expand b u
    · intro a _ ne
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc, P.off (Ne.symm ne) (u ≫ dQ.adjoint (v a i)), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ b) h
  obtain ⟨m, j, p, q, total⟩ := P.resolution W
  have hE : E = 𝟙 W := by
    calc E = 𝟙 W ≫ E := (Category.id_comp E).symm
      _ = 𝟙 W := by
        rw [← total, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, fix]
  refine ⟨n, v, fun a i j => ?_, hE⟩
  split_ifs with h
  · subst h
    exact iso a i
  · exact orth a i j h

end Decomposition

/-! ## Normalized isomorphisms out of a scalar-simple projection object -/

section Normalize

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] (dQ : ComplexDagger Q)

/-- `Karoubi Q` is a `ℂ`-linear category. -/
local instance karoubiNormalizeLinear : Linear ℂ (Karoubi Q) := karoubiLinear ℂ

/-- **An isomorphism out of a scalar-simple projection object is a multiple of a unitary**, by positivity and
definiteness of the row state on its underlying object. -/
theorem exists_unitary_of_iso {X W : DaggerKaroubi dQ} (hX : ScalarSimple X) (ρ : dQ.RowState X.obj.X)
    (e : X ≅ W) : ∃ s : ℂ, (s • e.hom) ≫ (DaggerKaroubi.dagger dQ).adjoint (s • e.hom) = 𝟙 X ∧
      (DaggerKaroubi.dagger dQ).adjoint (s • e.hom) ≫ (s • e.hom) = 𝟙 W := by
  obtain ⟨r, hr0, hr⟩ := projection_positive dQ hX ρ e.hom
  have hr' : r ≠ 0 := by
    intro h0
    apply hX.id_ne_zero
    have hz : e.hom = 0 := projection_definite dQ ρ e.hom (by rw [hr, h0, Complex.ofReal_zero, zero_smul])
    rw [← e.hom_inv_id, hz, Limits.zero_comp]
  set s : ℂ := (((Real.sqrt r)⁻¹ : ℝ) : ℂ)
  have hs : s * star s * (r : ℂ) = 1 := by
    have hsr : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hr0, inv_mul_cancel₀ hr']
    simp only [s, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hsr
  have hsne : s ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hs
    exact zero_ne_one hs
  have iso1 : (s • e.hom) ≫ (DaggerKaroubi.dagger dQ).adjoint (s • e.hom) = 𝟙 X := by
    rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hr, smul_smul, smul_smul]
    change (s * star s * (r : ℂ)) • 𝟙 _ = 𝟙 _
    rw [hs, one_smul]
  have h1 : (s⁻¹ • e.inv) ≫ (s • e.hom) = 𝟙 W := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hsne, one_smul, e.inv_hom_id]
  refine ⟨s, iso1, ?_⟩
  calc (DaggerKaroubi.dagger dQ).adjoint (s • e.hom) ≫ (s • e.hom) =
        ((s⁻¹ • e.inv) ≫ (s • e.hom)) ≫ (DaggerKaroubi.dagger dQ).adjoint (s • e.hom) ≫ (s • e.hom) := by
          rw [h1, Category.id_comp]
    _ = (s⁻¹ • e.inv) ≫ ((s • e.hom) ≫ (DaggerKaroubi.dagger dQ).adjoint (s • e.hom)) ≫ (s • e.hom) := by
          simp only [Category.assoc]
    _ = 𝟙 W := by rw [iso1, Category.id_comp, h1]

end Normalize

/-! ## The labels of the structural second opening with unitary cups -/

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
local instance structuralCupOpenedMonoidal : MonoidalCategory O := monoidalOpened J S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance structuralCupOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive J S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance structuralCupOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear J S.fib
/-- The braiding on `O`. -/
local instance structuralCupOpenedBraided : BraidedCategory O :=
  braidedOpenedOfNeutral J S.fib T (GradeProjectors.evenCenter_neutral G T) (G.evenCenter_passage T)
/-- The monoidal structure on `Karoubi O`. -/
local instance structuralCupKaroubiMonoidal : MonoidalCategory (Karoubi O) := IdempotentCompletion.monoidal
/-- `Karoubi O` is a `ℂ`-linear category. -/
local instance structuralCupKaroubiLinear : Linear ℂ (Karoubi O) := karoubiLinear ℂ
/-- The tensor product on `Karoubi O` is additive in each variable. -/
local instance structuralCupKaroubiMonoidalPreadditive : MonoidalPreadditive (Karoubi O) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi O` is `ℂ`-linear in each variable. -/
local instance structuralCupKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi O) := karoubi_monoidal_linear
/-- The braiding on `Karoubi O`. -/
local instance structuralCupKaroubiBraided : BraidedCategory (Karoubi O) := IdempotentCompletion.braided

local notation "dO" => structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding
local notation "KP" => DaggerKaroubi (MonoidalDagger.toComplexDagger
  (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding))
local notation "dP" => DaggerKaroubi.monoidalDagger
  (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding)
local notation "Λ" => InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) S.fib))

/-- **The braiding of the structural second opening is unitary** for the dagger of the unitary coordinates: it is
the original braiding, on which the dagger is the original one. -/
theorem structuralOpened_braiding_unitary (X Y : O) : (dO).adjoint (β_ X Y).hom = (β_ X Y).inv := by
  let X₀ : C := X
  let Y₀ : C := Y
  change (GradeProjectors.evenDaggerFibre G T d S.fib B fibreAdjoint fibreTensor fibreUnit).daggerOpened.adjoint
      (source (I := IN) (F := S.fib) (β_ X₀ Y₀).hom) = source (I := IN) (F := S.fib) (β_ X₀ Y₀).inv
  rw [DaggerFibre.daggerOpened_source, unitaryBraiding]

/-- **The braiding of the projection objects is unitary.** -/
theorem structuralProjection_braiding_unitary (X Y : KP) : (dP).adjoint (β_ X Y).hom = (β_ X Y).inv :=
  range_braided_unitary dO (structuralOpened_braiding_unitary S d B fibreAdjoint fibreTensor fibreUnit
    unitaryBraiding) X Y

/-- **The unit of the projection objects is scalar simple.** -/
theorem structuralProjection_unit_scalarSimple : ScalarSimple (𝟙_ KP) :=
  scalarSimple_fullSubcategory (openedKaroubiUnit_scalarSimple J S.fib)

section Cups

variable (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)

local notation "L" => labelObj S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
  sourceBounds sq

/-- The unit is isomorphic to the tensor product of a label with its inverse label. -/
def structuralCupIso (a : Λ) : 𝟙_ KP ≅ L a ⊗ L a⁻¹ :=
  ObjectProperty.isoMk _ (a.inverse.tensorInverseIso.symm ≪≫
    tensorIso (labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds
      sq a) (labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
        a⁻¹))

include sourceRows finite unit sourceBounds sq in
/-- **A unitary cup of every label.** -/
theorem exists_structuralCup (a : Λ) :
    ∃ c : 𝟙_ KP ⟶ L a ⊗ L a⁻¹, c ≫ (dP).adjoint c = 𝟙 _ ∧ (dP).adjoint c ≫ c = 𝟙 _ := by
  obtain ⟨s, h1, h2⟩ := exists_unitary_of_iso (dO).toComplexDagger
    (structuralProjection_unit_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding)
    (structuralRow S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit _)
    (structuralCupIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
      a)
  exact ⟨_, h1, h2⟩

/-- **The unitary cup of a label.** -/
def structuralCup (a : Λ) : 𝟙_ KP ⟶ L a ⊗ L a⁻¹ :=
  (exists_structuralCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds
    sq a).choose

/-- **The labels of the structural second opening with unitary cups** Lemma 17.16: the projection labels, the
normalized tensor inverses as cups, the scalar unit, and no arrow from the unit into `L_a ⊗ L_b` for `b ≠ a⁻¹`,
the product label being distinct from the unit label. -/
def structuralUnitaryLabels (hS : StructuralPointedPalette S) : UnitaryLabels dP Λ where
  obj := L
  unit_scalar := (structuralProjection_unit_scalarSimple S d B fibreAdjoint fibreTensor fibreUnit
    unitaryBraiding).scalar
  scalar := (structuralPositiveLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq hS).scalar
  id_ne := (structuralPositiveLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq hS).id_ne
  off := (structuralPositiveLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq hS).off
  cup := structuralCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
  cup_isometry a := (exists_structuralCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite
    unit sourceBounds sq a).choose_spec.1
  cup_coisometry a := (exists_structuralCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows
    finite unit sourceBounds sq a).choose_spec.2
  cup_zero a b hb f := by
    let e₁ : L 1 ≅ 𝟙_ KP := ObjectProperty.isoMk _
      ((labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
        1).symm ≪≫ InvertibleLabel.unitIso)
    let e₂ : L a ⊗ L b ≅ L (a * b) := ObjectProperty.isoMk _
      ((tensorIso (labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
        sourceBounds sq a) (labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
          sourceBounds sq b)).symm ≪≫ InvertibleLabel.tensorIso a b ≪≫
        labelIso S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
          (a * b))
    have hne : (1 : Λ) ≠ a * b := fun h => hb (eq_inv_of_mul_eq_one_right h.symm)
    have hz := (structuralPositiveLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite
      unit sourceBounds sq hS).off hne (e₁.hom ≫ f ≫ e₂.hom)
    calc f = e₁.inv ≫ (e₁.hom ≫ f ≫ e₂.hom) ≫ e₂.inv := by simp
      _ = 0 := by
        have hz' : e₁.hom ≫ f ≫ e₂.hom = 0 := hz
        rw [hz', Limits.zero_comp, Limits.comp_zero]

/-- **A self-duality with unitary curl of a projection object is standard** Lemma 17.16: the object is the
orthogonal sum of copies of the labels, the self-duality is the sum of the unitary cups of the labels between the
copies of `a` and of `a⁻¹` weighted by the cup matrices, and every cup matrix is unitary. -/
theorem structural_standardDecomposition (hS : StructuralPointedPalette S) [Fintype Λ] {V : KP}
    (ω : 𝟙_ KP ⟶ V ⊗ V) (hθ : mixedCurl ω ((dP).adjoint ω) ≫ (dP).adjoint (mixedCurl ω ((dP).adjoint ω)) = 𝟙 V) :
    ∃ (n : Λ → ℕ) (u : ∀ a, Fin (n a) → (L a ⟶ V)),
      (∀ a i j, u a i ≫ (dP).adjoint (u a j) = if i = j then 𝟙 _ else 0) ∧
      (∑ a, ∑ i, (dP).adjoint (u a i) ≫ u a i = 𝟙 V) ∧
      (∀ a, (structuralUnitaryLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
          sourceBounds sq hS).cupMat u ω a *
        ((structuralUnitaryLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
          sourceBounds sq hS).cupMat u ω a)ᴴ = 1) ∧
      (∀ a, ((structuralUnitaryLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
          sourceBounds sq hS).cupMat u ω a)ᴴ *
        (structuralUnitaryLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
          sourceBounds sq hS).cupMat u ω a = 1) ∧
      ω = ∑ a, ∑ i, ∑ k, (structuralUnitaryLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows
          finite unit sourceBounds sq hS).cupMat u ω a i k •
        (structuralCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
          a ≫ (u a i ⊗ₘ u a⁻¹ k)) := by
  obtain ⟨n, u, iso, total⟩ := positiveLabels_decomposition (structuralPositiveLabels S d B fibreAdjoint fibreTensor
    fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq hS) V
  have hβ := structuralProjection_braiding_unitary S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding
  let Ls := structuralUnitaryLabels S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
    sourceBounds sq hS
  exact ⟨n, u, iso, total, fun a => Ls.cupMat_mul_conjTranspose u hβ iso total ω hθ a,
    fun a => Ls.cupMat_conjTranspose_mul u hβ iso total ω hθ a, Ls.cup_expansion u total ω⟩

end Cups

end SymPlGH.Evaluation.Ordinary.Palette
