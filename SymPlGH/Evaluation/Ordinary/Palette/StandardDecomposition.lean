module

public import SymPlGH.Literature.CompactOpeningDagger
public import SymPlGH.Literature.RightTensorCurl
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# A real self-duality with unitary curl is standard

Lemma 17.16. The step that forces the weight one uses the unitarity of the curl of
`V` in place of the equality of the two closures of Lemma 17.16.

Let a braided linear monoidal category carry a monoidal dagger with unitary braiding, and labels: objects `obj a`
indexed by a group, scalar simple, without arrows between distinct labels, with unitary cups
`1 → obj a ⊗ obj a⁻¹`, no other arrows from the unit into a tensor product of two labels, and scalar endomorphisms of
the unit (`UnitaryLabels`). Let `V` be the orthogonal sum of copies of the labels by isometries `u a i`, and
`ω : 1 → V ⊗ V` a map whose curl `θ` (`rightTensorCurl ω ω^† β`) is unitary. Then:

* the components of `ω` on the copies are multiples of the unitary cups, `ω (u a i^† ⊗ u a⁻¹ k^†) = C_a(i, k) cup_a`,
  and `ω` is their sum (`cup_expansion`);
* on the copies of `a` the curl acts by the matrix `ψ_a C_a C_aᴴ` (`curl_block`), with `|ψ_a| = 1`
  (`curlScalar_normSq`): `ψ_a` is the curl of the unitary cup of `a`, a composite of unitaries;
* hence `(C_a C_aᴴ)² = 1`, and `C_a C_aᴴ = 1` since it is positive (`cupMat_mul_conjTranspose`): the cup pairs the
  copies with weight one.

The curl of a map of the form `x` followed by maps on the two legs is natural in all three slots (`mixedCurl_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open scoped Matrix BigOperators ComplexOrder

universe u v w

/-! ## The mixed curl -/

section Curl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The mixed curl**: insert `x` after the input strand, cross the input strand with the first leg, and close the
input strand with the second leg by `y`. -/
def mixedCurl {X Y Z : C} (x : 𝟙_ C ⟶ Y ⊗ Z) (y : X ⊗ Z ⟶ 𝟙_ C) : X ⟶ Y :=
  (ρ_ X).inv ≫ (X ◁ x) ≫ (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ y) ≫ (ρ_ Y).hom

/-- **The mixed curl is natural in its three slots**: maps on the input strand and on the second leg move into the
closing map, maps on the first leg move to the output. -/
theorem mixedCurl_natural {X Y Z X' Y' Z' : C} (p : X' ⟶ X) (q : Y' ⟶ Y) (s : Z' ⟶ Z)
    (x : 𝟙_ C ⟶ Y' ⊗ Z') (y : X ⊗ Z ⟶ 𝟙_ C) :
    p ≫ mixedCurl (x ≫ (q ⊗ₘ s)) y = mixedCurl x ((p ⊗ₘ s) ≫ y) ≫ q := by
  simp only [mixedCurl, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    ← tensorHom_def_assoc p (q ⊗ₘ s), associator_inv_naturality_assoc]
  have hβ : ((p ⊗ₘ q) ⊗ₘ s) ≫ ((β_ X Y).hom ▷ Z) = ((β_ X' Y').hom ▷ Z') ≫ ((q ⊗ₘ p) ⊗ₘ s) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      BraidedCategory.braiding_naturality, Category.comp_id, Category.id_comp]
  rw [reassoc_of% hβ, associator_naturality_assoc, tensorHom_def_assoc q (p ⊗ₘ s), ← whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

end Curl

section CurlLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- The mixed curl is additive in its left argument. -/
theorem mixedCurl_sum_left {X Y Z : C} {κ : Type*} (s : Finset κ) (x : κ → (𝟙_ C ⟶ Y ⊗ Z))
    (y : X ⊗ Z ⟶ 𝟙_ C) : mixedCurl (∑ j ∈ s, x j) y = ∑ j ∈ s, mixedCurl (x j) y := by
  simp only [mixedCurl, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The mixed curl is homogeneous in its left argument. -/
theorem mixedCurl_smul_left {X Y Z : C} (c : ℂ) (x : 𝟙_ C ⟶ Y ⊗ Z) (y : X ⊗ Z ⟶ 𝟙_ C) :
    mixedCurl (c • x) y = c • mixedCurl x y := by
  simp only [mixedCurl, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The mixed curl is homogeneous in its right argument. -/
theorem mixedCurl_smul_right {X Y Z : C} (c : ℂ) (x : 𝟙_ C ⟶ Y ⊗ Z) (y : X ⊗ Z ⟶ 𝟙_ C) :
    mixedCurl x (c • y) = c • mixedCurl x y := by
  simp only [mixedCurl, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end CurlLinear

/-! ## Labels with unitary cups -/

section Standard

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] (d : MonoidalDagger C)

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom' {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
  exact (tensorHom_def' (d.adjoint f) (d.adjoint g)).symm

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- The adjoint of the inverse right unitor is the right unitor. -/
theorem adjoint_rightUnitor_inv (X : C) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- **Labels with unitary cups**: objects indexed by a group whose endomorphisms are scalars, nonzero, without
arrows between distinct labels, with unitary cups `1 → obj a ⊗ obj a⁻¹` and no nonzero arrow from the unit into
`obj a ⊗ obj b` for `b ≠ a⁻¹`; the endomorphisms of the unit are scalars. -/
structure UnitaryLabels (Λ : Type w) [Group Λ] where
  obj : Λ → C
  unit_scalar : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, f = c • 𝟙 (𝟙_ C)
  scalar : ∀ a (f : obj a ⟶ obj a), ∃ c : ℂ, f = c • 𝟙 (obj a)
  id_ne : ∀ a, 𝟙 (obj a) ≠ 0
  off : ∀ {a b : Λ}, a ≠ b → ∀ f : obj a ⟶ obj b, f = 0
  cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj a⁻¹
  cup_isometry : ∀ a, cup a ≫ d.adjoint (cup a) = 𝟙 _
  cup_coisometry : ∀ a, d.adjoint (cup a) ≫ cup a = 𝟙 _
  cup_zero : ∀ a b, b ≠ a⁻¹ → ∀ f : 𝟙_ C ⟶ obj a ⊗ obj b, f = 0

namespace UnitaryLabels

/-- **The labels of the unit alone**, when the endomorphisms of the unit are scalars and the unit is nonzero: the
unit with the inverse unitor as its cup. -/
def ofUnit (unit_scalar : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, f = c • 𝟙 (𝟙_ C)) (unit_ne : 𝟙 (𝟙_ C) ≠ 0) :
    UnitaryLabels d Unit where
  obj _ := 𝟙_ C
  unit_scalar := unit_scalar
  scalar _ := unit_scalar
  id_ne _ := unit_ne
  off h := absurd (Subsingleton.elim _ _) h
  cup _ := (λ_ (𝟙_ C)).inv
  cup_isometry _ := by rw [adjoint_leftUnitor_inv d, Iso.inv_hom_id]
  cup_coisometry _ := by rw [adjoint_leftUnitor_inv d, Iso.hom_inv_id]
  cup_zero _ _ h := absurd (Subsingleton.elim _ _) h

variable {d} {Λ : Type w} [Group Λ] (Ls : UnitaryLabels d Λ)

/-- The scalar of an endomorphism of the unit. -/
def unitCoeff (f : 𝟙_ C ⟶ 𝟙_ C) : ℂ := (Ls.unit_scalar f).choose

/-- Every scalar is its unit coefficient times the identity. -/
theorem unitCoeff_spec (f : 𝟙_ C ⟶ 𝟙_ C) : f = Ls.unitCoeff f • 𝟙 _ := (Ls.unit_scalar f).choose_spec

/-- The scalar of an endomorphism of a label. -/
def coeff (a : Λ) (f : Ls.obj a ⟶ Ls.obj a) : ℂ := (Ls.scalar a f).choose

/-- Every endomorphism of a simple object of the decomposition is its coefficient times the
    identity. -/
theorem coeff_spec (a : Λ) (f : Ls.obj a ⟶ Ls.obj a) : f = Ls.coeff a f • 𝟙 _ := (Ls.scalar a f).choose_spec

/-- Two multiples of the identity of a label agree only for equal scalars. -/
theorem smul_id_inj (a : Λ) {c c' : ℂ} (h : c • 𝟙 (Ls.obj a) = c' • 𝟙 (Ls.obj a)) : c = c' :=
  smul_left_injective ℂ (Ls.id_ne a) h

/-- **A map from the unit into `obj a ⊗ obj a⁻¹` is a multiple of the cup.** -/
theorem eq_smul_cup (a : Λ) (f : 𝟙_ C ⟶ Ls.obj a ⊗ Ls.obj a⁻¹) :
    f = Ls.unitCoeff (f ≫ d.adjoint (Ls.cup a)) • Ls.cup a := by
  conv_lhs => rw [← Category.comp_id f, ← Ls.cup_coisometry a, ← Category.assoc,
    Ls.unitCoeff_spec (f ≫ d.adjoint (Ls.cup a))]
  rw [Linear.smul_comp, Category.id_comp]

/-- The curl of the unitary cup of a label. -/
def curlMap (a : Λ) : Ls.obj a ⟶ Ls.obj a := mixedCurl (Ls.cup a) (d.adjoint (Ls.cup a))

/-- The scalar of the curl of the unitary cup of a label. -/
def curlScalar (a : Λ) : ℂ := Ls.coeff a (Ls.curlMap a)

/-- **The curl of a unitary cup is unitary**, the braiding being unitary. -/
theorem curlMap_unitary (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (a : Λ) :
    Ls.curlMap a ≫ d.adjoint (Ls.curlMap a) = 𝟙 _ := by
  simp only [curlMap, mixedCurl, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, adjoint_associator_inv, d.adjoint_rightUnitor, adjoint_rightUnitor_inv, hβ,
    d.adjoint_adjoint, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, Ls.cup_coisometry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, Ls.cup_isometry, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- **The curl scalar of a label has modulus one.** -/
theorem curlScalar_mul_star (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (a : Λ) :
    Ls.curlScalar a * star (Ls.curlScalar a) = 1 := by
  have h := Ls.curlMap_unitary hβ a
  rw [Ls.coeff_spec a (Ls.curlMap a), map_smulₛₗ, d.adjoint_id, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul] at h
  have h1 : (Ls.curlScalar a * star (Ls.curlScalar a)) • 𝟙 (Ls.obj a) = (1 : ℂ) • 𝟙 (Ls.obj a) := by
    rw [one_smul]
    exact h
  exact Ls.smul_id_inj a h1

variable [Fintype Λ] {V : C} {n : Λ → ℕ} (u : ∀ a, Fin (n a) → (Ls.obj a ⟶ V))

/-- **The cup matrix** of `ω` on the copies of `a` and of `a⁻¹`: the scalars of the components of `ω` against the
unitary cup of `a`. -/
def cupMat (ω : 𝟙_ C ⟶ V ⊗ V) (a : Λ) : Matrix (Fin (n a)) (Fin (n a⁻¹)) ℂ :=
  fun i k => Ls.unitCoeff ((ω ≫ (d.adjoint (u a i) ⊗ₘ d.adjoint (u a⁻¹ k))) ≫ d.adjoint (Ls.cup a))

/-- **The components of `ω` on the copies are multiples of the unitary cups.** -/
theorem comp_adjoint_tensor (ω : 𝟙_ C ⟶ V ⊗ V) (a : Λ) (i : Fin (n a)) (k : Fin (n a⁻¹)) :
    ω ≫ (d.adjoint (u a i) ⊗ₘ d.adjoint (u a⁻¹ k)) = Ls.cupMat u ω a i k • Ls.cup a :=
  Ls.eq_smul_cup a _

/-- **The expansion of `ω` over the copies** Lemma 17.16: with an orthogonal decomposition of `V` into copies of
the labels, `ω` is the sum of the unitary cups of the labels between the copies of `a` and of `a⁻¹`, weighted by the
cup matrix. -/
theorem cup_expansion (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 V) (ω : 𝟙_ C ⟶ V ⊗ V) :
    ω = ∑ a, ∑ i, ∑ k, Ls.cupMat u ω a i k • (Ls.cup a ≫ (u a i ⊗ₘ u a⁻¹ k)) := by
  have h2 : ∀ g : V ⟶ V, ω ≫ (𝟙 V ⊗ₘ g) = ∑ a, ∑ i, ω ≫ ((d.adjoint (u a i) ≫ u a i) ⊗ₘ g) := by
    intro g
    rw [← total]
    simp only [sum_tensor, Preadditive.comp_sum]
  have h1 : ∀ f : V ⟶ V, ω ≫ (f ⊗ₘ 𝟙 V) = ∑ b, ∑ k, ω ≫ (f ⊗ₘ (d.adjoint (u b k) ≫ u b k)) := by
    intro f
    rw [← total]
    simp only [tensor_sum, Preadditive.comp_sum]
  have e1 : ω = ∑ a, ∑ i, ∑ b, ∑ k, ω ≫ ((d.adjoint (u a i) ≫ u a i) ⊗ₘ (d.adjoint (u b k) ≫ u b k)) := by
    calc ω = ω ≫ (𝟙 V ⊗ₘ 𝟙 V) := by rw [id_tensorHom_id, Category.comp_id]
      _ = _ := by
        rw [h2 (𝟙 V)]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => h1 _
  conv_lhs => rw [e1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single a⁻¹]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← tensorHom_comp_tensorHom, ← Category.assoc, Ls.comp_adjoint_tensor u ω a i k, Linear.smul_comp]
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← tensorHom_comp_tensorHom, ← Category.assoc,
      Ls.cup_zero a b hb (ω ≫ (d.adjoint (u a i) ⊗ₘ d.adjoint (u b k))), Limits.zero_comp]
  · simp

/-- **The curl on the copies of a label** (Lemma 17.16, with the curl in place of the two closures): with an
orthogonal decomposition of `V`, the curl of `ω` maps the copy `i` of `a` to the copy `j` of `a` by the scalar
`ψ_a (C_a C_aᴴ)_(j,i)`, `ψ_a` the curl scalar of `a`. -/
theorem curl_block (iso : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 V) (ω : 𝟙_ C ⟶ V ⊗ V) (a : Λ) (i j : Fin (n a)) :
    u a i ≫ mixedCurl ω (d.adjoint ω) ≫ d.adjoint (u a j) =
      (Ls.curlScalar a * ((Ls.cupMat u ω a) * (Ls.cupMat u ω a)ᴴ) j i) • 𝟙 _ := by
  set y := d.adjoint ω with hy
  have e := congrArg (fun z => mixedCurl z y) (Ls.cup_expansion u total ω)
  rw [e]
  simp only [mixedCurl_sum_left, mixedCurl_smul_left, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]
  have term : ∀ (b : Λ) (i' : Fin (n b)) (k' : Fin (n b⁻¹)),
      u a i ≫ mixedCurl (Ls.cup b ≫ (u b i' ⊗ₘ u b⁻¹ k')) y ≫ d.adjoint (u a j) =
        mixedCurl (Ls.cup b) ((u a i ⊗ₘ u b⁻¹ k') ≫ y) ≫ (u b i' ≫ d.adjoint (u a j)) := by
    intro b i' k'
    rw [← Category.assoc, mixedCurl_natural, Category.assoc]
  simp only [term]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single j]
    · simp only [iso, ↓reduceIte, Category.comp_id]
      have hcap : ∀ k' : Fin (n a⁻¹), (u a i ⊗ₘ u a⁻¹ k') ≫ y =
          star (Ls.cupMat u ω a i k') • d.adjoint (Ls.cup a) := by
        intro k'
        rw [hy, ← d.adjoint_adjoint (u a i ⊗ₘ u a⁻¹ k'), ← d.adjoint_comp, adjoint_tensorHom',
          Ls.comp_adjoint_tensor u ω a i k', map_smulₛₗ]
        rfl
      simp only [hcap, mixedCurl_smul_right]
      have hc : mixedCurl (Ls.cup a) (d.adjoint (Ls.cup a)) = Ls.curlScalar a • 𝟙 _ := Ls.coeff_spec a _
      simp only [hc, smul_smul, ← Finset.sum_smul]
      congr 1
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply]
      ring
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [iso, ite_eq_right_of_eq_false _ _ (eq_false hi'), Limits.comp_zero, smul_zero]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun k' _ => ?_
    rw [Ls.off hb (u b i' ≫ d.adjoint (u a j)), Limits.comp_zero, smul_zero]
  · simp

/-- **A real self-duality with unitary curl pairs the copies with weight one** Lemma 17.16: if the braiding is
unitary, `V` is the orthogonal sum of copies of the labels and the curl of `ω` is unitary, then the cup matrix of
every label is a coisometry, `C_a C_aᴴ = 1`. -/
theorem cupMat_mul_conjTranspose (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (iso : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 V) (ω : 𝟙_ C ⟶ V ⊗ V)
    (hθ : mixedCurl ω (d.adjoint ω) ≫ d.adjoint (mixedCurl ω (d.adjoint ω)) = 𝟙 V) (a : Λ) :
    Ls.cupMat u ω a * (Ls.cupMat u ω a)ᴴ = 1 := by
  set H := Ls.cupMat u ω a * (Ls.cupMat u ω a)ᴴ with hH
  set θ := mixedCurl ω (d.adjoint ω) with hθdef
  have hblock : ∀ i j : Fin (n a), u a i ≫ θ ≫ d.adjoint (u a j) = (Ls.curlScalar a * H j i) • 𝟙 _ :=
    fun i j => Ls.curl_block u iso total ω a i j
  have hherm : ∀ p j : Fin (n a), star (H p j) = H j p := fun p j => by
    have : Hᴴ = H := by rw [hH, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← conjTranspose_apply, this]
  have hψ := Ls.curlScalar_mul_star hβ a
  have hsq : H * H = 1 := by
    ext j i
    have e : u a i ≫ θ ≫ d.adjoint θ ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0 := by
      rw [← Category.assoc θ, hθ, Category.id_comp, iso]
    have e2 : u a i ≫ θ ≫ d.adjoint θ ≫ d.adjoint (u a j) =
        ∑ b, ∑ p, (u a i ≫ θ ≫ d.adjoint (u b p)) ≫ (u b p ≫ d.adjoint θ ≫ d.adjoint (u a j)) := by
      conv_lhs => rw [← Category.id_comp (d.adjoint θ), ← total]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [Finset.sum_eq_single a] at e2
    · have hadj : ∀ p : Fin (n a), u a p ≫ d.adjoint θ ≫ d.adjoint (u a j) =
          star (Ls.curlScalar a * H p j) • 𝟙 _ := by
        intro p
        have := congrArg d.adjoint (hblock j p)
        rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, map_smulₛₗ, d.adjoint_id] at this
        rw [← Category.assoc, this]
        rfl
      simp only [hblock, hadj, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
        ← Finset.sum_smul] at e2
      rw [e] at e2
      have e3 : (if i = j then (1 : ℂ) else 0) • 𝟙 (Ls.obj a) =
          (∑ p, star (Ls.curlScalar a * H p j) * (Ls.curlScalar a * H p i)) • 𝟙 (Ls.obj a) := by
        rw [← e2]
        split_ifs <;> simp
      have e4 := Ls.smul_id_inj a e3
      rw [Matrix.mul_apply, Matrix.one_apply]
      have e5 : ∑ p, star (Ls.curlScalar a * H p j) * (Ls.curlScalar a * H p i) = ∑ p, H j p * H p i := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [star_mul', hherm p j]
        calc star (Ls.curlScalar a) * H j p * (Ls.curlScalar a * H p i) =
            (Ls.curlScalar a * star (Ls.curlScalar a)) * (H j p * H p i) := by ring
          _ = H j p * H p i := by rw [hψ, one_mul]
      rw [e5] at e4
      rw [← e4]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    · intro b _ hb
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Ls.off (Ne.symm hb) (u a i ≫ θ ≫ d.adjoint (u b p)), Limits.zero_comp]
    · simp
  have hpsd : H.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (Ls.cupMat u ω a)
  have hpd : (H + 1).PosDef := Matrix.PosDef.posSemidef_add hpsd Matrix.PosDef.one
  have hzero : (H + 1) * (H - 1) = 0 := by
    simp only [add_mul, mul_sub, hsq, one_mul, mul_one]
    abel
  exact sub_eq_zero.mp ((hpd.isUnit.mul_right_eq_zero).mp hzero)

/-- **The copies of `a` and of `a⁻¹` are equally many**, under the hypotheses of `cupMat_mul_conjTranspose`. -/
theorem card_inv_eq (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (iso : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 V) (ω : 𝟙_ C ⟶ V ⊗ V)
    (hθ : mixedCurl ω (d.adjoint ω) ≫ d.adjoint (mixedCurl ω (d.adjoint ω)) = 𝟙 V) (a : Λ) :
    n a⁻¹ = n a := by
  have hle : ∀ b : Λ, n b ≤ n b⁻¹ := fun b => by
    have h := Matrix.rank_mul_le_left (Ls.cupMat u ω b) (Ls.cupMat u ω b)ᴴ
    rw [Ls.cupMat_mul_conjTranspose u hβ iso total ω hθ b, Matrix.rank_one, Fintype.card_fin] at h
    exact h.trans (Matrix.rank_le_width _)
  have h1 := hle a⁻¹
  rw [inv_inv] at h1
  exact le_antisymm h1 (hle a)

/-- **The cup matrix of every label is unitary**: `C_aᴴ C_a = 1` as well, the copies of `a` and of `a⁻¹` being
equally many. -/
theorem cupMat_conjTranspose_mul (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (iso : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 V) (ω : 𝟙_ C ⟶ V ⊗ V)
    (hθ : mixedCurl ω (d.adjoint ω) ≫ d.adjoint (mixedCurl ω (d.adjoint ω)) = 𝟙 V) (a : Λ) :
    (Ls.cupMat u ω a)ᴴ * Ls.cupMat u ω a = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finCongr (Ls.card_inv_eq u hβ iso total ω hθ a).symm)).mp
    (Ls.cupMat_mul_conjTranspose u hβ iso total ω hθ a)

end UnitaryLabels

end Standard

end SymPlGH.Evaluation.Ordinary.Palette
