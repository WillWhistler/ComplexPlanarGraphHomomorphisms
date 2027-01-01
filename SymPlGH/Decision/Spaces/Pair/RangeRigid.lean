module

public import SymPlGH.Decision.Spaces.Fibres.Ranges
public import SymPlGH.Core.IdempotentCompletionRigid
public import SymPlGH.Tensor.Symmetry.Parity
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The self-adjoint ranges of a rigid positive category are rigid

Section 43: if the letters have duals with both cups in the category, the completion is rigid. The mate of a
projection is idempotent, its orthogonal image projection is in the category by spectral calculus on the
idempotent times its adjoint, and factoring the idempotent as inclusion times retraction restricts the two
duality maps.

In a `ℂ`-linear dagger category with faithful positive functionals and finite-dimensional
endomorphisms, every idempotent `e` has an orthogonal image projection `q`: the support
projection of `e e*`, with `q e = e` and `e q = q` (`exists_imageProjection`). In the
Karoubi envelope the idempotent and its image projection are isomorphic objects
(`imageIso`). Hence the right dual of a self-adjoint range in the Karoubi envelope (the
mate idempotent) is isomorphic to a self-adjoint range, and the self-adjoint ranges of a
right rigid category are right rigid (`daggerKaroubiRigid`). With the symmetry of the
Karoubi envelope they satisfy the hypotheses of Theorem 13.32 (`rangeSetting`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Tensor.Symmetry

universe u v

section Image

variable {S : Type u} [Category.{v} S] [Preadditive S] [Linear ℂ S] {d : ComplexDagger S}

/-- **The orthogonal image projection of an idempotent** (for Theorem 13.32). In composition order:
`e ≫ q = e` (`q` fixes the image of `e`) and `q ≫ e = q` (`e` fixes the image of `q`). -/
theorem exists_imageProjection {Y : S} (τ : d.RowState Y) [FiniteDimensional ℂ (Y ⟶ Y)]
    (e : Y ⟶ Y) (he : e ≫ e = e) :
    ∃ q : Y ⟶ Y, q ≫ q = q ∧ d.adjoint q = q ∧ e ≫ q = e ∧ q ≫ e = q := by
  classical
  set h : Y ⟶ Y := d.adjoint e ≫ e with hh
  have sa : d.adjoint h = h := by rw [hh, d.adjoint_comp, d.adjoint_adjoint]
  obtain ⟨Λ, E, live, orth, selfAdj, total, spec, comm⟩ := exists_spectralProjections τ h sa
  have hE : ∀ μ ∈ Λ, h ≫ E μ = μ • E μ := by
    intro μ hμ
    rw [spec, Preadditive.sum_comp, Finset.sum_eq_single μ]
    · rw [Linear.smul_comp, orth μ hμ μ hμ]; simp
    · intro ν hν ne
      rw [Linear.smul_comp, orth ν hν μ hμ]; simp [ne]
    · intro hm; exact absurd hμ hm
  have Eh : ∀ μ ∈ Λ, E μ ≫ h = μ • E μ := fun μ hμ => by
    rw [← comm μ h rfl, hE μ hμ]
  let q : Y ⟶ Y := ∑ μ ∈ Λ.filter (· ≠ 0), E μ
  let k : Y ⟶ Y := ∑ μ ∈ Λ.filter (· ≠ 0), μ⁻¹ • E μ
  have q_eq : q = k ≫ h := by
    simp only [q, k, Preadditive.sum_comp, Linear.smul_comp]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    obtain ⟨hμΛ, hμ0⟩ := Finset.mem_filter.mp hμ
    rw [Eh μ hμΛ, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  have hq : h ≫ q = h := by
    have : h = ∑ μ ∈ Λ.filter (· ≠ 0), μ • E μ := by
      rw [spec, ← Finset.sum_filter_add_sum_filter_not Λ (· ≠ 0)]
      have : ∑ μ ∈ Λ.filter (fun μ => ¬ μ ≠ 0), μ • E μ = 0 :=
        Finset.sum_eq_zero fun μ hμ => by
          rw [not_not.mp (Finset.mem_filter.mp hμ).2, zero_smul]
      rw [this, add_zero]
    conv_rhs => rw [this]
    simp only [q, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    obtain ⟨hμΛ, hμ0⟩ := Finset.mem_filter.mp hμ
    rw [hE μ hμΛ]
  have qq : q ≫ q = q := by
    simp only [q, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.sum_eq_single μ]
    · have := orth μ (Finset.mem_filter.mp hμ).1 μ (Finset.mem_filter.mp hμ).1; simpa using this
    · intro ν hν ne
      have := orth ν (Finset.mem_filter.mp hν).1 μ (Finset.mem_filter.mp hμ).1
      simpa [ne] using this
    · intro hm; exact absurd hμ hm
  have qsa : d.adjoint q = q := by
    simp only [q, map_sum]
    exact Finset.sum_congr rfl fun μ hμ => selfAdj μ (Finset.mem_filter.mp hμ).1
  refine ⟨q, qq, qsa, ?_, ?_⟩
  · -- `e ≫ (𝟙 - q) = 0` by positivity
    set f : Y ⟶ Y := (𝟙 Y - q) ≫ d.adjoint e
    have hf : f ≫ d.adjoint f = 0 := by
      have : f ≫ d.adjoint f = (𝟙 Y - q) ≫ h ≫ (𝟙 Y - q) := by
        simp only [f, d.adjoint_comp, d.adjoint_adjoint, map_sub, d.adjoint_id, qsa, hh,
          Category.assoc]
      rw [this, Preadditive.comp_sub, Category.comp_id, hq, sub_self, Limits.comp_zero]
    have f0 : f = 0 := τ.faithful Y f (by rw [hf, map_zero])
    have : e ≫ (𝟙 Y - q) = 0 := by
      have := congrArg d.adjoint f0
      rwa [d.adjoint_comp, d.adjoint_adjoint, map_sub, d.adjoint_id, qsa, map_zero] at this
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at this
    exact this.symm
  · rw [q_eq, Category.assoc, hh, Category.assoc, he]

end Image

section Karoubi

variable {S : Type u} [Category.{v} S] [Preadditive S]

/-- An idempotent and its image projection are isomorphic in the Karoubi envelope. -/
def imageIso {Y : S} (e q : Y ⟶ Y) (he : e ≫ e = e) (hq : q ≫ q = q) (h1 : e ≫ q = e)
    (h2 : q ≫ e = q) : (⟨Y, e, he⟩ : Karoubi S) ≅ ⟨Y, q, hq⟩ where
  hom := ⟨e, by simp [he, h1]⟩
  inv := ⟨q, by simp [hq, h2]⟩
  hom_inv_id := Karoubi.hom_ext _ _ (by simp [h1])
  inv_hom_id := Karoubi.hom_ext _ _ (by simp [h2])

end Karoubi

section Rigid

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] [RightRigidCategory S]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.rightRigid

variable (D : MonoidalDagger S) (rows : ∀ X : S, D.toComplexDagger.RowState X)
  (fin : ∀ X Y : S, FiniteDimensional ℂ (X ⟶ Y))

local notation "P" => DaggerKaroubi D.toComplexDagger

instance : (projectionProperty D.toComplexDagger).IsMonoidal := DaggerKaroubi.projection_monoidal D

/-- **The self-adjoint ranges of a right rigid positive category are right rigid**
(Section 43). -/
@[instance_reducible]
def daggerKaroubiRigid : RightRigidCategory P where
  rightDual X := by
    let Xd : Karoubi S := X.objᘁ
    haveI := fin Xd.X Xd.X
    let q' := (exists_imageProjection (rows Xd.X) Xd.p Xd.idem).choose
    have hq' := (exists_imageProjection (rows Xd.X) Xd.p Xd.idem).choose_spec
    let B : Karoubi S := ⟨Xd.X, q', hq'.1⟩
    let i : Xd ≅ B := imageIso Xd.p q' Xd.idem hq'.1 hq'.2.2.1 hq'.2.2.2
    letI : ExactPairing X.obj B := exactPairingCongrRight i.symm
    exact
      { rightDual := ⟨B, hq'.2.1⟩
        exact :=
          { coevaluation' := ObjectProperty.homMk (η_ X.obj B)
            evaluation' := ObjectProperty.homMk (ε_ X.obj B)
            coevaluation_evaluation' :=
              ObjectProperty.hom_ext _ (ExactPairing.coevaluation_evaluation X.obj B)
            evaluation_coevaluation' :=
              ObjectProperty.hom_ext _ (ExactPairing.evaluation_coevaluation X.obj B) } }

/-- **Self-adjoint idempotents split** in the self-adjoint ranges. -/
theorem daggerKaroubi_hasProjectionRanges : HasProjectionRanges (DaggerKaroubi.dagger D.toComplexDagger) := by
  intro X q idem sa
  have hidem : q.hom.f ≫ q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) idem
  have hsa : D.adjoint q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) sa
  let B : P := ⟨⟨X.obj.X, q.hom.f, hidem⟩, hsa⟩
  refine ⟨B, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ?_, ?_⟩
  · change q.hom.f ≫ q.hom.f ≫ X.obj.p = q.hom.f
    rw [Karoubi.comp_p, hidem]
  · change X.obj.p ≫ q.hom.f ≫ q.hom.f = q.hom.f
    rw [hidem, Karoubi.p_comp]
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)

variable [SymmetricCategory S]

attribute [local instance] IdempotentCompletion.symmetric

/-- **The hypotheses of Theorem 13.32 on the self-adjoint ranges** of a symmetric right rigid
positive category with finite-dimensional Hom spaces, unitary symmetry and simple unit. -/
def rangeSetting (unitary : ∀ X Y : S, D.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (unit : ScalarSimple (𝟙_ S)) : SymmetricSetting (DaggerKaroubi.monoidalDagger D) where
  unitary := range_braiding_unitary D unitary
  unit := range_unit_scalarSimple D unit
  rows A := rangeRowState A (rows A.obj.X)
  fin A := range_finiteDimensional _ fin A A
  ranges := daggerKaroubi_hasProjectionRanges D

end Rigid

end SymPlGH.Decision.Spaces.Pair
