module

public import SymPlGH.Evaluation.Symmetric.CodeOpening

/-!
# The self-duality of the code

See Section 17.

The code is self-dual by the bend `codeDual : K → Kᘁ` of its evaluation `η_K† ∘ μ_K` (the
counit after the product). On the fibre the bend carries each point to its conjugate
(`codeDual_point`), since the points are orthonormal and the counit reads one on every point.
In the ranges the transported evaluation after the bend is the code's own evaluation
`η_K† ∘ μ_K` through the unitary code iso (`codeDual_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped TensorProduct

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The evaluation of the code: the counit `η_K†` after the product `μ_K`. -/
def codeCap : K.code ⊗ K.code ⟶ 𝟙_ K.S := K.mul ≫ K.daggerS.adjoint K.unit

/-- **The self-duality of the code**: the bend of its evaluation. -/
def codeDual : K.code ⟶ K.codeᘁ :=
  tensorRightHomEquiv K.code K.code (K.codeᘁ) (𝟙_ K.S) K.codeCap ≫ (λ_ _).hom

/-- The evaluation after the bend is the code's evaluation. -/
theorem codeDual_evaluation : (K.codeDual ▷ K.code) ≫ ε_ K.code K.codeᘁ = K.codeCap := by
  conv_rhs => rw [← (tensorRightHomEquiv K.code K.code (K.codeᘁ) (𝟙_ K.S)).symm_apply_apply K.codeCap]
  unfold codeDual
  generalize tensorRightHomEquiv K.code K.code (K.codeᘁ) (𝟙_ K.S) K.codeCap = t
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [comp_whiskerRight, Category.assoc, leftUnitor_whiskerRight, Category.assoc,
    ← leftUnitor_naturality, unitors_equal]

/-- The fibre cap at an image vector `K.fib.map b u` is the fibre cap of `(b ▷ Z) ≫ c` at `u`. -/
theorem fibreCap_whiskerRight {X Y Z : K.S} (b : X ⟶ Y) (c : Y ⊗ Z ⟶ 𝟙_ K.S)
    (u : K.fib.obj X) (v : K.fib.obj Z) :
    fibreCap (F := K.fib) c (K.fib.map b u) v = fibreCap (F := K.fib) ((b ▷ Z) ≫ c) u v := by
  have h : K.fib.map b ▷ K.fib.obj Z ≫ Functor.LaxMonoidal.μ K.fib Y Z ≫ K.fib.map c ≫
      Functor.OplaxMonoidal.η K.fib =
      Functor.LaxMonoidal.μ K.fib X Z ≫ K.fib.map ((b ▷ Z) ≫ c) ≫ Functor.OplaxMonoidal.η K.fib := by
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, K.fib.map_comp, Category.assoc]
  exact congrArg (fun t : K.fib.obj X ⊗ K.fib.obj Z ⟶ 𝟙_ (ModuleCat.{0} ℂ) => t (u ⊗ₜ[ℂ] v)) h

/-- The fibre cap of the evaluation of `X` at `z` and `f v` is the fibre cap of the evaluation of
    `Y` at the right mate of `f` applied to `z`, and `v`. -/
theorem fibreCap_rightMate {X Y : K.S} (f : Y ⟶ X) (z : K.fib.obj (Xᘁ)) (v : K.fib.obj Y) :
    fibreCap (F := K.fib) (ε_ X (Xᘁ)) z (K.fib.map f v) =
      fibreCap (F := K.fib) (ε_ Y (Yᘁ)) (K.fib.map (fᘁ) z) v := by
  have h : K.fib.obj (Xᘁ) ◁ K.fib.map f ≫ Functor.LaxMonoidal.μ K.fib (Xᘁ) X ≫
      K.fib.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η K.fib =
      K.fib.map (fᘁ) ▷ K.fib.obj Y ≫ Functor.LaxMonoidal.μ K.fib (Yᘁ) Y ≫
      K.fib.map (ε_ Y (Yᘁ)) ≫ Functor.OplaxMonoidal.η K.fib := by
    simp only [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← K.fib.map_comp_assoc, rightAdjointMate_comp_evaluation]
  exact congrArg (fun t : K.fib.obj (Xᘁ) ⊗ K.fib.obj Y ⟶ 𝟙_ (ModuleCat.{0} ℂ) => t (z ⊗ₜ[ℂ] v)) h

/-- The adjoint of the code category is the adjoint for the evaluation of conjugated vectors. -/
theorem fibreCap_map_adjoint {X Y : K.S} (f : X ⟶ Y) (u : K.fib.obj X) (v : K.fib.obj Y) :
    fibreCap (F := K.fib) (ε_ Y (Yᘁ)) (K.daggerFibre.vectors.conjugate Y (K.fib.map f u)) v =
      fibreCap (F := K.fib) (ε_ X (Xᘁ)) (K.daggerFibre.vectors.conjugate X u)
        (K.fib.map (K.daggerS.adjoint f) v) := by
  rw [K.daggerFibre.vectors.conjugate_map]
  exact (K.fibreCap_rightMate (K.daggerS.adjoint f) _ v).symm

/-- The fibre cap is additive in its left vector. -/
theorem fibreCap_sum_left {ι : Type} (s : Finset ι) {A B : K.S} (c : A ⊗ B ⟶ 𝟙_ K.S)
    (x : ι → K.fib.obj A) (v : K.fib.obj B) :
    fibreCap (F := K.fib) c (∑ i ∈ s, x i) v = ∑ i ∈ s, fibreCap (F := K.fib) c (x i) v := by
  change (Functor.LaxMonoidal.μ K.fib A B ≫ K.fib.map c ≫ Functor.OplaxMonoidal.η K.fib).hom
    ((∑ i ∈ s, x i) ⊗ₜ[ℂ] v) = _
  rw [TensorProduct.sum_tmul, map_sum]
  rfl

/-- The fibre cap is homogeneous in the cap. -/
theorem fibreCap_smul_left {A B : K.S} (c : A ⊗ B ⟶ 𝟙_ K.S) (r : ℂ) (x : K.fib.obj A)
    (v : K.fib.obj B) :
    fibreCap (F := K.fib) c (r • x) v = r * fibreCap (F := K.fib) c x v := by
  change (Functor.LaxMonoidal.μ K.fib A B ≫ K.fib.map c ≫ Functor.OplaxMonoidal.η K.fib).hom
    ((r • x) ⊗ₜ[ℂ] v) = _
  rw [← TensorProduct.smul_tmul', map_smul]
  rfl

/-- The fibre cap is homogeneous in its right vector. -/
theorem fibreCap_smul_right {A B : K.S} (c : A ⊗ B ⟶ 𝟙_ K.S) (r : ℂ) (x : K.fib.obj A)
    (v : K.fib.obj B) :
    fibreCap (F := K.fib) c x (r • v) = r * fibreCap (F := K.fib) c x v := by
  change (Functor.LaxMonoidal.μ K.fib A B ≫ K.fib.map c ≫ Functor.OplaxMonoidal.η K.fib).hom
    (x ⊗ₜ[ℂ] (r • v)) = _
  rw [TensorProduct.tmul_smul, map_smul]
  rfl

/-- The conjugation of the fibre is injective. -/
theorem conjugate_injective (A : K.S) : Function.Injective (K.daggerFibre.vectors.conjugate A) := by
  intro x y h
  have e : K.fib.map (adjointDoubleDualIso K.daggerS A).hom x =
      K.fib.map (adjointDoubleDualIso K.daggerS A).hom y := by
    rw [← K.daggerFibre.doubleVector, ← K.daggerFibre.doubleVector, h]
  have hm : Mono (K.fib.map (adjointDoubleDualIso K.daggerS A).hom) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp hm e

/-- The conjugation of the fibre is surjective. -/
theorem conjugate_surjective (A : K.S) : Function.Surjective (K.daggerFibre.vectors.conjugate A) := by
  intro y
  let e := adjointDoubleDualIso K.daggerS A
  refine ⟨K.fib.map e.inv (K.daggerFibre.vectors.conjugate (Aᘁ) y), ?_⟩
  apply K.conjugate_injective (Aᘁ)
  rw [K.daggerFibre.doubleVector]
  exact congrArg (fun t => ModuleCat.Hom.hom t (K.daggerFibre.vectors.conjugate (Aᘁ) y))
    (K.fib.mapIso e).inv_hom_id

/-- The evaluation of a conjugated vector on a point reads the conjugate coordinate. -/
theorem fibreCap_conjugate_point (x : K.fib.obj K.code) (b : K.Point) :
    fibreCap (F := K.fib) (ε_ K.code K.codeᘁ) (K.daggerFibre.vectors.conjugate K.code x) (K.point b) =
      star (K.point.repr x b) := by
  conv_lhs => rw [← K.point.sum_repr x]
  rw [map_sum, fibreCap_sum_left]
  simp only [map_smulₛₗ, fibreCap_smul_left, K.point_cap, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, starRingEnd_apply]

/-- Every vector of the fibre of the unit is its read times the unit vector. -/
theorem unit_vector (w : K.fib.obj (𝟙_ K.S)) :
    w = (Functor.OplaxMonoidal.η K.fib w : ℂ) • (Functor.LaxMonoidal.ε K.fib).hom 1 := by
  have e := congrArg (fun t => ModuleCat.Hom.hom t w) (Functor.Monoidal.η_ε K.fib)
  change (Functor.LaxMonoidal.ε K.fib).hom (Functor.OplaxMonoidal.η K.fib w) = w at e
  conv_lhs => rw [← e]
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The counit of the code reads one on every point. -/
theorem counit_point (a : K.Point) :
    Functor.OplaxMonoidal.η K.fib (K.fib.map (K.daggerS.adjoint K.unit) (K.point a)) = 1 := by
  set u := (Functor.LaxMonoidal.ε K.fib).hom 1
  have h := K.fibreCap_map_adjoint K.unit u (K.point a)
  set w := K.fib.map (K.daggerS.adjoint K.unit) (K.point a)
  have hunit : K.fib.map K.unit u = ∑ b, K.point b := K.unit_point
  have hw : w = (Functor.OplaxMonoidal.η K.fib w : ℂ) • u := K.unit_vector w
  rw [hunit, map_sum, fibreCap_sum_left] at h
  simp only [K.point_cap, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [hw, fibreCap_smul_right, K.unit_cap, mul_one] at h
  exact h.symm

/-- **The counit of the code is the unit vector on every point.** -/
theorem counit_point_vector (a : K.Point) :
    K.fib.map (K.daggerS.adjoint K.unit) (K.point a) = (Functor.LaxMonoidal.ε K.fib).hom 1 := by
  rw [K.unit_vector (K.fib.map (K.daggerS.adjoint K.unit) (K.point a)), K.counit_point, one_smul]

/-- The evaluation of the code on two points. -/
theorem fibreCap_codeCap (a b : K.Point) :
    fibreCap (F := K.fib) K.codeCap (K.point a) (K.point b) = if a = b then 1 else 0 := by
  have e : fibreCap (F := K.fib) K.codeCap (K.point a) (K.point b) =
      Functor.OplaxMonoidal.η K.fib (K.fib.map (K.daggerS.adjoint K.unit)
        ((Functor.LaxMonoidal.μ K.fib K.code K.code ≫ K.fib.map K.mul).hom
          (K.point a ⊗ₜ[ℂ] K.point b))) := by
    simp only [fibreCap, codeCap, Functor.map_comp]
    rfl
  rw [e, K.mul_point]
  split_ifs
  · exact K.counit_point a
  · simp

/-- **The bend carries each point to its conjugate.** -/
theorem codeDual_point (a : K.Point) :
    K.fib.map K.codeDual (K.point a) = K.daggerFibre.vectors.conjugate K.code (K.point a) := by
  obtain ⟨x, hx⟩ := K.conjugate_surjective K.code (K.fib.map K.codeDual (K.point a))
  rw [← hx]
  congr 1
  apply K.point.ext_elem
  intro b
  have h := K.fibreCap_conjugate_point x b
  rw [hx, fibreCap_whiskerRight, codeDual_evaluation, fibreCap_codeCap] at h
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  have h' := congrArg star h
  rw [star_star] at h'
  rw [← h']
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- **The transported evaluation after the bend** is the code's evaluation `η_K† ∘ μ_K` through
the unitary code iso. -/
theorem codeDual_cap :
    ((centralImage K.J).map K.codeDual ▷ (centralImage K.J).obj K.code) ≫
        transportedCap (I := centralImage K.J) (ε_ K.code K.codeᘁ) =
      (K.codeIso.hom ⊗ₘ K.codeIso.hom) ≫ mulRange Φ Kin ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin) := by
  have hu : K.codeIso.hom ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin) =
      (centralImage K.J).map (K.daggerS.adjoint K.unit) ≫ Functor.OplaxMonoidal.η (centralImage K.J) := by
    rw [← K.unit_real, Φ.rangeDagger.adjoint_comp, Φ.rangeDagger.adjoint_comp, K.codeIso_unitary,
      K.daggerFibre.preserves, K.daggerFibre.unitUnitary, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% K.mul_real, hu]
  simp only [transportedCap, Functor.LaxMonoidal.μ_natural_left_assoc]
  rw [← (centralImage K.J).map_comp_assoc, codeDual_evaluation, codeCap, Functor.map_comp,
    Category.assoc]
  rfl

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
