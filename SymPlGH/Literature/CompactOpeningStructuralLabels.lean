module

public import SymPlGH.Literature.CompactOpeningPointed
public import SymPlGH.Literature.CompactOpeningInvertibleUnitAction
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Finite resolutions and the structural label group

The labels are the units of the monoidal skeleton. This gives their
representatives, inverse and product isomorphisms, and the elementary
facts about finite resolutions used in the structural opening.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical

universe u v w uP vP

section FiniteResolutions

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An identity expressed as a finite sum through the indicated objects. -/
def FiniteResolution {I : Type w} (L : I → C) (X : C) : Prop :=
  ∃ (n : ℕ) (j : Fin n → I) (p : ∀ i, X ⟶ L (j i)) (e : ∀ i, L (j i) ⟶ X),
    ∑ i, p i ≫ e i = 𝟙 X

/-- A finite direct-sum decomposition with its inclusions and projections. -/
structure FiniteDecomposition {I : Type w} (L : I → C) (X : C) (n : ℕ) where
  label : Fin n → I
  into : ∀ i, L (label i) ⟶ X
  out : ∀ i, X ⟶ L (label i)
  diagonal : ∀ i, into i ≫ out i = 𝟙 _
  offDiagonal : ∀ i j, i ≠ j → into i ≫ out j = 0
  total : ∑ i, out i ≫ into i = 𝟙 X

/-- A direct sum in particular resolves the identity. -/
theorem FiniteDecomposition.resolution {I : Type w} {L : I → C} {X : C} {n : ℕ}
    (h : FiniteDecomposition L X n) : FiniteResolution L X :=
  ⟨n, h.label, h.out, h.into, h.total⟩

/-- A nonzero object has at least one summand in a finite decomposition. -/
theorem FiniteDecomposition.length_pos {I : Type w} {L : I → C} {X : C} {n : ℕ}
    (h : FiniteDecomposition L X n) (live : 𝟙 X ≠ 0) : 0 < n := by
  by_contra! hn
  have eq : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  exact live (by simpa using h.total.symm)

namespace FiniteResolution

variable {I : Type w} {L : I → C} {X Y : C}

/-- Enumerate a resolution indexed by a finite type. -/
theorem ofFintype {K : Type*} [Fintype K]
    (label : K → I) (p : ∀ k, X ⟶ L (label k)) (e : ∀ k, L (label k) ⟶ X)
    (total : ∑ k, p k ≫ e k = 𝟙 X) : FiniteResolution L X := by
  let order := (Fintype.equivFin K).symm
  exact ⟨_, label ∘ order, fun i => p (order i), fun i => e (order i),
    (Equiv.sum_comp order (fun i => p i ≫ e i)).trans total⟩

/-- A retract of a finitely resolved object has a resolution through the same labels. -/
theorem ofRetract (h : FiniteResolution L Y) (i : X ⟶ Y) (p : Y ⟶ X)
    (split : i ≫ p = 𝟙 X) : FiniteResolution L X := by
  obtain ⟨n, label, out, into, total⟩ := h
  refine ⟨n, label, fun k => i ≫ out k, fun k => into k ≫ p, ?_⟩
  simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] using
    (show i ≫ (∑ k, out k ≫ into k) ≫ p = 𝟙 X by rw [total, Category.id_comp, split])

/-- Replacing each label by an isomorphic object preserves the resolution. -/
theorem of_label_iso {J : Type*} {M : J → C} (h : FiniteResolution L X) (m : I → J)
    (iso : ∀ j, L j ≅ M (m j)) : FiniteResolution M X := by
  obtain ⟨n, j, p, e, total⟩ := h
  refine ⟨n, m ∘ j, fun k => p k ≫ (iso (j k)).hom, fun k => (iso (j k)).inv ≫ e k, ?_⟩
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using total

/-- Additive functors carry finite resolutions to finite resolutions. -/
theorem map {P : Type uP} [Category.{vP} P] [Preadditive P] (F : C ⥤ P) [F.Additive]
    (h : FiniteResolution L X) : FiniteResolution (F.obj ∘ L) (F.obj X) := by
  obtain ⟨n, j, p, e, total⟩ := h
  refine ⟨n, j, fun k => F.map (p k), fun k => F.map (e k), ?_⟩
  calc
    _ = F.map (∑ k, p k ≫ e k) := by rw [Functor.map_sum]; simp only [Functor.map_comp]
    _ = 𝟙 (F.obj X) := by rw [total]; exact F.map_id X

end FiniteResolution

variable [Linear ℂ C]

/-- A nonzero object whose endomorphisms are complex scalar identities. -/
structure ScalarSimple (X : C) : Prop where
  id_ne_zero : 𝟙 X ≠ 0
  scalar : ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X

namespace ScalarSimple

variable {X Y : C} (h : ScalarSimple X)

include h

/-- A finite resolution of a scalar-simple object has a term through which it retracts. -/
theorem retract_of_resolution {I : Type w} {L : I → C} (r : FiniteResolution L X) :
    ∃ (j : I) (i : X ⟶ L j) (p : L j ⟶ X), i ≫ p = 𝟙 X := by
  obtain ⟨n, j, p, e, total⟩ := r
  have positive : ∃ k, p k ≫ e k ≠ 0 := by
    by_contra! vanish
    exact h.id_ne_zero (by simpa [vanish] using total.symm)
  obtain ⟨k, hk⟩ := positive
  obtain ⟨c, hc⟩ := h.scalar (p k ≫ e k)
  have cLive : c ≠ 0 := fun z => hk (by simp [hc, z])
  exact ⟨j k, c⁻¹ • p k, e k, by rw [Linear.smul_comp, hc, smul_smul,
    inv_mul_cancel₀ cLive, one_smul]⟩

/-- A retract between scalar-simple objects is an isomorphism. -/
def isoOfRetract (k : ScalarSimple Y) (i : X ⟶ Y) (p : Y ⟶ X) (split : i ≫ p = 𝟙 X) : X ≅ Y where
  hom := i
  inv := p
  hom_inv_id := split
  inv_hom_id := by
    obtain ⟨c, hc⟩ := k.scalar (p ≫ i)
    have hid : 𝟙 X = c • 𝟙 X := calc
      𝟙 X = i ≫ (p ≫ i) ≫ p := by simp [← Category.assoc, split]
      _ = c • 𝟙 X := by simp [hc, Linear.comp_smul, Linear.smul_comp, split]
    have cOne : c = 1 := smul_left_injective ℂ h.id_ne_zero
      (by simpa only [one_smul] using hid.symm)
    simpa [cOne] using hc

end ScalarSimple
end FiniteResolutions

section InvertibleObjects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Isomorphism classes of two-sided tensor-invertible objects. -/
abbrev InvertibleLabel (C : Type u) [Category.{v} C] [MonoidalCategory C] := (Skeleton C)ˣ

namespace InvertibleLabel

/-- A representative of the given invertible class. -/
noncomputable def obj (a : InvertibleLabel C) : C := (fromSkeleton C).obj a.val

/-- The skeleton class of a label object is the label. -/
@[simp] theorem class_obj (a : InvertibleLabel C) : toSkeleton a.obj = a.val :=
  toSkeleton_fromSkeleton_obj _

/-- The tensor of representatives represents the product label. -/
noncomputable def tensorIso (a b : InvertibleLabel C) : a.obj ⊗ b.obj ≅ (a * b).obj :=
  Skeleton.isoOfEq (by rw [Skeleton.toSkeleton_tensorObj, class_obj, class_obj, class_obj]; rfl)

/-- The identity label represents the tensor unit. -/
noncomputable def unitIso : (1 : InvertibleLabel C).obj ≅ 𝟙_ C :=
  Skeleton.isoOfEq (by rw [class_obj, ← Skeleton.one_eq]; rfl)

/-- The inverse label represents a two-sided tensor inverse. -/
noncomputable def inverse (a : InvertibleLabel C) : TensorInverse a.obj where
  inverse := a⁻¹.obj
  tensorInverseIso := tensorIso a a⁻¹ ≪≫ eqToIso (congrArg obj (mul_inv_cancel a)) ≪≫ unitIso
  inverseTensorIso := tensorIso a⁻¹ a ≪≫ eqToIso (congrArg obj (inv_mul_cancel a)) ≪≫ unitIso

/-- An object equipped with a tensor inverse determines a label. -/
noncomputable def ofTensorInverse {X : C} (h : TensorInverse X) : InvertibleLabel C where
  val := toSkeleton X
  inv := toSkeleton h.inverse
  val_inv := (Skeleton.toSkeleton_tensorObj X h.inverse).symm.trans
    (congr_toSkeleton_of_iso h.tensorInverseIso)
  inv_val := (Skeleton.toSkeleton_tensorObj h.inverse X).symm.trans
    (congr_toSkeleton_of_iso h.inverseTensorIso)

/-- The class of an invertible object has that object as representative up to isomorphism. -/
noncomputable def ofTensorInverseIso {X : C} (h : TensorInverse X) : X ≅ (ofTensorInverse h).obj :=
  (fromSkeletonToSkeletonIso X).symm

/-- Invertible labels are equal exactly when their representatives are isomorphic. -/
theorem eq_iff_iso {a b : InvertibleLabel C} : a = b ↔ Nonempty (a.obj ≅ b.obj) := by
  constructor
  · rintro rfl
    exact ⟨Iso.refl _⟩
  · rintro ⟨iso⟩
    exact Units.ext (by simpa using congr_toSkeleton_of_iso iso)

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Tensor-invertible objects are scalar-simple whenever the tensor unit is. -/
theorem scalarSimple_of_tensorInverse {X : C} (h : TensorInverse X)
    (unit : ScalarSimple (𝟙_ C)) : ScalarSimple X := by
  let F := rightUnitEndAlgEquiv h
  have scalar (c : ℂ) : F (c • 1) = c • 1 := by rw [map_smul, map_one]
  refine ⟨?_, fun f => ?_⟩
  · intro z
    apply unit.id_ne_zero
    have eq : (1 : End X) = 0 := End.ext z
    have eq' : F 1 = F 0 := by rw [map_one, map_zero, eq]
    exact congrArg End.asHom (F.injective eq')
  · obtain ⟨u, hu⟩ := F.surjective (End.of f)
    obtain ⟨c, hc⟩ := unit.scalar u.asHom
    refine ⟨c, ?_⟩
    have eq : u = c • 1 := End.ext hc
    rw [eq, scalar] at hu
    exact (congrArg End.asHom hu).symm

end InvertibleLabel

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The second bend of a coevaluation, into the endomorphisms of its left leg. -/
def unitPairHomLeft (A D : C) [ExactPairing D A] : (𝟙_ C ⟶ D ⊗ A) ≃ₗ[ℂ] (D ⟶ D) where
  toFun f := (λ_ D).inv ≫ (tensorRightHomEquiv (𝟙_ C) D A D).symm f
  invFun f := tensorRightHomEquiv (𝟙_ C) D A D ((λ_ D).hom ≫ f)
  left_inv f := by simp only [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  right_inv f := by simp only [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  map_add' f g := by simp [tensorRightHomEquiv, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by simp [tensorRightHomEquiv]

/-- The left unit pair map of the coevaluation is the identity. -/
@[simp]
theorem unitPairHomLeft_coevaluation (A D : C) [ExactPairing D A] :
    unitPairHomLeft A D (η_ D A) = 𝟙 D := by
  have h := tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight
    (Y := D) (Y' := A) (Z := D) (𝟙 D)
  simp only [id_whiskerRight, Category.comp_id] at h
  change (λ_ D).inv ≫ (tensorRightHomEquiv _ _ _ _).symm (η_ D A) = 𝟙 D
  rw [h, Iso.inv_hom_id]

/-- A dual of a scalar-simple object is scalar-simple. -/
theorem ScalarSimple.ofExactPairing {A D : C} [ExactPairing D A]
    (h : ScalarSimple A) : ScalarSimple D := by
  let e := (unitPairHom A A D).symm.trans (unitPairHomLeft A D)
  have onId : e (𝟙 A) = 𝟙 D := by
    change (unitPairHomLeft A D) ((unitPairHom A A D).symm (𝟙 A)) = 𝟙 D
    rw [← unitPairHom_coevaluation A D]
    simp only [LinearEquiv.symm_apply_apply, unitPairHomLeft_coevaluation]
  refine ⟨fun z => h.id_ne_zero (e.injective (by rw [onId, map_zero, z])), fun f => ?_⟩
  obtain ⟨g, rfl⟩ := e.surjective f
  obtain ⟨c, rfl⟩ := h.scalar g
  exact ⟨c, by rw [map_smul, onId]⟩

end InvertibleObjects
end SymPlGH.CompactOpening
