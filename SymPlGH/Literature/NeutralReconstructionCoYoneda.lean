module

public import SymPlGH.Literature.CompactOpeningCoend
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Represented hom spaces in the neutral opening

A right dual turns the balanced coefficients from `X` to `Y` into
morphisms to `Y ⊗ Xᘁ`. When that object is represented in the full
sector category, the coend gives its fibre. A parity character gives
vanishing when all sector objects face the opposite parity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC uF

variable {S : Type uS} [Category.{vS} S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable {I : S ⥤ C} {F : S ⥤ ModuleCat.{uF} ℂ} {X Y D : C} [ExactPairing X D]

section LinearMate

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The right mate of the ambient coefficient, as a linear equivalence. -/
def rightMate (W : C) : (W ⊗ X ⟶ Y) ≃ₗ[ℂ] (W ⟶ Y ⊗ D) where
  __ := tensorRightHomEquiv W X D Y
  map_add' f g := by
    simp only [tensorRightHomEquiv, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  map_smul' r f := by
    simp only [tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, RingHom.id_apply]

/-- Right mates are natural under precomposition. -/
theorem rightMate_precomp {W W' : C} (a : W ⟶ W') (s : W' ⊗ X ⟶ Y) :
    rightMate (D := D) W (a ▷ X ≫ s) = a ≫ rightMate W' s := by
  apply (rightMate (X := X) (Y := Y) (D := D) W).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change a ▷ X ≫ s = (tensorRightHomEquiv W X D Y).symm (a ≫ (tensorRightHomEquiv W' X D Y) s)
  rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

section Represented

variable [Preadditive S] [Linear ℂ S] [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ]
variable [F.Additive] [F.Linear ℂ]
variable {T : S}

/-- The retract of a right-mate target through which every map from a
sector object factors. The complement contributes no coend coefficient. -/
structure RightMateRepresentation (I : S ⥤ C) (T : S) (Z : C) where
  into : I.obj T ⟶ Z
  out : Z ⟶ I.obj T
  split : into ≫ out = 𝟙 (I.obj T)
  covers : ∀ {A : S} (a : I.obj A ⟶ Z), (a ≫ out) ≫ into = a

namespace RightMateRepresentation

/-- A representing isomorphism is the special case with no complement. -/
def ofIso {Z : C} (e : I.obj T ≅ Z) : RightMateRepresentation I T Z where
  into := e.hom
  out := e.inv
  split := e.hom_inv_id
  covers a := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (r : RightMateRepresentation I T (Y ⊗ D))

/-- Read a coefficient by its right mate in the full sector category. -/
def coefficient (A : S) : (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (A ⟶ T) where
  toFun s := I.preimage (rightMate (I.obj A) s ≫ r.out)
  map_add' s t := I.map_injective (by
    simp only [I.map_preimage, I.map_add, map_add, Preadditive.add_comp])
  map_smul' r s := I.map_injective (by
    simp only [I.map_preimage, I.map_smul, map_smul, Linear.smul_comp, RingHom.id_apply])

/-- The image of a coefficient under `I` is the right mate of `s` followed by `r.out`. -/
theorem map_coefficient (A : S) (s : I.obj A ⊗ X ⟶ Y) :
    I.map (r.coefficient A s) = rightMate (I.obj A) s ≫ r.out := I.map_preimage _

private theorem coefficient_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) :
    r.coefficient A ((I.map a ▷ X) ≫ s) = a ≫ r.coefficient B s := by
  apply I.map_injective
  rw [I.map_comp, map_coefficient, map_coefficient, rightMate_precomp, Category.assoc]

/-- The coefficient whose right mate is the representing inclusion. -/
def universal : I.obj T ⊗ X ⟶ Y := (rightMate (I.obj T)).symm r.into

theorem coefficient_universal : r.coefficient T (r.universal (X := X)) = 𝟙 T := by
  apply I.map_injective
  rw [map_coefficient, universal, LinearEquiv.apply_symm_apply, r.split, I.map_id]

theorem coefficient_recover (A : S) (s : I.obj A ⊗ X ⟶ Y) :
    (I.map (r.coefficient A s) ▷ X) ≫ r.universal = s := by
  apply (rightMate (X := X) (Y := Y) (D := D) (I.obj A)).injective
  rw [rightMate_precomp, map_coefficient, universal, LinearEquiv.apply_symm_apply, r.covers]

def family (A : S) : (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ]
    (F.obj A : Type uF) →ₗ[ℂ] (F.obj T : Type uF) :=
  ModuleCat.homLinearEquiv.toLinearMap ∘ₗ F.mapLinearMap ℂ ∘ₗ r.coefficient A

theorem family_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (v : F.obj A) :
    r.family (F := F) A ((I.map a ▷ X) ≫ s) v = r.family B s (F.map a v) := by
  change F.map (r.coefficient A ((I.map a ▷ X) ≫ s)) v = F.map (r.coefficient B s) (F.map a v)
  rw [coefficient_balance, F.map_comp, ConcreteCategory.comp_apply]

def read : Hom I F X Y →ₗ[ℂ] (F.obj T : Type uF) := lift r.family r.family_balance

@[simp]
theorem read_of (A : S) (s : I.obj A ⊗ X ⟶ Y) (v : F.obj A) :
    r.read (of A s v) = F.map (r.coefficient A s) v :=
  lift_of _ _ _ _ _

/-- The opened Hom space is the fibre of the representing retract. -/
def homEquiv : Hom I F X Y ≃ₗ[ℂ] (F.obj T : Type uF) where
  __ := r.read
  invFun := of T r.universal
  left_inv f := by
    change of T r.universal (r.read f) = f
    induction f using hom_induction with
    | zero => simp
    | add f g hf hg => rw [map_add, of_add_right, hf, hg]
    | pure A s v => rw [read_of, ← of_balance, coefficient_recover]
  right_inv v := by
    change r.read (of T r.universal v) = v
    rw [read_of, coefficient_universal, F.map_id, ConcreteCategory.id_apply]

/-- The hom equivalence sends the pure element `of A s v` to `F.map (r.coefficient A s) v`. -/
@[simp]
theorem homEquiv_of (A : S) (s : I.obj A ⊗ X ⟶ Y) (v : F.obj A) :
    r.homEquiv (of A s v) = F.map (r.coefficient A s) v := r.read_of A s v

end RightMateRepresentation

variable (e : I.obj T ≅ Y ⊗ D)

/-- Read a coefficient through the given representing isomorphism. -/
def representedCoefficient (A : S) : (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (A ⟶ T) :=
  (RightMateRepresentation.ofIso e).coefficient A

/-- The coefficient whose right mate is the representing isomorphism. -/
def universalCoefficient : I.obj T ⊗ X ⟶ Y := (RightMateRepresentation.ofIso e).universal

/-- A represented neutral-opening Hom space is the fibre of its representing object. -/
def representedHomEquiv : Hom I F X Y ≃ₗ[ℂ] (F.obj T : Type uF) :=
  (RightMateRepresentation.ofIso e).homEquiv

/-- The represented hom equivalence sends the pure element `of A s v` to `F.map
    (representedCoefficient e A s) v`. -/
@[simp]
theorem representedHomEquiv_of (A : S) (s : I.obj A ⊗ X ⟶ Y) (v : F.obj A) :
    representedHomEquiv e (of A s v) = F.map (representedCoefficient e A s) v :=
  (RightMateRepresentation.ofIso e).homEquiv_of A s v

/-- The inverse of the represented hom equivalence sends `v` to the pure element of `v` at the
    representing object with the universal coefficient. -/
@[simp]
theorem representedHomEquiv_symm_apply (v : F.obj T) : (representedHomEquiv (F := F) (X := X) e).symm v =
    of T (universalCoefficient e) v := rfl

end Represented

/-- If all right mates into `Y ⊗ D` vanish, the corresponding opening
has the zero hom space. -/
theorem subsingleton_hom_of_rightMate_zero (zero : ∀ (A : S) (s : I.obj A ⟶ Y ⊗ D), s = 0) :
    Subsingleton (Hom I F X Y) := by
  have vanishes (f : Hom I F X Y) : f = 0 := by
    induction f using hom_induction with
    | zero => rfl
    | add f g hf hg => simp [hf, hg]
    | pure A s v =>
      have hs : s = 0 := (rightMate (I.obj A)).map_eq_zero_iff.mp (zero A (rightMate (I.obj A) s))
      rw [hs, of_zero_left]
  exact ⟨fun f g => (vanishes f).trans (vanishes g).symm⟩

end LinearMate

end SymPlGH.CompactOpening
