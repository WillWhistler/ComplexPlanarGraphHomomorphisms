module

public import SymPlGH.Evaluation.Odd.Fine.RangeTwist
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Words
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan

/-!
# Range Frobenius algebras from the dagger Karoubi envelope and on words over an alphabet (Section 15)

Lemma 15.16 (the twisted vacuum `C_0 = A_0 ⊗_τ D_0`, special with its product and unit),
Section 15 (the twisted tensor product of two special algebras is special), Lemma 15.17 (a code
given on a word over the alphabet of the cell).

* `RangeFrobenius.ofKaroubi`: **a special dagger Frobenius algebra of the dagger Karoubi envelope is a range Frobenius
  algebra of its underlying object**, with the projection of its object and its underlying product and unit; the laws
  are those of the envelope with the cut on the passive legs (`karoubi_mul_assoc_cut`, `karoubi_unit_mul_cut`,
  `karoubi_mul_unit_cut`, `karoubi_frobenius_cut`), written on the underlying object (`RangeFrobenius.ofCut`'s
  lemmas);
* `RangeFrobenius.toAWords`: a range Frobenius algebra on the reading of a word over an alphabet is one on the word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeFrobenius

/-! ### The underlying maps of a Frobenius algebra of the dagger Karoubi envelope -/

section Karoubi

variable {D : MonoidalDagger C} (A : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger D))

/-- The underlying product reads its inputs on the range. -/
theorem karoubi_tensor_mul : (A.obj.obj.p ⊗ₘ A.obj.obj.p) ≫ A.mul.hom.f = A.mul.hom.f :=
  Karoubi.p_comp A.mul.hom

/-- The underlying product lands in the range. -/
theorem karoubi_mul_proj : A.mul.hom.f ≫ A.obj.obj.p = A.mul.hom.f :=
  Karoubi.comp_p A.mul.hom

/-- The underlying unit lands in the range. -/
theorem karoubi_unit_proj : A.unit.hom.f ≫ A.obj.obj.p = A.unit.hom.f :=
  Karoubi.comp_p A.unit.hom

/-- The associativity of the envelope with the cut on the passive legs. -/
theorem karoubi_mul_assoc_cut :
    (A.mul.hom.f ⊗ₘ A.obj.obj.p) ≫ A.mul.hom.f =
      (α_ A.obj.obj.X A.obj.obj.X A.obj.obj.X).hom ≫ (A.obj.obj.p ⊗ₘ A.mul.hom.f) ≫ A.mul.hom.f := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) A.mul_assoc
  change (A.mul.hom.f ⊗ₘ A.obj.obj.p) ≫ A.mul.hom.f =
    (((A.obj.obj.p ⊗ₘ A.obj.obj.p) ⊗ₘ A.obj.obj.p) ≫ (α_ A.obj.obj.X A.obj.obj.X A.obj.obj.X).hom) ≫
      (A.obj.obj.p ⊗ₘ A.mul.hom.f) ≫ A.mul.hom.f at h
  rw [h, Category.assoc, MonoidalCategory.associator_naturality_assoc, ← Category.assoc
    (A.obj.obj.p ⊗ₘ (A.obj.obj.p ⊗ₘ A.obj.obj.p)), tensorHom_comp_tensorHom, A.obj.obj.idem, karoubi_tensor_mul]

/-- The left unit law of the envelope with the cut on the passive leg. -/
theorem karoubi_unit_mul_cut :
    (λ_ A.obj.obj.X).inv ≫ (A.unit.hom.f ⊗ₘ A.obj.obj.p) ≫ A.mul.hom.f = A.obj.obj.p := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) A.unit_mul
  change (A.obj.obj.p ≫ (λ_ A.obj.obj.X).inv) ≫ (A.unit.hom.f ⊗ₘ A.obj.obj.p) ≫ A.mul.hom.f = A.obj.obj.p at h
  refine Eq.trans ?_ h
  rw [MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, ← MonoidalCategory.id_tensorHom,
    ← Category.assoc (𝟙 _ ⊗ₘ A.obj.obj.p), tensorHom_comp_tensorHom, Category.id_comp, A.obj.obj.idem]

/-- The right unit law of the envelope with the cut on the passive leg. -/
theorem karoubi_mul_unit_cut :
    (ρ_ A.obj.obj.X).inv ≫ (A.obj.obj.p ⊗ₘ A.unit.hom.f) ≫ A.mul.hom.f = A.obj.obj.p := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) A.mul_unit
  change (A.obj.obj.p ≫ (ρ_ A.obj.obj.X).inv) ≫ (A.obj.obj.p ⊗ₘ A.unit.hom.f) ≫ A.mul.hom.f = A.obj.obj.p at h
  refine Eq.trans ?_ h
  rw [MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, ← MonoidalCategory.tensorHom_id,
    ← Category.assoc (A.obj.obj.p ⊗ₘ 𝟙 _), tensorHom_comp_tensorHom, Category.id_comp, A.obj.obj.idem]

/-- The special law of the envelope on the underlying object. -/
theorem karoubi_special : D.adjoint A.mul.hom.f ≫ A.mul.hom.f = A.obj.obj.p :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) A.special

/-- The Frobenius law of the envelope with the cut on the passive legs. -/
theorem karoubi_frobenius_cut :
    (A.obj.obj.p ⊗ₘ D.adjoint A.mul.hom.f) ≫ (α_ A.obj.obj.X A.obj.obj.X A.obj.obj.X).inv ≫
        (A.mul.hom.f ⊗ₘ A.obj.obj.p) = A.mul.hom.f ≫ D.adjoint A.mul.hom.f := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) A.frobenius
  change (A.obj.obj.p ⊗ₘ D.adjoint A.mul.hom.f) ≫
      ((A.obj.obj.p ⊗ₘ (A.obj.obj.p ⊗ₘ A.obj.obj.p)) ≫ (α_ A.obj.obj.X A.obj.obj.X A.obj.obj.X).inv) ≫
        (A.mul.hom.f ⊗ₘ A.obj.obj.p) = A.mul.hom.f ≫ D.adjoint A.mul.hom.f at h
  have hp : D.adjoint A.obj.obj.p = A.obj.obj.p := A.obj.property
  have hadj : D.adjoint A.mul.hom.f ≫ (A.obj.obj.p ⊗ₘ A.obj.obj.p) = D.adjoint A.mul.hom.f := by
    have e := congrArg D.adjoint (karoubi_tensor_mul A)
    rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, hp] at e
    exact e
  refine Eq.trans ?_ h
  rw [Category.assoc (A.obj.obj.p ⊗ₘ (A.obj.obj.p ⊗ₘ A.obj.obj.p)),
    ← Category.assoc (A.obj.obj.p ⊗ₘ D.adjoint A.mul.hom.f) (A.obj.obj.p ⊗ₘ (A.obj.obj.p ⊗ₘ A.obj.obj.p)),
    tensorHom_comp_tensorHom, A.obj.obj.idem, hadj]

/-- **The range Frobenius algebra of a special dagger Frobenius algebra of the dagger Karoubi envelope** (Section 15
read on the underlying object): the projection of its object, its underlying product and unit. -/
def ofKaroubi : RangeFrobenius D A.obj.obj.X where
  e := A.obj.obj.p
  e_idem := A.obj.obj.idem
  e_adj := A.obj.property
  mul := A.mul.hom.f
  mul_supp := by rw [karoubi_mul_proj, karoubi_tensor_mul]
  unit := A.unit.hom.f
  unit_supp := karoubi_unit_proj A
  mul_assoc := mul_assoc_of_cut A.obj.obj.idem (karoubi_tensor_mul A) (karoubi_mul_assoc_cut A)
  unit_mul := unit_mul_of_cut A.obj.obj.idem (karoubi_tensor_mul A) (karoubi_unit_mul_cut A)
  mul_unit := mul_unit_of_cut A.obj.obj.idem (karoubi_tensor_mul A) (karoubi_mul_unit_cut A)
  special := karoubi_special A
  frobenius := frobenius_of_cut A.obj.obj.idem (karoubi_tensor_mul A) A.obj.property (karoubi_frobenius_cut A)

end Karoubi

/-! ### The underlying maps of the twisted product of two range Frobenius algebras -/

section Twisted

variable {D : MonoidalDagger C} {HR HL : C} (AR : RangeFrobenius D HR) (AL : RangeFrobenius D HL)
  {x : HL ⊗ HR ⟶ HR ⊗ HL} (comm : (AL.e ⊗ₘ AR.e) ≫ x = x ≫ (AR.e ⊗ₘ AL.e))

/-- **The underlying product of the twisted product of two range Frobenius algebras**: the twist of the inputs,
cut by the projections, followed by the two products. -/
theorem twistedMul_underlying :
    (Fine.twistedMul AR.rFrob AL.rFrob (AR.rangeTwist AL comm)).hom.f =
      (((AR.e ⊗ₘ AL.e) ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HR HL (HR ⊗ HL)).hom) ≫
        (AR.e ⊗ₘ (((AL.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HL HR HL).inv) ≫ (((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AL.e) ≫
          (((AR.e ⊗ₘ AL.e) ⊗ₘ AL.e) ≫ (α_ HR HL HL).hom))) ≫
        ((AR.e ⊗ₘ (AR.e ⊗ₘ (AL.e ⊗ₘ AL.e))) ≫ (α_ HR HR (HL ⊗ HL)).inv) ≫ (AR.mul ⊗ₘ AL.mul) := by
  change ((((AR.e ⊗ₘ AL.e) ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HR HL (HR ⊗ HL)).hom) ≫
      ((AR.e ⊗ₘ (((AL.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HL HR HL).inv) ≫ (((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AL.e) ≫
        (((AR.e ⊗ₘ AL.e) ⊗ₘ AL.e) ≫ (α_ HR HL HL).hom))) ≫
      ((AR.e ⊗ₘ (AR.e ⊗ₘ (AL.e ⊗ₘ AL.e))) ≫ (α_ HR HR (HL ⊗ HL)).inv))) ≫ (AR.mul ⊗ₘ AL.mul) = _
  simp only [Category.assoc]

/-- The underlying unit of the twisted product of two range Frobenius algebras. -/
theorem twistedUnit_underlying :
    (Fine.twistedUnit AR.rFrob AL.rFrob).hom.f = (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ (AR.unit ⊗ₘ AL.unit) :=
  rfl

variable (act : ActualClass D)

private theorem tensorHom_actual {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f ∈ act.actual)
    (hg : g ∈ act.actual) : f ⊗ₘ g ∈ act.actual := by
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ hf) (act.whiskerLeft_mem _ hg)

/-- **The underlying product of the twisted product is actual** when the projections, the products and the crossing
are. -/
theorem twistedMul_actual (heR : AR.e ∈ act.actual) (heL : AL.e ∈ act.actual) (hmR : AR.mul ∈ act.actual)
    (hmL : AL.mul ∈ act.actual) (hx : x ∈ act.actual) :
    (Fine.twistedMul AR.rFrob AL.rFrob (AR.rangeTwist AL comm)).hom.f ∈ act.actual := by
  rw [twistedMul_underlying]
  have hRL := tensorHom_actual act heR heL
  have hLR := tensorHom_actual act heL heR
  exact act.comp_mem (act.comp_mem (tensorHom_actual act hRL hRL) (act.associator_mem _ _ _))
    (act.comp_mem (tensorHom_actual act heR (act.comp_mem (act.comp_mem (tensorHom_actual act heL hRL)
      (ActualClass.associator_inv_mem (act := act) _ _ _)) (act.comp_mem
        (tensorHom_actual act (act.comp_mem hLR hx) heL)
        (act.comp_mem (tensorHom_actual act hRL heL) (act.associator_mem _ _ _)))))
      (act.comp_mem (act.comp_mem (tensorHom_actual act heR (tensorHom_actual act heR (tensorHom_actual act heL heL)))
        (ActualClass.associator_inv_mem (act := act) _ _ _)) (tensorHom_actual act hmR hmL)))

/-- **The underlying unit of the twisted product is actual** when the two units are. -/
theorem twistedUnit_actual (huR : AR.unit ∈ act.actual) (huL : AL.unit ∈ act.actual) :
    (Fine.twistedUnit AR.rFrob AL.rFrob).hom.f ∈ act.actual := by
  rw [twistedUnit_underlying]
  exact act.comp_mem (act.comp_mem (act.id_mem _) (ActualClass.leftUnitor_inv_mem (act := act) _))
    (tensorHom_actual act huR huL)

end Twisted

/-! ### On the words over an alphabet -/

section Words

variable {D : MonoidalDagger C} {L : Type} {f : L → C}

/-- **A range Frobenius algebra on the reading of a word over an alphabet is one on the word.** -/
def toAWords (U : Detectors.Alpha.AWords f) (B : RangeFrobenius D (Detectors.Alpha.aread f U)) :
    RangeFrobenius (Detectors.Alpha.AWords.dagger D f) U where
  e := InducedCategory.homMk B.e
  e_idem := InducedCategory.hom_ext B.e_idem
  e_adj := InducedCategory.hom_ext B.e_adj
  mul := InducedCategory.homMk B.mul
  mul_supp := InducedCategory.hom_ext B.mul_supp
  unit := InducedCategory.homMk B.unit
  unit_supp := InducedCategory.hom_ext B.unit_supp
  mul_assoc := InducedCategory.hom_ext B.mul_assoc
  unit_mul := InducedCategory.hom_ext B.unit_mul
  mul_unit := InducedCategory.hom_ext B.mul_unit
  special := InducedCategory.hom_ext B.special
  frobenius := InducedCategory.hom_ext B.frobenius

/-- The product on the word is actual when the product on its reading is. -/
theorem toAWords_mul_mem (act : ActualClass D) (U : Detectors.Alpha.AWords f)
    (B : RangeFrobenius D (Detectors.Alpha.aread f U)) (h : B.mul ∈ act.actual) :
    (toAWords U B).mul.hom ∈ act.actual :=
  h

end Words

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
