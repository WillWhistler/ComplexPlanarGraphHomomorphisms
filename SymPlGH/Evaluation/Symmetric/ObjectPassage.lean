module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# Maps passed by an object

See Section 17. In a monoidal category, let an object `X`
carry passages `bP : X ⊗ P ≅ P ⊗ X` past some objects. A map `f : P ⟶ Q` is passed when
`(X ◁ f) ≫ bQ = bP ≫ (f ▷ X)` (`Passes`). Passed maps are closed under composition, sums, scalars,
tensor products for the hexagon passages (`tensorPassage`), and adjoints when the passages are
unitary. In the passing object: a retract of an object passing `f` passes `f` when the retraction
maps commute with the passages, a tensor product of two objects passing `f` passes it with the
hexagon passage (`leftTensorPassage`), and the unit passes every map through the unitors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map is passed by `X` for the given passages of its source and target. -/
def Passes (X : C) {P Q : C} (bP : X ⊗ P ≅ P ⊗ X) (bQ : X ⊗ Q ≅ Q ⊗ X) (f : P ⟶ Q) : Prop :=
  (X ◁ f) ≫ bQ.hom = bP.hom ≫ (f ▷ X)

/-- The passage past a tensor product by the hexagon. -/
def tensorPassage (X : C) {P Q : C} (bP : X ⊗ P ≅ P ⊗ X) (bQ : X ⊗ Q ≅ Q ⊗ X) :
    X ⊗ (P ⊗ Q) ≅ (P ⊗ Q) ⊗ X :=
  (α_ X P Q).symm ≪≫ whiskerRightIso bP Q ≪≫ α_ P X Q ≪≫ whiskerLeftIso P bQ ≪≫ (α_ P Q X).symm

/-- The passage of a tensor product of two objects by the hexagon. -/
def leftTensorPassage {X X' P : C} (bP : X ⊗ P ≅ P ⊗ X) (bP' : X' ⊗ P ≅ P ⊗ X') :
    (X ⊗ X') ⊗ P ≅ P ⊗ (X ⊗ X') :=
  α_ X X' P ≪≫ whiskerLeftIso X bP' ≪≫ (α_ X P X').symm ≪≫ whiskerRightIso bP X' ≪≫ α_ P X X'

/-- The passage of the unit through the unitors. -/
def unitPassage (P : C) : 𝟙_ C ⊗ P ≅ P ⊗ 𝟙_ C := λ_ P ≪≫ (ρ_ P).symm

section Closure

variable {X : C}

/-- Maps passed by an object compose. -/
theorem passes_comp {P Q R : C} {bP : X ⊗ P ≅ P ⊗ X} {bQ : X ⊗ Q ≅ Q ⊗ X} {bR : X ⊗ R ≅ R ⊗ X}
    {f : P ⟶ Q} {g : Q ⟶ R} (hf : Passes X bP bQ f) (hg : Passes X bQ bR g) :
    Passes X bP bR (f ≫ g) := by
  unfold Passes at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, reassoc_of% hf, comp_whiskerRight]

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {P Q : C} {bP : X ⊗ P ≅ P ⊗ X}
  {bQ : X ⊗ Q ≅ Q ⊗ X}

/-- Maps passed by an object are closed under sums. -/
theorem passes_add {f g : P ⟶ Q} (hf : Passes X bP bQ f) (hg : Passes X bP bQ g) :
    Passes X bP bQ (f + g) := by
  unfold Passes at *
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- The zero map is passed by every object. -/
theorem passes_zero : Passes X bP bQ (0 : P ⟶ Q) := by
  unfold Passes
  rw [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
    Limits.zero_comp, Limits.comp_zero]

/-- Maps passed by an object are closed under scalar multiples. -/
theorem passes_smul [Linear ℂ C] [MonoidalLinear ℂ C] (c : ℂ) {f : P ⟶ Q}
    (hf : Passes X bP bQ f) : Passes X bP bQ (c • f) := by
  unfold Passes at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

end Linear

/-- **Tensor products of passed maps are passed** by the hexagon passages. -/
theorem passes_tensor {P Q P' Q' : C} {bP : X ⊗ P ≅ P ⊗ X} {bQ : X ⊗ Q ≅ Q ⊗ X}
    {bP' : X ⊗ P' ≅ P' ⊗ X} {bQ' : X ⊗ Q' ≅ Q' ⊗ X} {f : P ⟶ Q} {g : P' ⟶ Q'}
    (hf : Passes X bP bQ f) (hg : Passes X bP' bQ' g) :
    Passes X (tensorPassage X bP bP') (tensorPassage X bQ bQ') (f ⊗ₘ g) := by
  unfold Passes at hf hg ⊢
  simp only [tensorPassage, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have s1 : (X ◁ (f ⊗ₘ g)) ≫ (α_ X Q Q').inv = (α_ X P P').inv ≫ ((X ◁ f) ⊗ₘ g) := by
    rw [← id_tensorHom, associator_inv_naturality, id_tensorHom]
  have s2 : ((X ◁ f) ⊗ₘ g) ≫ (bQ.hom ▷ Q') = (bP.hom ▷ P') ≫ ((f ▷ X) ⊗ₘ g) := by
    calc ((X ◁ f) ⊗ₘ g) ≫ (bQ.hom ▷ Q') = ((X ◁ f ≫ bQ.hom) ⊗ₘ g) := by
          rw [← tensorHom_id bQ.hom Q', tensorHom_comp_tensorHom, Category.comp_id]
      _ = ((bP.hom ≫ f ▷ X) ⊗ₘ g) := by rw [hf]
      _ = (bP.hom ▷ P') ≫ ((f ▷ X) ⊗ₘ g) := by
          rw [← tensorHom_id bP.hom P', tensorHom_comp_tensorHom, Category.id_comp]
  have s3 : ((f ▷ X) ⊗ₘ g) ≫ (α_ Q X Q').hom = (α_ P X P').hom ≫ (f ⊗ₘ (X ◁ g)) := by
    rw [← tensorHom_id, ← id_tensorHom, associator_naturality]
  have s4 : (f ⊗ₘ (X ◁ g)) ≫ (Q ◁ bQ'.hom) = (P ◁ bP'.hom) ≫ (f ⊗ₘ (g ▷ X)) := by
    calc (f ⊗ₘ (X ◁ g)) ≫ (Q ◁ bQ'.hom) = (f ⊗ₘ (X ◁ g ≫ bQ'.hom)) := by
          rw [← id_tensorHom Q bQ'.hom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (f ⊗ₘ (bP'.hom ≫ g ▷ X)) := by rw [hg]
      _ = (P ◁ bP'.hom) ≫ (f ⊗ₘ (g ▷ X)) := by
          rw [← id_tensorHom P bP'.hom, tensorHom_comp_tensorHom, Category.id_comp]
  have s5 : (f ⊗ₘ (g ▷ X)) ≫ (α_ Q Q' X).inv = (α_ P P' X).inv ≫ ((f ⊗ₘ g) ▷ X) := by
    rw [← tensorHom_id, associator_inv_naturality, tensorHom_id]
  simp only [Category.assoc]
  rw [reassoc_of% s1, reassoc_of% s2, reassoc_of% s3, reassoc_of% s4, s5]

/-- With unitary passages, the adjoint of a passed map is passed. -/
theorem passes_adjoint [Preadditive C] [Linear ℂ C] (d : SymPlGH.MonoidalDagger C)
    {P Q : C} {bP : X ⊗ P ≅ P ⊗ X} {bQ : X ⊗ Q ≅ Q ⊗ X} (hP : d.adjoint bP.hom = bP.inv)
    (hQ : d.adjoint bQ.hom = bQ.inv) {f : P ⟶ Q} (hf : Passes X bP bQ f) :
    Passes X bQ bP (d.adjoint f) := by
  unfold Passes at *
  have h := congrArg d.adjoint hf
  rw [d.adjoint_comp, d.adjoint_comp, hP, hQ, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at h
  calc X ◁ d.adjoint f ≫ bP.hom
      = bQ.hom ≫ (bQ.inv ≫ X ◁ d.adjoint f) ≫ bP.hom := by simp
    _ = bQ.hom ≫ (d.adjoint f ▷ X ≫ bP.inv) ≫ bP.hom := by rw [h]
    _ = bQ.hom ≫ d.adjoint f ▷ X := by simp

end Closure

section Object

/-- **A retract of an object passing a map passes it**, when the retraction maps commute with the
passages. -/
theorem passes_of_retract {X X' P Q : C} {bP : X ⊗ P ≅ P ⊗ X} {bQ : X ⊗ Q ≅ Q ⊗ X}
    {bP' : X' ⊗ P ≅ P ⊗ X'} {bQ' : X' ⊗ Q ≅ Q ⊗ X'} (s : X ⟶ X') (r : X' ⟶ X)
    (hsr : s ≫ r = 𝟙 X) (hs : (s ▷ P) ≫ bP'.hom = bP.hom ≫ (P ◁ s))
    (hr : (r ▷ Q) ≫ bQ.hom = bQ'.hom ≫ (Q ◁ r)) {f : P ⟶ Q} (hf : Passes X' bP' bQ' f) :
    Passes X bP bQ f := by
  unfold Passes at *
  calc X ◁ f ≫ bQ.hom = X ◁ f ≫ ((s ≫ r) ▷ Q) ≫ bQ.hom := by rw [hsr, id_whiskerRight, Category.id_comp]
    _ = (s ▷ P) ≫ (X' ◁ f ≫ bQ'.hom) ≫ (Q ◁ r) := by
      rw [comp_whiskerRight, Category.assoc, hr, whisker_exchange_assoc, Category.assoc]
    _ = (s ▷ P ≫ bP'.hom) ≫ (f ▷ X') ≫ (Q ◁ r) := by rw [hf, Category.assoc, Category.assoc]
    _ = bP.hom ≫ (f ▷ X) ≫ (Q ◁ (s ≫ r)) := by
      rw [hs, Category.assoc, whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp]
    _ = bP.hom ≫ f ▷ X := by rw [hsr, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **A tensor product of two objects passing a map passes it** by the hexagon passages. -/
theorem passes_leftTensor {X X' P Q : C} {bP : X ⊗ P ≅ P ⊗ X} {bQ : X ⊗ Q ≅ Q ⊗ X}
    {bP' : X' ⊗ P ≅ P ⊗ X'} {bQ' : X' ⊗ Q ≅ Q ⊗ X'} {f : P ⟶ Q} (hf : Passes X bP bQ f)
    (hf' : Passes X' bP' bQ' f) :
    Passes (X ⊗ X') (leftTensorPassage bP bP') (leftTensorPassage bQ bQ') f := by
  unfold Passes at *
  simp only [leftTensorPassage, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf',
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- The unit passes every map through the unitors. -/
theorem passes_unit {P Q : C} (f : P ⟶ Q) : Passes (𝟙_ C) (unitPassage P) (unitPassage Q) f := by
  unfold Passes unitPassage
  simp

end Object

end SymPlGH.Evaluation.Symmetric
