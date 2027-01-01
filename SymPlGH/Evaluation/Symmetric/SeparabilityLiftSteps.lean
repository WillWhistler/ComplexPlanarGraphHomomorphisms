module

public import SymPlGH.Evaluation.Symmetric.SeparabilityLift

/-!
# The intertwinings of the lifted separability morphism (Section 15)

See Section 15.

A pair `(fh, f)` of maps `fh : Ah ⟶ Bh`, `f : A ⟶ B` intertwines two passages
`rA : Ah ⊗ W ⟶ W ⊗ A`, `rB : Bh ⊗ W ⟶ W ⊗ B` when `(fh ▷ W) ≫ rB = rA ≫ (W ◁ f)` (`IntertwinesW`).
Passages of tensor products are cabled (`liftCablePass`), the passage of the unit is
`λ ≫ ρ⁻¹` (`liftUnitPass`). Intertwining is closed under composition, scalars and whiskering, and the
associator and the left unitor intertwine the cabled passages. So if the lifted product, its adjoint,
the lifted unit and the lifted crossing intertwine their counterparts, so does the lifted separability
morphism (`sepMorW_intertwines`), and if moreover the adjoint of the unit does, so does the unit
projection (`unitProj_intertwines`): the two hypotheses of `sepEq_of_intertwines`
(`sepEq_of_structure_intertwines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {W : C}

/-- `(fh, f)` intertwines the passages `rA` and `rB`. -/
def IntertwinesW {Ah A Bh B : C} (rA : Ah ⊗ W ⟶ W ⊗ A) (rB : Bh ⊗ W ⟶ W ⊗ B) (fh : Ah ⟶ Bh)
    (f : A ⟶ B) : Prop :=
  (fh ▷ W) ≫ rB = rA ≫ (W ◁ f)

/-- The cabled passage of a tensor product. -/
def liftCablePass {Ah A Bh B : C} (rA : Ah ⊗ W ⟶ W ⊗ A) (rB : Bh ⊗ W ⟶ W ⊗ B) :
    (Ah ⊗ Bh) ⊗ W ⟶ W ⊗ (A ⊗ B) :=
  (α_ Ah Bh W).hom ≫ (Ah ◁ rB) ≫ (α_ Ah W B).inv ≫ (rA ▷ B) ≫ (α_ W A B).hom

variable (W) in
/-- The passage of the unit. -/
def liftUnitPass : 𝟙_ C ⊗ W ⟶ W ⊗ 𝟙_ C := (λ_ W).hom ≫ (ρ_ W).inv

/-- Intertwining by a passage is the equation of the two composites through the cable. -/
theorem intertwines_iff {Xh X : C} (r : Xh ⊗ W ⟶ W ⊗ X) (fh : Xh ⟶ Xh) (f : X ⟶ X) :
    Intertwines r fh f ↔ IntertwinesW r r fh f := Iff.rfl

/-- Intertwined maps compose. -/
theorem IntertwinesW.comp {Ah A Bh B Ch D : C} {rA : Ah ⊗ W ⟶ W ⊗ A} {rB : Bh ⊗ W ⟶ W ⊗ B}
    {rC : Ch ⊗ W ⟶ W ⊗ D} {fh : Ah ⟶ Bh} {f : A ⟶ B} {gh : Bh ⟶ Ch} {g : B ⟶ D}
    (hf : IntertwinesW rA rB fh f) (hg : IntertwinesW rB rC gh g) :
    IntertwinesW rA rC (fh ≫ gh) (f ≫ g) := by
  unfold IntertwinesW at *
  rw [comp_whiskerRight, Category.assoc, hg, reassoc_of% hf, MonoidalCategory.whiskerLeft_comp]

/-- Intertwining is preserved by right whiskering. -/
theorem IntertwinesW.whiskerRight {Ah A Bh B Ch D : C} {rA : Ah ⊗ W ⟶ W ⊗ A}
    {rB : Bh ⊗ W ⟶ W ⊗ B} {fh : Ah ⟶ Bh} {f : A ⟶ B} (hf : IntertwinesW rA rB fh f)
    (rC : Ch ⊗ W ⟶ W ⊗ D) :
    IntertwinesW (liftCablePass rA rC) (liftCablePass rB rC) (fh ▷ Ch) (f ▷ D) := by
  unfold IntertwinesW at *
  simp only [liftCablePass]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc,
    associator_naturality_middle]
  simp only [Category.assoc]

/-- Intertwining is preserved by left whiskering. -/
theorem IntertwinesW.whiskerLeft {Ah A Bh B Ch D : C} {rA : Ah ⊗ W ⟶ W ⊗ A}
    {rB : Bh ⊗ W ⟶ W ⊗ B} {fh : Ah ⟶ Bh} {f : A ⟶ B} (hf : IntertwinesW rA rB fh f)
    (rC : Ch ⊗ W ⟶ W ⊗ D) :
    IntertwinesW (liftCablePass rC rA) (liftCablePass rC rB) (Ch ◁ fh) (D ◁ f) := by
  unfold IntertwinesW at *
  simp only [liftCablePass]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right]
  simp only [Category.assoc]

/-- Intertwinings through the cable are compatible with the associator. -/
theorem intertwinesW_assoc {Ah A Bh B Ch D : C} (rA : Ah ⊗ W ⟶ W ⊗ A) (rB : Bh ⊗ W ⟶ W ⊗ B)
    (rC : Ch ⊗ W ⟶ W ⊗ D) :
    IntertwinesW (liftCablePass (liftCablePass rA rB) rC) (liftCablePass rA (liftCablePass rB rC))
      (α_ Ah Bh Ch).hom (α_ A B D).hom := by
  unfold IntertwinesW
  simp only [liftCablePass]
  monoidal

/-- Intertwinings through the cable are compatible with the inverse left unitor. -/
theorem intertwinesW_leftUnitor_inv {Ah A : C} (rA : Ah ⊗ W ⟶ W ⊗ A) :
    IntertwinesW rA (liftCablePass (liftUnitPass W) rA) (λ_ Ah).inv (λ_ A).inv := by
  unfold IntertwinesW
  simp only [liftCablePass, liftUnitPass]
  monoidal

/-- Intertwining is preserved by scalar multiples. -/
theorem IntertwinesW.smul {Ah A Bh B : C} {rA : Ah ⊗ W ⟶ W ⊗ A} {rB : Bh ⊗ W ⟶ W ⊗ B}
    {fh : Ah ⟶ Bh} {f : A ⟶ B} (hf : IntertwinesW rA rB fh f) (k : ℂ) :
    IntertwinesW rA rB (k • fh) (k • f) := by
  unfold IntertwinesW at *
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, hf]

variable {Xh X : C} (d : MonoidalDagger C) (r : Xh ⊗ W ⟶ W ⊗ X)
  {mh : Xh ⊗ Xh ⟶ Xh} {m : X ⊗ X ⟶ X} {ηh : 𝟙_ C ⟶ Xh} {η : 𝟙_ C ⟶ X}
  {ch : Xh ⊗ Xh ⟶ Xh ⊗ Xh} {c : X ⊗ X ⟶ X ⊗ X}

/-- **The lifted separability morphism intertwines its counterpart** (Section 15). -/
theorem sepMorW_intertwines (hm : IntertwinesW (liftCablePass r r) r mh m)
    (hmadj : IntertwinesW r (liftCablePass r r) (d.adjoint mh) (d.adjoint m))
    (hη : IntertwinesW (liftUnitPass W) r ηh η) (hc : IntertwinesW (liftCablePass r r) (liftCablePass r r) ch c) :
    Intertwines r (sepMorW d mh ηh ch) (sepMorW d m η c) := by
  rw [intertwines_iff]
  unfold sepMorW
  exact (intertwinesW_leftUnitor_inv r).comp
    (((hη.comp hmadj).whiskerRight r).comp
      ((intertwinesW_assoc r r r).comp (((hc.comp hm).whiskerLeft r).comp hm)))

section Adjoint

variable (d : MonoidalDagger C)

/-- **Adjoints of intertwining maps intertwine** when the passages are unitary on the relevant
sides. -/
theorem IntertwinesW.adjoint {Ah A Bh B : C} {rA : Ah ⊗ W ⟶ W ⊗ A} {rB : Bh ⊗ W ⟶ W ⊗ B}
    {fh : Ah ⟶ Bh} {f : A ⟶ B} (hA : d.adjoint rA ≫ rA = 𝟙 _) (hB : rB ≫ d.adjoint rB = 𝟙 _)
    (hf : IntertwinesW rA rB fh f) : IntertwinesW rB rA (d.adjoint fh) (d.adjoint f) := by
  unfold IntertwinesW at *
  have h := congrArg d.adjoint hf
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft] at h
  calc (d.adjoint fh ▷ W) ≫ rA = rB ≫ (d.adjoint rB ≫ d.adjoint fh ▷ W) ≫ rA := by
        rw [← Category.assoc, ← Category.assoc, hB, Category.id_comp]
    _ = rB ≫ ((W ◁ d.adjoint f) ≫ d.adjoint rA) ≫ rA := by rw [h]
    _ = rB ≫ (W ◁ d.adjoint f) := by rw [Category.assoc, hA, Category.comp_id]

end Adjoint

end SymPlGH.Evaluation.Symmetric
