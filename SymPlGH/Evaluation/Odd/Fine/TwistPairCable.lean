module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Record.NestedPairProduct
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import SymPlGH.Evaluation.Odd.Record.StrandBasicPassages
public import SymPlGH.Evaluation.Odd.Chains.CrossCutWord
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts

/-!
# A twist passes the caps, the cups and the pair products of the two algebras (Section 15)

Lemma 15.16 (the products of the pair algebras of the two probes, contracted by the caps).

For a twist `τ : A_L ⊗ A_R → A_R ⊗ A_L` of two special dagger Frobenius algebras (`TwistPassage`), as the passage
`TwistPassage.passage` of `A_L` through `A_R`:

* `TwistPassage.capR_passNatural`, `cupR_passNatural`, `pairMulR_passNatural`: the passage of `A_L` passes the cap
  `m η^*`, the cup `η m^*` and the pair product of `A_R` contracted by the cap, on the carriers;
* `TwistPassage.capL_objNatural`, `cupL_objNatural`, `pairMulL_objNatural`: the same for `A_L` on the passing objects;
* `TwistPassage.capL_objNatural₂`, `cupL_objNatural₂`, `pairMulL_objNatural₂`: through the square of `A_R`;
* `passNatural_tensorLeft`: a map of carriers natural for the passages of two objects is natural for the passage of
  their tensor product; `passNatural_smul_of`, `objNatural_smul_of`, `passNatural_congr`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Record.NestedPair (pairMul)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- A scalar multiple of a map of carriers natural for two passages is natural for them. -/
theorem passNatural_smul_of {X Z Z' : C} {p : Passage D X Z} {q : Passage D X Z'} {g : Z ⟶ Z'} (c : ℂ)
    (hg : PassNatural p q g) : PassNatural p q (c • g) := by
  unfold PassNatural at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hg, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- A scalar multiple of a map of passing objects natural for two passages is natural for them. -/
alias objNatural_smul_of := SymPlGH.Evaluation.Odd.Detectors.objNatural_smul

/-- Naturality of a map of carriers depends only on the maps of the passages. -/
theorem passNatural_congr {X Z Z' : C} {p p' : Passage D X Z} {q q' : Passage D X Z'} {g : Z ⟶ Z'}
    (hp : p.map = p'.map) (hq : q.map = q'.map) (h : PassNatural p q g) : PassNatural p' q' g := by
  unfold PassNatural at *
  rw [← hp, ← hq]
  exact h

/-- **A map of carriers natural for the passages of two objects is natural for the passage of their tensor
product.** -/
theorem passNatural_tensorLeft {A B Z Z' : C} {p : Passage D A Z} {q : Passage D A Z'} {p' : Passage D B Z}
    {q' : Passage D B Z'} {g : Z ⟶ Z'} (h : PassNatural p q g) (h' : PassNatural p' q' g) :
    PassNatural (p.tensorLeft p') (q.tensorLeft q') g := by
  unfold PassNatural at *
  unfold Passage.tensorLeft
  dsimp only
  calc (A ⊗ B) ◁ g ≫ (α_ A B Z').hom ≫ A ◁ q'.map ≫ (α_ A Z' B).inv ≫ q.map ▷ B ≫ (α_ Z' A B).hom
      = (α_ A B Z).hom ≫ A ◁ ((B ◁ g) ≫ q'.map) ≫ (α_ A Z' B).inv ≫ q.map ▷ B ≫ (α_ Z' A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ A ◁ (p'.map ≫ (g ▷ B)) ≫ (α_ A Z' B).inv ≫ q.map ▷ B ≫ (α_ Z' A B).hom := by
        rw [h']
    _ = (α_ A B Z).hom ≫ A ◁ p'.map ≫ (α_ A Z B).inv ≫ ((A ◁ g) ≫ q.map) ▷ B ≫ (α_ Z' A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ A ◁ p'.map ≫ (α_ A Z B).inv ≫ (p.map ≫ (g ▷ A)) ▷ B ≫ (α_ Z' A B).hom := by
        rw [h]
    _ = _ := by monoidal

namespace TwistPassage

variable {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj} (h : TwistPassage AR AL τ)

/-- **The twist as a passage** of `A_L` through `A_R`. -/
def passage : Passage D AL.obj AR.obj := ⟨τ, h.unitary', h.unitary⟩

/-- The passage of `A_L` passes the product of `A_R`. -/
theorem mulR_passNatural : PassNatural (h.passage.cable h.passage) h.passage AR.mul := by
  unfold PassNatural
  change (AL.obj ◁ AR.mul) ≫ τ = ((α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫
    (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫ (AR.mul ▷ AL.obj)
  exact h.natR

/-- The passage of `A_L` passes the unit of `A_R`. -/
theorem unitR_passNatural : PassNatural (Passage.throughUnit AL.obj) h.passage AR.unit := by
  unfold PassNatural
  change (AL.obj ◁ AR.unit) ≫ τ = ((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫ (AR.unit ▷ AL.obj)
  exact h.unitR

/-- **The passage of `A_L` passes the cap `m η^*` of `A_R`.** -/
theorem capR_passNatural :
    PassNatural (h.passage.cable h.passage) (Passage.throughUnit AL.obj) (AR.mul ≫ D.adjoint AR.unit) :=
  h.mulR_passNatural.comp h.unitR_passNatural.adjoint

/-- **The passage of `A_L` passes the cup `η m^*` of `A_R`.** -/
theorem cupR_passNatural :
    PassNatural (Passage.throughUnit AL.obj) (h.passage.cable h.passage) (AR.unit ≫ D.adjoint AR.mul) :=
  h.unitR_passNatural.comp h.mulR_passNatural.adjoint

/-- **The passage of `A_L` passes the pair product of `A_R`** contracted by the cap. -/
theorem pairMulR_passNatural :
    PassNatural ((h.passage.cable h.passage).cable (h.passage.cable h.passage)) (h.passage.cable h.passage)
      (pairMul AR.obj AR.obj (AR.mul ≫ D.adjoint AR.unit)) := by
  have hai := (PassNatural.associator h.passage h.passage h.passage).adjoint
  rw [D.adjoint_associator] at hai
  exact (PassNatural.associator h.passage h.passage (h.passage.cable h.passage)).comp
    ((PassNatural.whiskerLeft h.passage hai).comp
      ((PassNatural.whiskerLeft h.passage (PassNatural.whiskerRight h.capR_passNatural h.passage)).comp
        (PassNatural.whiskerLeft h.passage (PassNatural.leftUnitor h.passage))))

/-- The passage of `A_L` passes its own product. -/
theorem mulL_objNatural : ObjNatural (h.passage.tensorLeft h.passage) h.passage AL.mul := by
  unfold ObjNatural
  change (AL.mul ▷ AR.obj) ≫ τ = ((α_ AL.obj AL.obj AR.obj).hom ≫ (AL.obj ◁ τ) ≫ (α_ AL.obj AR.obj AL.obj).inv ≫
    (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom) ≫ (AR.obj ◁ AL.mul)
  rw [h.nat_l]
  simp only [Category.assoc]

/-- The passage of `A_L` passes its own unit. -/
theorem unitL_objNatural : ObjNatural (Passage.ofUnit AR.obj) h.passage AL.unit := by
  unfold ObjNatural
  change (AL.unit ▷ AR.obj) ≫ τ = ((λ_ AR.obj).hom ≫ (ρ_ AR.obj).inv) ≫ (AR.obj ◁ AL.unit)
  have e := h.unitL
  calc (AL.unit ▷ AR.obj) ≫ τ = (λ_ AR.obj).hom ≫ ((λ_ AR.obj).inv ≫ (AL.unit ▷ AR.obj) ≫ τ) := by
        simp only [Iso.hom_inv_id_assoc]
    _ = _ := by rw [e, Category.assoc]

/-- **The passage of `A_L` passes the cap `m η^*` of `A_L`.** -/
theorem capL_objNatural :
    ObjNatural (h.passage.tensorLeft h.passage) (Passage.ofUnit AR.obj) (AL.mul ≫ D.adjoint AL.unit) :=
  h.mulL_objNatural.comp h.unitL_objNatural.adjoint

/-- **The passage of `A_L` passes the cup `η m^*` of `A_L`.** -/
theorem cupL_objNatural :
    ObjNatural (Passage.ofUnit AR.obj) (h.passage.tensorLeft h.passage) (AL.unit ≫ D.adjoint AL.mul) :=
  h.unitL_objNatural.comp h.mulL_objNatural.adjoint

/-! #### Through the square of `A_R` -/

/-- The passage of `A_L` through the square of `A_R`, cabled. -/
abbrev passage₂ : Passage D AL.obj (AR.obj ⊗ AR.obj) := h.passage.cable h.passage

/-- **The passage of `A_L` through the square of `A_R` passes the cap of `A_L`.** -/
theorem capL_objNatural₂ :
    ObjNatural (h.passage₂.tensorLeft h.passage₂) (Passage.ofUnit (AR.obj ⊗ AR.obj)) (AL.mul ≫ D.adjoint AL.unit) :=
  ObjNatural.congr rfl (ofUnit_cable_map AR.obj AR.obj)
    (ObjNatural.cable_tensorLeft h.capL_objNatural h.capL_objNatural)

/-- **The passage of `A_L` through the square of `A_R` passes the cup of `A_L`.** -/
theorem cupL_objNatural₂ :
    ObjNatural (Passage.ofUnit (AR.obj ⊗ AR.obj)) (h.passage₂.tensorLeft h.passage₂) (AL.unit ≫ D.adjoint AL.mul) :=
  ObjNatural.congr rfl (tensorLeft_cable_map h.passage h.passage h.passage h.passage).symm
    (ObjNatural.cable_ofUnit h.cupL_objNatural h.cupL_objNatural)

/-- **The passage of `A_L` through the square of `A_R` passes the pair product of `A_L`.** -/
theorem pairMulL_objNatural₂ :
    ObjNatural ((h.passage₂.tensorLeft h.passage₂).tensorLeft (h.passage₂.tensorLeft h.passage₂))
      (h.passage₂.tensorLeft h.passage₂) (pairMul AL.obj AL.obj (AL.mul ≫ D.adjoint AL.unit)) :=
  (ObjNatural.associator h.passage₂ h.passage₂ (h.passage₂.tensorLeft h.passage₂)).comp
    ((ObjNatural.whiskerLeft h.passage₂ (ObjNatural.associator_inv h.passage₂ h.passage₂ h.passage₂)).comp
      ((ObjNatural.whiskerLeft h.passage₂ (ObjNatural.whiskerRight h.passage₂ h.capL_objNatural₂)).comp
        (ObjNatural.whiskerLeft h.passage₂ (ObjNatural.leftUnitor h.passage₂))))

end TwistPassage

end SymPlGH.Evaluation.Odd.Fine
