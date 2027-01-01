module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftTwist
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftBlocks
public import SymPlGH.Evaluation.Odd.Structure.RangeCollapse
public import SymPlGH.Evaluation.Odd.Detectors.Supported

/-!
# Passages of self-adjoint ranges read on the underlying objects (Lemmas 15.16 and 15.17)

Lemma 15.17 (a dagger `B`-bimodule `X`, with the unitary passage `c` of `B` through `X` natural for the
actions, unit and product and braided with the self-passage; the vacuum and its pieces as ranges of projections
of the opened host) and Lemma 15.16.

Among the self-adjoint ranges `DaggerKaroubi` of a monoidal dagger category, with the projections of the ranges absorbed
into supported maps:

* the underlying maps of the structure maps of ranges (`RangeUnd.und_comp`, `und_whiskerRight`, `und_assoc_hom`, ...),
  of the passages of products (`und_tensorLeft_map`) and of cables (`und_cable_map`);
* the naturality of maps of ranges for passages, read on the underlying maps (`objNatural_iff_und`,
  `passNatural_iff_und`, `mulNatural_iff_und`, `unitFlip_iff_und`);
* `rangePassage`: a passage of ranges from a supported map unitary on the ranges;
  `restrictCarrier_tensorLeft_map`: the restriction of the carrier along an isometry commutes with the passage of a
  product;
* `VacuumBlock.collapse`: a vacuum block of ranges read on the underlying object, a range vacuum block with the same
  dimension (`RangePassage.collapse`, `RangePassage.collapse_und_sepMorW`);
* for blocks supported on an endomorphism of the unit (`unitRangeHom` among the ranges): `VacuumBlockAt.collapse`,
  supported on the underlying endomorphism, and `RangeBlockAt.toVacuumBlockAt`, the block among the ranges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Detectors
open RangeMaps

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-! ### Underlying maps of ranges -/

namespace RangeUnd

variable {X Y Z W : DaggerKaroubi D.toComplexDagger}

/-- The underlying map. -/
local notation "und" => DaggerKaroubi.underlying D.toComplexDagger

/-- The underlying map of a composite of range maps is the composite. -/
theorem und_comp (f : X ⟶ Y) (g : Y ⟶ Z) : und (f ≫ g) = und f ≫ und g := rfl

/-- The underlying map of an identity is the projection. -/
theorem und_id : und (𝟙 X) = X.obj.p := rfl

/-- The underlying map of a right whiskering is the tensor of the underlying map with the
    projection. -/
theorem und_whiskerRight (f : X ⟶ Y) (Z : DaggerKaroubi D.toComplexDagger) : und (f ▷ Z) = und f ⊗ₘ Z.obj.p :=
  rfl

/-- The underlying map of a left whiskering is the tensor of the projection with the underlying
    map. -/
theorem und_whiskerLeft (X : DaggerKaroubi D.toComplexDagger) (g : Y ⟶ Z) : und (X ◁ g) = X.obj.p ⊗ₘ und g :=
  rfl

/-- The underlying map of a tensor product is the tensor product of the underlying maps. -/
theorem und_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) : und (f ⊗ₘ g) = und f ⊗ₘ und g := rfl

/-- The underlying map of the associator is the tensor of the three projections followed by the
    associator. -/
theorem und_assoc_hom :
    und (α_ X Y Z).hom = ((X.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Z.obj.p) ≫ (α_ X.obj.X Y.obj.X Z.obj.X).hom := rfl

/-- The underlying map of the inverse associator is the tensor of the three projections followed by
    the inverse associator. -/
theorem und_assoc_inv :
    und (α_ X Y Z).inv = (X.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Z.obj.p)) ≫ (α_ X.obj.X Y.obj.X Z.obj.X).inv := rfl

/-- The underlying map of the inverse left unitor is the projection followed by the inverse left
    unitor. -/
theorem und_leftUnitor_inv : und (λ_ X).inv = X.obj.p ≫ (λ_ X.obj.X).inv := rfl

/-- The underlying map of the inverse right unitor is the projection followed by the inverse right
    unitor. -/
theorem und_rightUnitor_inv : und (ρ_ X).inv = X.obj.p ≫ (ρ_ X.obj.X).inv := rfl

/-- The underlying map of a range map is cut by the projections. -/
theorem und_comm (f : X ⟶ Y) : X.obj.p ≫ und f ≫ Y.obj.p = und f := f.hom.comm

/-- The source projection fixes the underlying map. -/
theorem p_und (f : X ⟶ Y) : X.obj.p ≫ und f = und f := by
  conv_lhs => rw [← und_comm f]
  rw [← Category.assoc, X.obj.idem, und_comm]

/-- The target projection fixes the underlying map. -/
theorem und_p (f : X ⟶ Y) : und f ≫ Y.obj.p = und f := by
  conv_lhs => rw [← und_comm f]
  rw [Category.assoc, Category.assoc, Y.obj.idem, und_comm]

/-- The underlying map of a map out of a tensor product of ranges absorbs the range projection of
    the second factor. -/
theorem whiskerLeft_p_und (f : X ⊗ Y ⟶ Z) : (X.obj.X ◁ Y.obj.p) ≫ und f = und f := by
  rw [← p_und f]
  change (X.obj.X ◁ Y.obj.p) ≫ (X.obj.p ⊗ₘ Y.obj.p) ≫ und f = (X.obj.p ⊗ₘ Y.obj.p) ≫ und f
  rw [← Category.assoc, whiskerLeft_tensor_absorb Y.obj.idem]

/-- The underlying map of a map out of a tensor product of ranges absorbs the range projection of
    the first factor. -/
theorem whiskerRight_p_und (f : X ⊗ Y ⟶ Z) : (X.obj.p ▷ Y.obj.X) ≫ und f = und f := by
  rw [← p_und f]
  change (X.obj.p ▷ Y.obj.X) ≫ (X.obj.p ⊗ₘ Y.obj.p) ≫ und f = (X.obj.p ⊗ₘ Y.obj.p) ≫ und f
  rw [← Category.assoc, whiskerRight_tensor_absorb X.obj.idem]

/-- The underlying map of a map into a tensor product of ranges absorbs the range projection of the
    second factor. -/
theorem und_whiskerLeft_p (f : Z ⟶ X ⊗ Y) : und f ≫ (X.obj.X ◁ Y.obj.p) = und f := by
  rw [← und_p f]
  change (und f ≫ (X.obj.p ⊗ₘ Y.obj.p)) ≫ (X.obj.X ◁ Y.obj.p) = und f ≫ (X.obj.p ⊗ₘ Y.obj.p)
  rw [Category.assoc, tensor_whiskerLeft_absorb Y.obj.idem]

/-- The underlying map of a map into a tensor product of ranges absorbs the range projection of the
    first factor. -/
theorem und_whiskerRight_p (f : Z ⟶ X ⊗ Y) : und f ≫ (X.obj.p ▷ Y.obj.X) = und f := by
  rw [← und_p f]
  change (und f ≫ (X.obj.p ⊗ₘ Y.obj.p)) ≫ (X.obj.p ▷ Y.obj.X) = und f ≫ (X.obj.p ⊗ₘ Y.obj.p)
  rw [Category.assoc, tensor_whiskerRight_absorb X.obj.idem]

/-- **The underlying map of the passage of a product of ranges** is the passage of the product of the underlying
objects, the projections of the ranges being absorbed into the two passages. -/
theorem und_tensorLeft_map {A B Z : DaggerKaroubi D.toComplexDagger}
    (p : Passage (DaggerKaroubi.monoidalDagger D) A Z) (q : Passage (DaggerKaroubi.monoidalDagger D) B Z) :
    und (p.tensorLeft q).map = (α_ A.obj.X B.obj.X Z.obj.X).hom ≫ (A.obj.X ◁ und q.map) ≫
      (α_ A.obj.X Z.obj.X B.obj.X).inv ≫ (und p.map ▷ B.obj.X) ≫ (α_ Z.obj.X A.obj.X B.obj.X).hom := by
  have hq1 : (B.obj.p ⊗ₘ Z.obj.p) ≫ und q.map = und q.map := p_und q.map
  have hq2 : und q.map ≫ (Z.obj.p ⊗ₘ B.obj.p) = und q.map := und_p q.map
  have hq3 : und q.map ≫ (Z.obj.X ◁ B.obj.p) = und q.map := und_whiskerLeft_p q.map
  have hp1 : (A.obj.p ▷ Z.obj.X) ≫ und p.map = und p.map := whiskerRight_p_und p.map
  have hp2 : und p.map ≫ (Z.obj.p ⊗ₘ A.obj.p) = und p.map := und_p p.map
  simp only [Passage.tensorLeft]
  rw [und_comp, und_comp, und_comp, und_comp, und_assoc_hom, und_whiskerLeft, und_assoc_inv, und_whiskerRight,
    und_assoc_hom]
  set Q : B.obj.X ⊗ Z.obj.X ⟶ Z.obj.X ⊗ B.obj.X := und q.map with hQ
  set P : A.obj.X ⊗ Z.obj.X ⟶ Z.obj.X ⊗ A.obj.X := und p.map with hP
  calc _ = (α_ A.obj.X B.obj.X Z.obj.X).hom ≫ (A.obj.p ⊗ₘ Q) ≫ (α_ A.obj.X Z.obj.X B.obj.X).inv ≫
        (P ⊗ₘ B.obj.p) ≫ (α_ Z.obj.X A.obj.X B.obj.X).hom := by
        simp only [Category.assoc]
        rw [associator_naturality_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, A.obj.idem, hq1,
          ← Category.assoc (A.obj.p ⊗ₘ Q), MonoidalCategory.tensorHom_comp_tensorHom, A.obj.idem, hq2,
          ← Category.assoc (P ⊗ₘ B.obj.p), MonoidalCategory.tensorHom_comp_tensorHom, hp2, B.obj.idem]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def' A.obj.p, Category.assoc, associator_inv_naturality_left_assoc,
          MonoidalCategory.tensorHom_def P, Category.assoc, ← comp_whiskerRight_assoc, hp1, ← whisker_exchange_assoc,
          ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hq3]

/-- **The underlying map of a cable of passages of ranges** is the cable of the underlying maps. -/
theorem und_cable_map {A Z₁ Z₂ : DaggerKaroubi D.toComplexDagger}
    (p : Passage (DaggerKaroubi.monoidalDagger D) A Z₁) (q : Passage (DaggerKaroubi.monoidalDagger D) A Z₂) :
    und (p.cable q).map = (α_ A.obj.X Z₁.obj.X Z₂.obj.X).inv ≫ (und p.map ▷ Z₂.obj.X) ≫
      (α_ Z₁.obj.X A.obj.X Z₂.obj.X).hom ≫ (Z₁.obj.X ◁ und q.map) ≫ (α_ Z₁.obj.X Z₂.obj.X A.obj.X).inv := by
  have hp1 : (A.obj.p ⊗ₘ Z₁.obj.p) ≫ und p.map = und p.map := p_und p.map
  have hp2 : und p.map ≫ (Z₁.obj.p ⊗ₘ A.obj.p) = und p.map := und_p p.map
  have hp3 : und p.map ≫ (Z₁.obj.p ▷ A.obj.X) = und p.map := und_whiskerRight_p p.map
  have hq1 : (A.obj.X ◁ Z₂.obj.p) ≫ und q.map = und q.map := whiskerLeft_p_und q.map
  have hq2 : und q.map ≫ (Z₂.obj.p ⊗ₘ A.obj.p) = und q.map := und_p q.map
  simp only [Passage.cable]
  rw [und_comp, und_comp, und_comp, und_comp, und_assoc_inv, und_whiskerRight, und_assoc_hom, und_whiskerLeft,
    und_assoc_inv]
  set P : A.obj.X ⊗ Z₁.obj.X ⟶ Z₁.obj.X ⊗ A.obj.X := und p.map with hP
  set Q : A.obj.X ⊗ Z₂.obj.X ⟶ Z₂.obj.X ⊗ A.obj.X := und q.map with hQ
  calc _ = (α_ A.obj.X Z₁.obj.X Z₂.obj.X).inv ≫ (P ⊗ₘ Z₂.obj.p) ≫ (α_ Z₁.obj.X A.obj.X Z₂.obj.X).hom ≫
        (Z₁.obj.p ⊗ₘ Q) ≫ (α_ Z₁.obj.X Z₂.obj.X A.obj.X).inv := by
        simp only [Category.assoc]
        rw [associator_inv_naturality_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hp1, Z₂.obj.idem,
          ← Category.assoc (P ⊗ₘ Z₂.obj.p), MonoidalCategory.tensorHom_comp_tensorHom, hp2, Z₂.obj.idem,
          ← Category.assoc (Z₁.obj.p ⊗ₘ Q), MonoidalCategory.tensorHom_comp_tensorHom, Z₁.obj.idem, hq2]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def P, Category.assoc, associator_naturality_right_assoc,
          MonoidalCategory.tensorHom_def' Z₁.obj.p, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc Z₁.obj.X,
          hq1,
          whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hp3]

/-- **Maps of passing ranges natural for passages, read on the underlying maps.** -/
theorem objNatural_iff_und {A B Z : DaggerKaroubi D.toComplexDagger}
    (p : Passage (DaggerKaroubi.monoidalDagger D) A Z) (q : Passage (DaggerKaroubi.monoidalDagger D) B Z)
    (g : A ⟶ B) :
    ObjNatural p q g ↔ ((und g : A.obj.X ⟶ B.obj.X) ▷ Z.obj.X) ≫ (und q.map : B.obj.X ⊗ Z.obj.X ⟶ _) =
      (und p.map : A.obj.X ⊗ Z.obj.X ⟶ Z.obj.X ⊗ A.obj.X) ≫ (Z.obj.X ◁ und g) := by
  have hl : ((und g : A.obj.X ⟶ B.obj.X) ⊗ₘ Z.obj.p) ≫ (und q.map : B.obj.X ⊗ Z.obj.X ⟶ _) =
      (und g ▷ Z.obj.X) ≫ und q.map := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, whiskerLeft_p_und]
  have hr : (und p.map : A.obj.X ⊗ Z.obj.X ⟶ Z.obj.X ⊗ A.obj.X) ≫ (Z.obj.p ⊗ₘ und g) =
      und p.map ≫ (Z.obj.X ◁ und g) := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, und_whiskerRight_p]
  unfold ObjNatural
  constructor
  · intro h
    have e := congrArg (DaggerKaroubi.underlying D.toComplexDagger) h
    rw [und_comp, und_comp, und_whiskerRight, und_whiskerLeft] at e
    rw [← hl, ← hr]
    exact e
  · intro h
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    rw [und_comp, und_comp, und_whiskerRight, und_whiskerLeft, hl, hr]
    exact h

/-- **Maps of carriers natural for passages, read on the underlying maps.** -/
theorem passNatural_iff_und {X Z Z' : DaggerKaroubi D.toComplexDagger}
    (p : Passage (DaggerKaroubi.monoidalDagger D) X Z) (q : Passage (DaggerKaroubi.monoidalDagger D) X Z')
    (g : Z ⟶ Z') :
    PassNatural p q g ↔ (X.obj.X ◁ (und g : Z.obj.X ⟶ Z'.obj.X)) ≫ (und q.map : X.obj.X ⊗ Z'.obj.X ⟶ _) =
      (und p.map : X.obj.X ⊗ Z.obj.X ⟶ Z.obj.X ⊗ X.obj.X) ≫ (und g ▷ X.obj.X) := by
  have hl : (X.obj.p ⊗ₘ (und g : Z.obj.X ⟶ Z'.obj.X)) ≫ (und q.map : X.obj.X ⊗ Z'.obj.X ⟶ _) =
      (X.obj.X ◁ und g) ≫ und q.map := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, whiskerRight_p_und]
  have hr : (und p.map : X.obj.X ⊗ Z.obj.X ⟶ Z.obj.X ⊗ X.obj.X) ≫ (und g ⊗ₘ X.obj.p) =
      und p.map ≫ (und g ▷ X.obj.X) := by
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc, und_whiskerLeft_p]
  unfold PassNatural
  constructor
  · intro h
    have e := congrArg (DaggerKaroubi.underlying D.toComplexDagger) h
    rw [und_comp, und_comp, und_whiskerRight, und_whiskerLeft] at e
    rw [← hl, ← hr]
    exact e
  · intro h
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    rw [und_comp, und_comp, und_whiskerRight, und_whiskerLeft, hl, hr]
    exact h

/-- **The product square of a passage of ranges, read on the underlying maps.** -/
theorem mulNatural_iff_und {Y : DaggerKaroubi D.toComplexDagger} (A : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger D))
    (P : Passage (DaggerKaroubi.monoidalDagger D) A.obj Y) :
    P.MulNatural A ↔ ((und A.mul : A.obj.obj.X ⊗ A.obj.obj.X ⟶ A.obj.obj.X) ▷ Y.obj.X) ≫
        (und P.map : A.obj.obj.X ⊗ Y.obj.X ⟶ Y.obj.X ⊗ A.obj.obj.X) =
      (α_ A.obj.obj.X A.obj.obj.X Y.obj.X).hom ≫ (A.obj.obj.X ◁ und P.map) ≫
        (α_ A.obj.obj.X Y.obj.X A.obj.obj.X).inv ≫ (und P.map ▷ A.obj.obj.X) ≫
          (α_ Y.obj.X A.obj.obj.X A.obj.obj.X).hom ≫ (Y.obj.X ◁ und A.mul) := by
  rw [mulNatural_iff, objNatural_iff_und, und_tensorLeft_map]
  simp only [Category.assoc]

/-- **The unit flip of a passage of ranges, read on the underlying maps.** -/
theorem unitFlip_iff_und {Y : DaggerKaroubi D.toComplexDagger} (A : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger D))
    (P : Passage (DaggerKaroubi.monoidalDagger D) A.obj Y) :
    P.UnitFlip A ↔ ((und A.unit : 𝟙_ C ⟶ A.obj.obj.X) ▷ Y.obj.X) ≫
        (und P.map : A.obj.obj.X ⊗ Y.obj.X ⟶ Y.obj.X ⊗ A.obj.obj.X) =
      (λ_ Y.obj.X).hom ≫ Y.obj.p ≫ (ρ_ Y.obj.X).inv ≫ (Y.obj.X ◁ und A.unit) := by
  rw [unitFlip_iff, objNatural_iff_und]
  have e : (und (Passage.ofUnit (d := DaggerKaroubi.monoidalDagger D) Y).map : 𝟙_ C ⊗ Y.obj.X ⟶ Y.obj.X ⊗ 𝟙_ C) =
      (λ_ Y.obj.X).hom ≫ Y.obj.p ≫ (ρ_ Y.obj.X).inv := by
    change ((𝟙 (𝟙_ C) ⊗ₘ Y.obj.p) ≫ (λ_ Y.obj.X).hom) ≫ Y.obj.p ≫ (ρ_ Y.obj.X).inv = _
    rw [MonoidalCategory.id_tensorHom, leftUnitor_naturality, Category.assoc, ← Category.assoc Y.obj.p,
      Y.obj.idem]
  rw [e]
  simp only [Category.assoc]

/-- **A passage of ranges** from a map supported on the ranges and unitary on them. -/
def rangePassage {X Y : DaggerKaroubi D.toComplexDagger} (f : X.obj.X ⊗ Y.obj.X ⟶ Y.obj.X ⊗ X.obj.X)
    (hsupp : (X.obj.p ⊗ₘ Y.obj.p) ≫ f ≫ (Y.obj.p ⊗ₘ X.obj.p) = f)
    (hl : f ≫ D.adjoint f = X.obj.p ⊗ₘ Y.obj.p) (hr : D.adjoint f ≫ f = Y.obj.p ⊗ₘ X.obj.p) :
    Passage (DaggerKaroubi.monoidalDagger D) X Y where
  map := rangeHom f hsupp
  unitary_left := DaggerKaroubi.underlying_injective D.toComplexDagger hl
  unitary_right := DaggerKaroubi.underlying_injective D.toComplexDagger hr

/-- **The restriction of the carrier commutes with the passage of a product**, when the range projection of the
carrier passes both factors. -/
theorem restrictCarrier_tensorLeft_map {A B T L : C} {d : MonoidalDagger C} (p : Passage d A T)
    (q : Passage d B T) (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rp : (A ◁ (d.adjoint u ≫ u)) ≫ p.map = p.map ≫ ((d.adjoint u ≫ u) ▷ A))
    (rq : (B ◁ (d.adjoint u ≫ u)) ≫ q.map = q.map ≫ ((d.adjoint u ≫ u) ▷ B))
    (rpq : ((A ⊗ B) ◁ (d.adjoint u ≫ u)) ≫ (p.tensorLeft q).map =
      (p.tensorLeft q).map ≫ ((d.adjoint u ≫ u) ▷ (A ⊗ B))) :
    ((p.tensorLeft q).restrictCarrier u iso rpq).map =
      ((p.restrictCarrier u iso rp).tensorLeft (q.restrictCarrier u iso rq)).map := by
  have hu : d.adjoint u ≫ u ≫ d.adjoint u = d.adjoint u := by rw [iso, Category.comp_id]
  simp only [Passage.restrictCarrier, Passage.tensorLeft]
  calc _ = 𝟙 _ ⊗≫ A ◁ B ◁ u ⊗≫ A ◁ q.map ⊗≫ p.map ▷ B ⊗≫ (d.adjoint u ▷ A) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ u ⊗≫ A ◁ q.map ⊗≫ ((A ◁ (d.adjoint u ≫ u) ≫ p.map) ≫ d.adjoint u ▷ A) ▷ B ⊗≫ 𝟙 _ := by
        rw [rp, Category.assoc, ← comp_whiskerRight]
        simp only [Category.assoc]
        rw [hu]
        monoidal
    _ = _ := by monoidal

end RangeUnd

/-! ### A vacuum block of ranges on the underlying object -/

/-- **A vacuum block among the ranges, read on the underlying object** (Lemma 15.17): the underlying maps form a
vacuum block on the underlying object, with the projection of the range, the same dimension and the underlying
separability projection (`RangePassage.collapse_und_sepMorW`). -/
def VacuumBlock.collapse (V : VacuumBlock (DaggerKaroubi.monoidalDagger D)) : RangeBlock D V.obj.obj.X where
  toRangePassage := V.toVacuumPassage.toRangePassage.collapse rfl
  dB := V.dB
  dB_pos := V.dB_pos
  unit_norm := congrArg (DaggerKaroubi.underlying D.toComplexDagger) V.unit_norm
  neutral := by
    have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) V.neutral
    have h2 := V.toVacuumPassage.toRangePassage.collapse_und_sepMorW
    exact h2.symm.trans h

/-! ### Supported vacuum blocks among the ranges -/

/-- **An endomorphism of the unit as an endomorphism of the unit among the ranges.** -/
def unitRangeHom (z : 𝟙_ C ⟶ 𝟙_ C) :
    𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi D.toComplexDagger) :=
  rangeHom z (by
    change 𝟙 (𝟙_ C) ≫ z ≫ 𝟙 (𝟙_ C) = z
    rw [Category.id_comp, Category.comp_id])

/-- **A supported vacuum block among the ranges, read on the underlying object** (Section 15): a range vacuum
block supported on the underlying endomorphism of the unit, with the same dimension. -/
def VacuumBlockAt.collapse {z : 𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi D.toComplexDagger)}
    (V : VacuumBlockAt (DaggerKaroubi.monoidalDagger D) z) :
    RangeBlockAt D V.obj.obj.X (DaggerKaroubi.underlying D.toComplexDagger z) where
  toRangePassage := V.toVacuumPassage.toRangePassage.collapse rfl
  dB := V.dB
  dB_pos := V.dB_pos
  unit_norm := congrArg (DaggerKaroubi.underlying D.toComplexDagger) V.unit_norm
  neutral := by
    have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) V.neutral
    have h2 := V.toVacuumPassage.toRangePassage.collapse_und_sepMorW
    exact h2.symm.trans h

section CollapseAt

variable {z : 𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi D.toComplexDagger)}
  (V : VacuumBlockAt (DaggerKaroubi.monoidalDagger D) z)

end CollapseAt

/-- **The supported vacuum block of the ranges** (Section 15): a range vacuum block supported on `z` is a vacuum block
of the ranges supported on `z` read among the ranges. -/
def RangeBlockAt.toVacuumBlockAt {H : C} {z : 𝟙_ C ⟶ 𝟙_ C} (B : RangeBlockAt D H z) :
    VacuumBlockAt (DaggerKaroubi.monoidalDagger D) (unitRangeHom z) where
  toVacuumPassage := B.toVacuumPassage
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change B.unit ≫ D.adjoint B.unit = (B.dB : ℂ) • z
    exact B.unit_norm
  neutral := by
    have h : sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map =
        ((B.dB : ℂ)⁻¹) • ((DaggerKaroubi.monoidalDagger D).adjoint B.rUnit ≫ B.rUnit) := by
      apply DaggerKaroubi.underlying_injective D.toComplexDagger
      rw [B.und_sepMorW, B.neutral]
      rfl
    exact h

end SymPlGH.Evaluation.Odd.Structure
