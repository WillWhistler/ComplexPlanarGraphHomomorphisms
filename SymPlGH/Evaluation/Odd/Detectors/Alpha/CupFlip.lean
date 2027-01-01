module

public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RetractDuality
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion

/-!
# Maps of passing objects and the Frobenius cups of a probe (Sections 44 and 15)

Section 44 (the conjugate passages and their cups and caps are the restricted
genuine mates of Lemma 15.16) and Section 15 (the passages of the probe are
natural for its product and flip its unit).

For maps of passing objects (`ObjNatural`, `q (g ⊗ 1) = (1 ⊗ g) p`):

* closure under composition, adjoints, products of maps through products of passages, the structural
  isomorphisms, compression of the carrier (`restrictCarrier`) and compression of the passing object by an
  isometry whose projection commutes (`compress`);
* the Frobenius cup `μ^* η` and cap `η^* μ` of a probe pass literally through the passage of `P ⊗ P`
  whenever the passage of `P` is natural for the product and flips the unit (`frobCup_flip`);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

namespace ObjNatural

/-- The identity is natural between a passage and itself. -/
theorem id {A Z : C} (p : Passage d A Z) : ObjNatural p p (𝟙 A) := by simp [ObjNatural]

/-- Naturality for passing objects is preserved by composition. -/
theorem comp {A B E Z : C} {p : Passage d A Z} {q : Passage d B Z} {r : Passage d E Z} {g : A ⟶ B}
    {h : B ⟶ E} (hg : ObjNatural p q g) (hh : ObjNatural q r h) : ObjNatural p r (g ≫ h) := by
  unfold ObjNatural at *
  rw [comp_whiskerRight, Category.assoc, hh, ← Category.assoc, hg, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

/-- Naturality for passing objects is preserved by adjoints. -/
theorem adjoint {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} {g : A ⟶ B}
    (hg : ObjNatural p q g) : ObjNatural q p (d.adjoint g) := by
  unfold ObjNatural at *
  have e := congrArg d.adjoint hg
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight'] at e
  calc d.adjoint g ▷ Z ≫ p.map
      = q.map ≫ (d.adjoint q.map ≫ d.adjoint g ▷ Z) ≫ p.map := by
        simp only [← Category.assoc]; rw [q.unitary_left, Category.id_comp]
    _ = q.map ≫ Z ◁ d.adjoint g := by
        rw [e, Category.assoc, p.unitary_right, Category.comp_id]

/-- Naturality for passing objects depends only on the passage maps. -/
theorem congr {A B Z : C} {p p' : Passage d A Z} {q q' : Passage d B Z} {g : A ⟶ B}
    (hp : p.map = p'.map) (hq : q.map = q'.map) (h : ObjNatural p q g) : ObjNatural p' q' g := by
  unfold ObjNatural at *; rw [← hp, ← hq]; exact h

/-- Naturality for passing objects is preserved by left whiskering. -/
theorem whiskerLeft {A B B' Z : C} (p : Passage d A Z) {q : Passage d B Z} {q' : Passage d B' Z}
    {h : B ⟶ B'} (hh : ObjNatural q q' h) :
    ObjNatural (p.tensorLeft q) (p.tensorLeft q') (A ◁ h) := by
  unfold ObjNatural at *
  simp only [Passage.tensorLeft]
  calc (A ◁ h) ▷ Z ≫ (α_ A B' Z).hom ≫ A ◁ q'.map ≫ (α_ A Z B').inv ≫ p.map ▷ B' ≫ (α_ Z A B').hom
      = (α_ A B Z).hom ≫ A ◁ (h ▷ Z ≫ q'.map) ≫ (α_ A Z B').inv ≫ p.map ▷ B' ≫ (α_ Z A B').hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ ((A ⊗ Z) ◁ h ≫ p.map ▷ B') ≫
          (α_ Z A B').hom := by rw [hh]; monoidal
    _ = (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ (p.map ▷ B ≫ (Z ⊗ A) ◁ h) ≫
          (α_ Z A B').hom := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- Naturality for passing objects is preserved by right whiskering. -/
theorem whiskerRight {A A' B Z : C} {p : Passage d A Z} {p' : Passage d A' Z} (q : Passage d B Z)
    {g : A ⟶ A'} (hg : ObjNatural p p' g) :
    ObjNatural (p.tensorLeft q) (p'.tensorLeft q) (g ▷ B) := by
  unfold ObjNatural at *
  simp only [Passage.tensorLeft]
  calc (g ▷ B) ▷ Z ≫ (α_ A' B Z).hom ≫ A' ◁ q.map ≫ (α_ A' Z B).inv ≫ p'.map ▷ B ≫ (α_ Z A' B).hom
      = (α_ A B Z).hom ≫ (g ▷ (B ⊗ Z) ≫ A' ◁ q.map) ≫ (α_ A' Z B).inv ≫ p'.map ▷ B ≫
          (α_ Z A' B).hom := by monoidal
    _ = (α_ A B Z).hom ≫ (A ◁ q.map ≫ g ▷ (Z ⊗ B)) ≫ (α_ A' Z B).inv ≫ p'.map ▷ B ≫
          (α_ Z A' B).hom := by rw [← whisker_exchange]
    _ = (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ (g ▷ Z ≫ p'.map) ▷ B ≫ (α_ Z A' B).hom := by
        monoidal
    _ = _ := by rw [hg]; monoidal

/-- **Products of natural maps** through products of passages. -/
theorem tensor {A A' B B' Z : C} {p : Passage d A Z} {p' : Passage d A' Z} {q : Passage d B Z}
    {q' : Passage d B' Z} {g : A ⟶ A'} {h : B ⟶ B'} (hg : ObjNatural p p' g) (hh : ObjNatural q q' h) :
    ObjNatural (p.tensorLeft q) (p'.tensorLeft q') (g ⊗ₘ h) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (whiskerRight q hg).comp (whiskerLeft p' hh)

/-- The associator is natural for tensored passages. -/
theorem associator {A B E Z : C} (p : Passage d A Z) (q : Passage d B Z) (r : Passage d E Z) :
    ObjNatural ((p.tensorLeft q).tensorLeft r) (p.tensorLeft (q.tensorLeft r)) (α_ A B E).hom := by
  unfold ObjNatural; simp only [Passage.tensorLeft]; monoidal

/-- The inverse associator is natural for tensored passages. -/
theorem associator_inv {A B E Z : C} (p : Passage d A Z) (q : Passage d B Z) (r : Passage d E Z) :
    ObjNatural (p.tensorLeft (q.tensorLeft r)) ((p.tensorLeft q).tensorLeft r) (α_ A B E).inv := by
  have := (associator p q r).adjoint
  rwa [adjoint_associator_hom] at this

/-- The left unitor is natural for the passage tensored with the unit passage. -/
theorem leftUnitor {A Z : C} (p : Passage d A Z) :
    ObjNatural ((Passage.ofUnit Z).tensorLeft p) p (λ_ A).hom := by
  unfold ObjNatural; simp only [Passage.tensorLeft, Passage.ofUnit]; monoidal

/-- The inverse left unitor is natural for the passage tensored with the unit passage. -/
theorem leftUnitor_inv {A Z : C} (p : Passage d A Z) :
    ObjNatural p ((Passage.ofUnit Z).tensorLeft p) (λ_ A).inv := by
  have := (leftUnitor p).adjoint
  rwa [adjoint_leftUnitor_hom] at this

/-- The right unitor is natural for the passage tensored with the unit passage. -/
theorem rightUnitor {A Z : C} (p : Passage d A Z) :
    ObjNatural (p.tensorLeft (Passage.ofUnit Z)) p (ρ_ A).hom := by
  unfold ObjNatural; simp only [Passage.tensorLeft, Passage.ofUnit]; monoidal

/-- The inverse right unitor is natural for the passage tensored with the unit passage. -/
theorem rightUnitor_inv {A Z : C} (p : Passage d A Z) :
    ObjNatural p (p.tensorLeft (Passage.ofUnit Z)) (ρ_ A).inv := by
  have := (rightUnitor p).adjoint
  rwa [adjoint_rightUnitor_hom] at this

/-- Compression of the carrier keeps natural maps of passing objects. -/
theorem restrictCarrier {A B T L : C} {p : Passage d A T} {q : Passage d B T} (u : L ⟶ T)
    (iso : u ≫ d.adjoint u = 𝟙 L)
    (rp : (A ◁ (d.adjoint u ≫ u)) ≫ p.map = p.map ≫ ((d.adjoint u ≫ u) ▷ A))
    (rq : (B ◁ (d.adjoint u ≫ u)) ≫ q.map = q.map ≫ ((d.adjoint u ≫ u) ▷ B)) {g : A ⟶ B}
    (hg : ObjNatural p q g) :
    ObjNatural (p.restrictCarrier u iso rp) (q.restrictCarrier u iso rq) g := by
  unfold ObjNatural at *
  simp only [Passage.restrictCarrier]
  rw [← whisker_exchange_assoc, reassoc_of% hg, whisker_exchange]
  simp only [Category.assoc]

/-- The adjoint of an isometry intertwines a passage with its compression to the range. -/
theorem compress {D X Z : C} (p : Passage d D Z) (i : X ⟶ D) (iso : i ≫ d.adjoint i = 𝟙 X)
    (comm : ((d.adjoint i ≫ i) ▷ Z) ≫ p.map = p.map ≫ (Z ◁ (d.adjoint i ≫ i))) :
    ObjNatural p (p.restrict i iso comm) (d.adjoint i) := by
  unfold ObjNatural
  simp only [Passage.restrict]
  rw [← comp_whiskerRight_assoc, ← Category.assoc, comm, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc, iso, Category.comp_id]

end ObjNatural

/-! ### The Frobenius cups and caps -/

/-- The Frobenius cup `μ^* η` of a probe. -/
def frobCup (A : FrobeniusAlgebra d) : 𝟙_ C ⟶ A.obj ⊗ A.obj := A.unit ≫ d.adjoint A.mul

/-- The Frobenius cap `η^* μ` of a probe. -/
def frobCap (A : FrobeniusAlgebra d) : A.obj ⊗ A.obj ⟶ 𝟙_ C := A.mul ≫ d.adjoint A.unit

/-- The Frobenius cup of a probe is natural for a passage natural for its multiplication and unit. -/
theorem frobCup_flip (A : FrobeniusAlgebra d) {Z : C} (r : Passage d A.obj Z) (hm : r.MulNatural A)
    (hu : r.UnitFlip A) : ObjNatural (Passage.ofUnit Z) (r.tensorLeft r) (frobCup A) :=
  ((unitFlip_iff A r).mp hu).comp (((mulNatural_iff A r).mp hm).adjoint)

/-- The Frobenius cap of a probe is natural for a passage natural for its multiplication and unit. -/
theorem frobCap_flip (A : FrobeniusAlgebra d) {Z : C} (r : Passage d A.obj Z) (hm : r.MulNatural A)
    (hu : r.UnitFlip A) : ObjNatural (r.tensorLeft r) (Passage.ofUnit Z) (frobCap A) :=
  ((mulNatural_iff A r).mp hm).comp (((unitFlip_iff A r).mp hu).adjoint)

/-- The Frobenius cup and cap satisfy the zig snake identity. -/
theorem frob_zig (A : FrobeniusAlgebra d) :
    A.obj ◁ frobCup A ≫ (α_ _ _ _).inv ≫ frobCap A ▷ A.obj = (ρ_ _).hom ≫ (λ_ _).inv :=
  (SymPlGH.Evaluation.Odd.Fine.frobeniusPairing A).coevaluation_evaluation'

/-- The Frobenius cup and cap satisfy the zag snake identity. -/
theorem frob_zag (A : FrobeniusAlgebra d) :
    frobCup A ▷ A.obj ≫ (α_ _ _ _).hom ≫ A.obj ◁ frobCap A = (λ_ _).hom ≫ (ρ_ _).inv :=
  (SymPlGH.Evaluation.Odd.Fine.frobeniusPairing A).evaluation_coevaluation'

end SymPlGH.Evaluation.Odd.Detectors
