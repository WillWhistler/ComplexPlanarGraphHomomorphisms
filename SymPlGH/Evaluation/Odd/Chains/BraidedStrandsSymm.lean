module

public import SymPlGH.Evaluation.Odd.Chains.BraidedStrands
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoops

/-!
# The vacuum of two symmetric braided strands (Lemmas 15.16 and 15.17, the symmetry of the words of
grade zero, Lemma 15.17)

See Lemmas 15.16 and 15.17 (the twisted host `C_0 = B`) and the symmetry of the words of grade zero
(the passage of the host through
itself is the cable of the passages of its two factors), Lemma 15.17 (the vacuum with its
self-passage, the symmetry of the symmetric family restricted to the vacuum).

For two braided strands `B : BraidedStrands A τ` whose passages through each other's algebras square to one
(`StrandPassages.Symm`, Lemma 15.16 on the two strands):

* `BraidedStrands.hostCable_invol`: **the self-passage of the twisted host squares to one**, by cabling: the passage
  of the host through a product is the cable of its passages through the factors, and the passage of a strand through
  the host is the cable of its passages through the two strands;
* `BraidedStrands.hostCable_adjoint`: hence the unitary self-passage is self-adjoint;
* `BraidedStrands.vacuumPassage`: **the twisted host with its self-passage as a vacuum passage** (`VacuumPassage`
  of Structure/CrossedLoops), whose separability projection formed with the self-passage (`sepMorW`) is the
  projection of Lemma 15.17 on the regular bimodule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace StrandPassages

variable {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A)

/-- **The passages of two strands through each other's algebras square to one** (Lemma 15.16 on the two strands). -/
def Symm : Prop := ∀ p p', S.pass p (A p').obj ≫ S.pass p' (A p).obj = 𝟙 _

end StrandPassages

namespace BraidedStrands

variable {A : Bool → FrobeniusAlgebra d} {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj}
  (B : BraidedStrands A τ)

/-- The passage of a strand through the host is followed by the passage of the host back through the strand
trivially, when the strands are symmetric. -/
theorem pass_host_hostDetector (symm : B.toStrandPassages.Symm) (p : Bool) :
    B.pass p B.host.obj ≫ B.hostDetector.pass (A p).obj = 𝟙 _ := by
  have hp : B.pass p B.host.obj = (α_ (A p).obj (A true).obj (A false).obj).inv ≫ (B.pass p (A true).obj ▷
      (A false).obj) ≫ (α_ (A true).obj (A p).obj (A false).obj).hom ≫ ((A true).obj ◁ B.pass p (A false).obj) ≫
      (α_ (A true).obj (A false).obj (A p).obj).inv :=
    B.tensor p (A true).obj (A false).obj
  have hh : B.hostDetector.pass (A p).obj = (α_ (A true).obj (A false).obj (A p).obj).hom ≫
      ((A true).obj ◁ B.pass false (A p).obj) ≫ (α_ (A true).obj (A p).obj (A false).obj).inv ≫
      (B.pass true (A p).obj ▷ (A false).obj) ≫ (α_ (A p).obj (A true).obj (A false).obj).hom := rfl
  rw [hp, hh]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, symm p false, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, symm p true, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id]

/-- **The self-passage of the twisted host squares to one** (Lemma 15.16), when
the two strands are symmetric. -/
theorem hostCable_invol (symm : B.toStrandPassages.Symm) : B.hostCable.map ≫ B.hostCable.map = 𝟙 _ := by
  have h1 : B.hostCable.map = (α_ (A true).obj (A false).obj B.host.obj).hom ≫
      ((A true).obj ◁ B.pass false B.host.obj) ≫ (α_ (A true).obj B.host.obj (A false).obj).inv ≫
      (B.pass true B.host.obj ▷ (A false).obj) ≫ (α_ B.host.obj (A true).obj (A false).obj).hom := rfl
  have h2 : B.hostCable.map = (α_ B.host.obj (A true).obj (A false).obj).inv ≫
      (B.hostDetector.pass (A true).obj ▷ (A false).obj) ≫ (α_ (A true).obj B.host.obj (A false).obj).hom ≫
      ((A true).obj ◁ B.hostDetector.pass (A false).obj) ≫ (α_ (A true).obj (A false).obj B.host.obj).inv :=
    B.hostDetector.tensor (A true).obj (A false).obj
  calc B.hostCable.map ≫ B.hostCable.map
      = ((α_ (A true).obj (A false).obj B.host.obj).hom ≫
          ((A true).obj ◁ B.pass false B.host.obj) ≫ (α_ (A true).obj B.host.obj (A false).obj).inv ≫
          (B.pass true B.host.obj ▷ (A false).obj) ≫ (α_ B.host.obj (A true).obj (A false).obj).hom) ≫
        ((α_ B.host.obj (A true).obj (A false).obj).inv ≫
          (B.hostDetector.pass (A true).obj ▷ (A false).obj) ≫ (α_ (A true).obj B.host.obj (A false).obj).hom ≫
          ((A true).obj ◁ B.hostDetector.pass (A false).obj) ≫ (α_ (A true).obj (A false).obj B.host.obj).inv) :=
        congrArg₂ (· ≫ ·) h1 h2
    _ = 𝟙 _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        erw [← MonoidalCategory.comp_whiskerRight_assoc, B.pass_host_hostDetector symm true,
          MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, B.pass_host_hostDetector symm false,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- **The self-passage of the twisted host is self-adjoint**, a unitary involution, when the two strands are
symmetric. -/
theorem hostCable_adjoint (symm : B.toStrandPassages.Symm) : d.adjoint B.hostCable.map = B.hostCable.map := by
  calc d.adjoint B.hostCable.map = (B.hostCable.map ≫ B.hostCable.map) ≫ d.adjoint B.hostCable.map := by
        rw [B.hostCable_invol symm, Category.id_comp]
    _ = B.hostCable.map := by rw [Category.assoc, B.hostCable.unitary_left, Category.comp_id]

/-- The braid relation of the self-passage of the host, in the form of a vacuum passage. -/
theorem hostCable_braid' :
    (B.hostCable.map ▷ B.host.obj) ≫ (α_ B.host.obj B.host.obj B.host.obj).hom ≫
        (B.host.obj ◁ B.hostCable.map) ≫ (α_ B.host.obj B.host.obj B.host.obj).inv ≫
        (B.hostCable.map ▷ B.host.obj) ≫ (α_ B.host.obj B.host.obj B.host.obj).hom =
      (α_ B.host.obj B.host.obj B.host.obj).hom ≫ (B.host.obj ◁ B.hostCable.map) ≫
        (α_ B.host.obj B.host.obj B.host.obj).inv ≫ (B.hostCable.map ▷ B.host.obj) ≫
        (α_ B.host.obj B.host.obj B.host.obj).hom ≫ (B.host.obj ◁ B.hostCable.map) := by
  have h := congrArg (· ≫ (α_ B.host.obj B.host.obj B.host.obj).hom) B.hostCable_braid
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact h

/-- **The twisted host of two symmetric braided strands with its self-passage is a vacuum passage**
(Lemma 15.17, the symmetry of the words of grade zero,
Lemma 15.17): the special dagger Frobenius algebra `A_true ⊗_τ A_false` with the cable of the strands through itself,
self-adjoint by the symmetry of the strands, natural for the product and the unit and satisfying the braid
relation. -/
def vacuumPassage (symm : B.toStrandPassages.Symm) : VacuumPassage d where
  toFrobeniusAlgebra := B.host
  self := B.hostCable
  self_adjoint := B.hostCable_adjoint symm
  self_mul := B.hostCable_mulNatural
  self_unit := B.hostCable_unitFlip
  self_braid := B.hostCable_braid'

/-- The self-passage of the vacuum of two symmetric braided strands is the host cable. -/
theorem vacuumPassage_self (symm : B.toStrandPassages.Symm) :
    (B.vacuumPassage symm).self.map = B.hostCable.map := rfl

end BraidedStrands

end SymPlGH.Evaluation.Odd.Chains
