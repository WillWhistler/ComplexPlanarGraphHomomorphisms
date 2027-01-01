module

public import SymPlGH.Evaluation.Odd.Chains.BraidedStrands
public import SymPlGH.Evaluation.Odd.Chains.HostInverse

/-!
# The pair product of a host with a braided self-passage (Lemma 15.17)

See Lemma 15.17 (the product is the braided product of the braided opposite of `C` and of `C`,
with middle passage `r_(C,C)`, associative by the braid relation and the product naturality of the crossings; its
first factor multiplies `x_2' x_1'` after the passage) and Theorem 15.11 (the twisted
product).

For a special dagger Frobenius algebra `N` with a unitary passage `c` through itself, natural for the product and the
unit in both slots and satisfying the braid relation (`BraidedHost`):

* `BraidedHost.revOp`: **the braided opposite** `(N, c m, η)`, the braided opposite of `MoritaRealize.braidedOp` at
  the reverse passage `c^*` (`Passage.reverse`, whose laws are those of `c` read backwards);
* `BraidedHost.pair_twist`: the self-passage is a twist passage from the host to its braided opposite (the product
  square of the braided opposite is the braid relation of `c`);
* `BraidedHost.pairAlgebra`, `BraidedHost.pairMul`: **the pair product**, the twisted product of the braided
  opposite and the host through `c`, a special dagger Frobenius algebra on `N ⊗ N` with the unit `η ⊗ η`
  (`pairMul_assoc`, `pairMul_unit_left`, `pairMul_unit_right`); `BraidedHost.pairMul_eq`: the pair `(x_1, y_1)` passes
  the third letter by the cable of `c`, then the products multiply `x_2' x_1'` and `y_1' y_2`;
* `BraidedStrands.braidedHost`: the twisted host of two braided strands with its self-passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A host with a braided self-passage** (Lemmas 15.17 and 15.16): a special dagger Frobenius algebra with a
unitary passage through itself, natural for the product and the unit in both slots and satisfying the braid
relation. -/
structure BraidedHost (d : MonoidalDagger C) extends FrobeniusAlgebra d where
  self : Passage d obj obj
  mulNatural : self.MulNatural toFrobeniusAlgebra
  through_mul : self.ThroughMul toFrobeniusAlgebra
  unitFlip : self.UnitFlip toFrobeniusAlgebra
  throughUnit : self.ThroughUnit toFrobeniusAlgebra
  braid : MoritaRealize.BraidRel toFrobeniusAlgebra self

namespace BraidedHost

variable (H : BraidedHost d)

/-- **The braided opposite of the host** `(N, c m, η)` (Lemma 15.17: the product `x_2' x_1'` of the first factor of
(2), after the passage): the braided opposite at the reverse passage `c^*`. -/
def revOp : FrobeniusAlgebra d :=
  MoritaRealize.braidedOp (N := H.toFrobeniusAlgebra) (Passage.reverse H.self)
    (Passage.reverse_mulNatural _ _ H.through_mul) (Passage.reverse_throughMul _ _ H.mulNatural)
    (Passage.reverse_unitFlip _ _ H.throughUnit) (Passage.reverse_throughUnit _ _ H.unitFlip)
    (MoritaRealize.braidRel_adjoint H.braid)

/-- The multiplication of the reversed host is the self-passage followed by the multiplication. -/
theorem revOp_mul : H.revOp.mul = H.self.map ≫ H.mul := by
  change d.adjoint (d.adjoint H.self.map) ≫ H.mul = _
  rw [d.adjoint_adjoint]

/-- The braid relation with the first associator moved across. -/
theorem braid' : (H.obj ◁ H.self.map) ≫ (α_ H.obj H.obj H.obj).inv ≫ (H.self.map ▷ H.obj) ≫
    (α_ H.obj H.obj H.obj).hom ≫ (H.obj ◁ H.self.map) =
    (α_ H.obj H.obj H.obj).inv ≫ (H.self.map ▷ H.obj) ≫ (α_ H.obj H.obj H.obj).hom ≫
      (H.obj ◁ H.self.map) ≫ (α_ H.obj H.obj H.obj).inv ≫ (H.self.map ▷ H.obj) ≫
      (α_ H.obj H.obj H.obj).hom := by
  have hb := H.braid
  unfold MoritaRealize.BraidRel at hb
  rw [← cancel_epi (α_ H.obj H.obj H.obj).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [reassoc_of% hb]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- **The self-passage is a twist passage from the host to its braided opposite**: unitary, natural for the product
and the unit of the braided opposite in its passed slot (the braid relation and the square through the product), and
backwards for those of the host. -/
theorem pair_twist : TwistPassage H.revOp H.toFrobeniusAlgebra H.self.map where
  unitary := H.self.unitary_right
  unitary' := H.self.unitary_left
  natR := by
    rw [H.revOp_mul]
    have ht := H.through_mul
    unfold Passage.ThroughMul at ht
    change (H.obj ◁ (H.self.map ≫ H.mul)) ≫ H.self.map =
      ((α_ H.obj H.obj H.obj).inv ≫ (H.self.map ▷ H.obj) ≫ (α_ H.obj H.obj H.obj).hom ≫
        (H.obj ◁ H.self.map) ≫ (α_ H.obj H.obj H.obj).inv) ≫ ((H.self.map ≫ H.mul) ▷ H.obj)
    calc (H.obj ◁ (H.self.map ≫ H.mul)) ≫ H.self.map
        = (H.obj ◁ H.self.map) ≫ ((H.obj ◁ H.mul) ≫ H.self.map) := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = ((H.obj ◁ H.self.map) ≫ (α_ H.obj H.obj H.obj).inv ≫ (H.self.map ▷ H.obj) ≫
            (α_ H.obj H.obj H.obj).hom ≫ (H.obj ◁ H.self.map)) ≫ (α_ H.obj H.obj H.obj).inv ≫
            (H.mul ▷ H.obj) := by
          rw [ht]
          simp only [Category.assoc]
      _ = _ := by
          rw [H.braid']
          simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight]
  natL' := by
    have h := Passage.reverse_throughMul H.toFrobeniusAlgebra H.self H.mulNatural
    unfold Passage.ThroughMul at h
    change (H.obj ◁ H.mul) ≫ d.adjoint H.self.map = (α_ H.obj H.obj H.obj).inv ≫
      (d.adjoint H.self.map ▷ H.obj) ≫ (α_ H.obj H.obj H.obj).hom ≫ (H.obj ◁ d.adjoint H.self.map) ≫
      (α_ H.obj H.obj H.obj).inv ≫ (H.mul ▷ H.obj) at h
    change (H.obj ◁ H.mul) ≫ d.adjoint H.self.map = ((α_ H.obj H.obj H.obj).inv ≫
      (d.adjoint H.self.map ▷ H.obj) ≫ (α_ H.obj H.obj H.obj).hom ≫ (H.obj ◁ d.adjoint H.self.map) ≫
      (α_ H.obj H.obj H.obj).inv) ≫ (H.mul ▷ H.obj)
    rw [h]
    simp only [Category.assoc]
  unitR := by
    have h := H.throughUnit
    unfold Passage.ThroughUnit at h
    change (H.obj ◁ H.unit) ≫ H.self.map = ((ρ_ H.obj).hom ≫ (λ_ H.obj).inv) ≫ (H.unit ▷ H.obj)
    rw [Category.assoc, ← h, Iso.hom_inv_id_assoc]
  unitL' := by
    have h := Passage.reverse_throughUnit H.toFrobeniusAlgebra H.self H.unitFlip
    unfold Passage.ThroughUnit at h
    change (ρ_ H.obj).inv ≫ (H.obj ◁ H.unit) ≫ d.adjoint H.self.map = (λ_ H.obj).inv ≫ (H.unit ▷ H.obj) at h
    change (H.obj ◁ H.unit) ≫ d.adjoint H.self.map = ((ρ_ H.obj).hom ≫ (λ_ H.obj).inv) ≫ (H.unit ▷ H.obj)
    rw [Category.assoc, ← h, Iso.hom_inv_id_assoc]

/-- **The pair algebra** (Lemma 15.17): the twisted product of the braided opposite and the host through the
self-passage, a special dagger Frobenius algebra on `N ⊗ N` with the unit `η ⊗ η`. -/
abbrev pairAlgebra : FrobeniusAlgebra d := twistAlgebra H.revOp H.toFrobeniusAlgebra H.pair_twist

/-- **The pair product** before scaling. -/
abbrev pairMul : (H.obj ⊗ H.obj) ⊗ (H.obj ⊗ H.obj) ⟶ H.obj ⊗ H.obj := H.pairAlgebra.mul

/-- **The pair product as passage and products** (Lemma 15.17, the products multiplying `x_2' x_1'` and `y_1' y_2`):
the pair passes the third letter by the cable of the self-passage, then the two products. -/
theorem pairMul_eq : H.pairMul = (α_ (H.obj ⊗ H.obj) H.obj H.obj).inv ≫
    (((α_ H.obj H.obj H.obj).hom ≫ (H.obj ◁ H.self.map) ≫ (α_ H.obj H.obj H.obj).inv ≫ (H.self.map ▷ H.obj) ≫
      (α_ H.obj H.obj H.obj).hom) ▷ H.obj) ≫ (α_ H.obj (H.obj ⊗ H.obj) H.obj).hom ≫
    (H.obj ◁ (α_ H.obj H.obj H.obj).hom) ≫ (α_ H.obj H.obj (H.obj ⊗ H.obj)).inv ≫ (H.mul ⊗ₘ H.mul) := by
  have hP : SymPlGH.Evaluation.Odd.Fine.twist H.obj H.obj H.self.map ≫ (H.self.map ▷ (H.obj ⊗ H.obj)) =
      (α_ (H.obj ⊗ H.obj) H.obj H.obj).inv ≫
        (((α_ H.obj H.obj H.obj).hom ≫ (H.obj ◁ H.self.map) ≫ (α_ H.obj H.obj H.obj).inv ≫
          (H.self.map ▷ H.obj) ≫ (α_ H.obj H.obj H.obj).hom) ▷ H.obj) ≫ (α_ H.obj (H.obj ⊗ H.obj) H.obj).hom ≫
        (H.obj ◁ (α_ H.obj H.obj H.obj).hom) ≫ (α_ H.obj H.obj (H.obj ⊗ H.obj)).inv := by
    unfold SymPlGH.Evaluation.Odd.Fine.twist
    monoidal
  change SymPlGH.Evaluation.Odd.Fine.twist H.obj H.obj H.self.map ≫ (H.revOp.mul ⊗ₘ H.mul) = _
  rw [H.revOp_mul]
  change SymPlGH.Evaluation.Odd.Fine.twist H.obj H.obj H.self.map ≫
    ((H.self.map ≫ H.mul : H.obj ⊗ H.obj ⟶ H.obj) ⊗ₘ H.mul) = _
  rw [MonoidalCategory.tensorHom_def (H.self.map ≫ H.mul) H.mul, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.tensorHom_def H.mul H.mul]
  simp only [Category.assoc]
  rw [reassoc_of% hP]

/-- **The pair product is associative** (Lemma 15.17). -/
theorem pairMul_assoc : (H.pairMul ▷ (H.obj ⊗ H.obj)) ≫ H.pairMul =
    (α_ (H.obj ⊗ H.obj) (H.obj ⊗ H.obj) (H.obj ⊗ H.obj)).hom ≫ ((H.obj ⊗ H.obj) ◁ H.pairMul) ≫ H.pairMul :=
  H.pairAlgebra.mul_assoc

/-- **The pair of units is a left unit of the pair product.** -/
theorem pairMul_unit_left : (λ_ (H.obj ⊗ H.obj)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (H.unit ⊗ₘ H.unit)) ▷ (H.obj ⊗ H.obj)) ≫
    H.pairMul = 𝟙 (H.obj ⊗ H.obj) :=
  H.pairAlgebra.unit_mul

/-- **The pair of units is a right unit of the pair product.** -/
theorem pairMul_unit_right : (ρ_ (H.obj ⊗ H.obj)).inv ≫ ((H.obj ⊗ H.obj) ◁ ((λ_ (𝟙_ C)).inv ≫ (H.unit ⊗ₘ H.unit))) ≫
    H.pairMul = 𝟙 (H.obj ⊗ H.obj) :=
  H.pairAlgebra.mul_unit

end BraidedHost

/-- **The twisted host of two braided strands with its self-passage** (Lemma 15.17, the symmetry of
the words of grade zero). -/
def BraidedStrands.braidedHost {A : Bool → FrobeniusAlgebra d}
    {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj} (B : BraidedStrands A τ) : BraidedHost d where
  toFrobeniusAlgebra := B.host
  self := B.hostCable
  mulNatural := B.hostCable_mulNatural
  through_mul := B.hostCable_throughMul
  unitFlip := B.hostCable_unitFlip
  throughUnit := B.hostCable_throughUnit
  braid := B.hostCable_braid

end SymPlGH.Evaluation.Odd.Chains
