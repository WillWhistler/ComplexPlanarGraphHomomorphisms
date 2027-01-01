module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoops
public import SymPlGH.Evaluation.Odd.Chains.MoritaRealize

/-!
# The braided opposite of a vacuum block (Lemma 15.17)

Lemma 15.17 (the lifted opposite `(N, c^* m, η)`: `l r^(-1)`, with `l` the left action, is a right action
of the lifted opposite on `S_i`), with `T_i = X_i^op` the braided opposite; the separability law of the braided
opposite follows by taking the opposite before compressing.

For a vacuum passage `V` (a special dagger Frobenius algebra with a unitary self-adjoint self-passage `c`, natural for
the product, flipping the unit, satisfying the braid relation):

* `VacuumPassage.through_mul`, `throughUnit`, `braid_rel`: the squares of `c` for the product and the unit in the
  passed slot, and the braid relation in the form used by `MoritaRealize.braidedOp`;
* `VacuumPassage.op`: **the braided opposite** `(V, c^* m, η)` with the same self-passage, again a vacuum passage;
  the product square of `c` for `c^* m` is the braid relation;
* `VacuumPassage.sepMorW_op`: **the separability projection of the opposite is that of `V`**, from `c^* = c`,
  `c c = 1`, the square of `c` through the product and associativity;
* `VacuumBlock.op`: the opposite of a vacuum block is a vacuum block of the same dimension;
* `VacuumBlockAt D z`: a vacuum block whose unit has squared norm `d_B z` for an endomorphism `z` of the unit (the
  block supported on `z`, Lemma 15.17), and its opposite `VacuumBlockAt.op`, supported on `z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace VacuumPassage

variable (V : VacuumPassage D)

/-- The self-passage passes the product in the passed slot. -/
theorem through_mul : V.self.ThroughMul V.toFrobeniusAlgebra := by
  unfold Passage.ThroughMul
  rw [V.self_mul']
  simp only [passPair, Category.assoc]

/-- The self-passage passes the unit in the passed slot. -/
theorem throughUnit : V.self.ThroughUnit V.toFrobeniusAlgebra := V.self_unit'

/-- The braid relation of the self-passage. -/
theorem braid_rel : MoritaRealize.BraidRel V.toFrobeniusAlgebra V.self := by
  unfold MoritaRealize.BraidRel
  have h := congrArg (· ≫ (α_ V.obj V.obj V.obj).inv) V.self_braid
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

/-- **The braided opposite of a vacuum passage** (Lemma 15.17): the product `c^* m`, the same unit and the same
self-passage (the laws of the product are those of `MoritaRealize.braidedOp`). -/
abbrev op : VacuumPassage D where
  obj := V.obj
  mul := D.adjoint V.self.map ≫ V.mul
  unit := V.unit
  mul_assoc := MoritaRealize.op_mul_assoc V.self_mul V.through_mul V.braid_rel
  unit_mul := MoritaRealize.op_unit_mul V.throughUnit
  mul_unit := MoritaRealize.op_mul_unit V.self_unit
  special := MoritaRealize.op_special V.self
  frobenius := MoritaRealize.op_frobenius V.self_mul V.through_mul V.braid_rel
  self := V.self
  self_adjoint := V.self_adjoint
  self_mul := by
    have hm : (V.mul ▷ V.obj) ≫ V.self.map = (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map) ≫
        (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.mul) :=
      V.self_mul
    show ((D.adjoint V.self.map ≫ V.mul) ▷ V.obj) ≫ V.self.map = (α_ V.obj V.obj V.obj).hom ≫
      (V.obj ◁ V.self.map) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
        (V.obj ◁ (D.adjoint V.self.map ≫ V.mul))
    rw [V.self_adjoint, comp_whiskerRight, Category.assoc, hm, MonoidalCategory.whiskerLeft_comp,
      reassoc_of% V.self_braid]
  self_unit := V.self_unit
  self_braid := V.self_braid

/-- The braided opposite of a vacuum passage has the same object. -/
@[simp] theorem op_obj : V.op.obj = V.obj := rfl

/-- The multiplication of the opposite block is the adjoint self-crossing followed by the
    multiplication. -/
@[simp] theorem op_mul : V.op.mul = D.adjoint V.self.map ≫ V.mul := rfl

/-- The braided opposite of a vacuum passage has the same unit. -/
@[simp] theorem op_unit : V.op.unit = V.unit := rfl

/-- The braided opposite of a vacuum passage has the same self-duality. -/
@[simp] theorem op_self : V.op.self = V.self := rfl

/-- **The separability projection of the braided opposite is that of the vacuum passage.** -/
theorem sepMorW_op :
    sepMorW D (D.adjoint V.self.map ≫ V.mul) V.unit V.self.map = sepMorW D V.mul V.unit V.self.map := by
  have hm : (V.obj ◁ V.mul) ≫ V.self.map = V.passPair ≫ (V.mul ▷ V.obj) := V.self_mul'
  have hcc : (V.self.map ▷ V.obj) ≫ (V.self.map ▷ V.obj) = 𝟙 _ := by
    rw [← comp_whiskerRight, V.self_invol, MonoidalCategory.id_whiskerRight]
  unfold sepMorW
  rw [V.self_adjoint, D.adjoint_comp, V.self_adjoint, reassoc_of% V.self_invol, reassoc_of% hm]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hcc, V.mul_assoc, Iso.inv_hom_id_assoc]

end VacuumPassage

namespace VacuumBlock

/-- **The braided opposite of a vacuum block** (Lemma 15.17): a vacuum block of the same dimension, its separability
projection being that of the block (`VacuumPassage.sepMorW_op`). -/
abbrev op (B : VacuumBlock D) : VacuumBlock D where
  toVacuumPassage := B.toVacuumPassage.op
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := B.unit_norm
  neutral := by
    show sepMorW D (D.adjoint B.self.map ≫ B.mul) B.unit B.self.map = _
    rw [B.toVacuumPassage.sepMorW_op]
    exact B.neutral

/-- The vacuum passage of the braided opposite block is the opposite of its vacuum passage. -/
@[simp] theorem op_toVacuumPassage (B : VacuumBlock D) : B.op.toVacuumPassage = B.toVacuumPassage.op := rfl

/-- The braided opposite of a vacuum block has the same dimension `d_B`. -/
@[simp] theorem op_dB (B : VacuumBlock D) : B.op.dB = B.dB := rfl

end VacuumBlock

/-! ### Vacuum blocks supported on an endomorphism of the unit -/

/-- **A vacuum block supported on an endomorphism `z` of the unit** (Lemma 15.17: the vacuum cut by a
central support): a vacuum passage whose unit has squared norm `d_B z` and whose separability projection formed with
the self-passage is `d_B⁻¹ η^* η`. -/
structure VacuumBlockAt (D : MonoidalDagger C) (z : 𝟙_ C ⟶ 𝟙_ C) extends VacuumPassage D where
  dB : ℝ
  dB_pos : 0 < dB
  unit_norm : unit ≫ D.adjoint unit = (dB : ℂ) • z
  neutral : sepMorW D mul unit self.map = ((dB : ℂ)⁻¹) • (D.adjoint unit ≫ unit)

namespace VacuumBlockAt

variable {z : 𝟙_ C ⟶ 𝟙_ C}

/-- **The braided opposite of a supported vacuum block** (Lemma 15.17): supported on the same endomorphism, of the
same dimension. -/
abbrev op (B : VacuumBlockAt D z) : VacuumBlockAt D z where
  toVacuumPassage := B.toVacuumPassage.op
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := B.unit_norm
  neutral := by
    show sepMorW D (D.adjoint B.self.map ≫ B.mul) B.unit B.self.map = _
    rw [B.toVacuumPassage.sepMorW_op]
    exact B.neutral

/-- The vacuum passage of the braided opposite of a block at `z` is the opposite of its vacuum
    passage. -/
@[simp] theorem op_toVacuumPassage (B : VacuumBlockAt D z) : B.op.toVacuumPassage = B.toVacuumPassage.op := rfl

/-- The braided opposite of a vacuum block at `z` has the same dimension `d_B`. -/
@[simp] theorem op_dB (B : VacuumBlockAt D z) : B.op.dB = B.dB := rfl

end VacuumBlockAt

end SymPlGH.Evaluation.Odd.Structure
