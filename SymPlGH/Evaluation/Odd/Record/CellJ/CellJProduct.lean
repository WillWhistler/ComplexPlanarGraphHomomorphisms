module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRange
public import SymPlGH.Evaluation.Odd.Chains.PairTwist
public import SymPlGH.Evaluation.Odd.Fine.CodedStrand

/-!
# The product of the comparison code on two pairs of host letters and its unit (Lemma 15.17)

Lemma 15.17 (with the product (x_1, y_1)(x_2, y_2) := the sum of (nu(x_2' (x) x_1'),
nu(y_1' (x) y_2)) and the unscaled unit iota (x) iota / d_B, J is an algebra; the product is the braided
product of the braided opposite of C and of C, with middle passage r_(C,C); the braid relation and the product
naturality of the crossings give associativity).

At a cut with crossings:

* `CutCrossingsCore.hostCablePassage`, `CutCrossingsCore.braidedHost`: the host with its cable, a host with a braided
  self-passage (`Chains.BraidedHost`): the cable passes the host product and unit in both slots and satisfies the
  braid relation (the laws of the host cable);
* `CutCrossingsCore.pairMulRaw_eq_pairMul`: the product before scaling is the pair product of the braided host, the
  twisted product of the braided opposite of the host and the host through the cable;
* `CutCrossingsCore.pairMulRaw_unit_left`, `_right`, `CutCrossingsCore.pairMulRaw_assoc`: hence the pair of host
  units is a two-sided unit of the product and the product is associative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace CutStrands

variable (K : CutStrands R)

/-- The unit of the host. -/
abbrev hostUnitPt : 𝟙_ C ⟶ K.hostObj := (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)

/-- **The pair of host units**, the unscaled unit of the product. -/
abbrev unitPair : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj := ptensor K.hostUnitPt K.hostUnitPt

end CutStrands

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- The host cable as a unitary passage of the host through itself. -/
def hostCablePassage : Passage D K.hostObj K.hostObj where
  map := Cr.hostCable
  unitary_left := Cr.hostCable_unitary'
  unitary_right := Cr.hostCable_unitary

/-- **The host of a cut with its cable is a host with a braided self-passage** (Lemma 15.16): the cable passes the
product and the unit of the host in both slots and satisfies the braid relation. -/
def braidedHost : Chains.BraidedHost D where
  toFrobeniusAlgebra := Cr.hostAlgebra
  self := Cr.hostCablePassage
  mulNatural := Cr.hostCable_passing_mul
  through_mul := Cr.hostCable_passed_mul
  unitFlip := Cr.hostCable_passing_unit
  throughUnit := by
    change (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) ≫ Cr.hostCable =
      (λ_ K.hostObj).inv ≫ (K.hostUnitPt ▷ K.hostObj)
    rw [Cr.hostCable_passed_unit, Iso.inv_hom_id_assoc]
  braid := by
    have h := Cr.hostCable_braid
    unfold Chains.MoritaRealize.BraidRel
    change (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv
    rw [← cancel_mono (α_ K.hostObj K.hostObj K.hostObj).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h

/-- **The product before scaling is the pair product of the braided host** (Lemma 15.17): the twisted product of
the braided opposite of the host and the host through the cable. -/
theorem pairMulRaw_eq_pairMul : Cr.pairMulRaw = Cr.braidedHost.pairMul :=
  Cr.braidedHost.pairMul_eq.symm

/-- **The pair of units is a left unit of the product before scaling.** -/
theorem pairMulRaw_unit_left :
    (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (K.unitPair ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw =
      𝟙 (K.hostObj ⊗ K.hostObj) := by
  rw [Cr.pairMulRaw_eq_pairMul]
  exact Cr.braidedHost.pairMul_unit_left

/-- **The pair of units is a right unit of the product before scaling.** -/
theorem pairMulRaw_unit_right :
    (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁ K.unitPair) ≫ Cr.pairMulRaw =
      𝟙 (K.hostObj ⊗ K.hostObj) := by
  rw [Cr.pairMulRaw_eq_pairMul]
  exact Cr.braidedHost.pairMul_unit_right

/-- **The product before scaling is associative** (Lemma 15.17). -/
theorem pairMulRaw_assoc : (Cr.pairMulRaw ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw =
    (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).hom ≫
      ((K.hostObj ⊗ K.hostObj) ◁ Cr.pairMulRaw) ≫ Cr.pairMulRaw := by
  rw [Cr.pairMulRaw_eq_pairMul]
  exact Cr.braidedHost.pairMul_assoc

end CutCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
