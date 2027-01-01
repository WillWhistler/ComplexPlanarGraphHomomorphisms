module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundle
public import SymPlGH.Evaluation.Odd.Fine.HostChartFlat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right multiplication by the relative unit of a bundle (Section 15)

Lemma 15.17 (the product of a bundle over the COPY algebra `K` of the points of a pair is
balanced over `K`), Lemma 15.17 (the image of the pair in a new code: its left and right
multiplications are those of the points of the pair).

For the reads of a code at every point pair (`BundleCodeReads`), the relative unit `rel b` (the unit read at the
points) acts by right multiplication as the right action of `K` through the passage, on the projection:

* `BundleCodeReads.m_right`: the product before scaling is right linear over `K` in its second input (`jt_right` with
  the right law of the product read);
* `BundleCodeReads.U_point_right`: the unit read at a point is the right action of the point on the unit column;
* `BundleCodeReads.rel_rightMul`: with `a b = 1`, the product scaled by `a` applied on the right to the relative unit
  at `t` is the right action of `t` through the passage on the projection (the mirror of `rel_leftMul`).

At the cell of a support pair, the code of the centre has this law at every pin tuple (`RNatCell.zRel_rightMul`).
The reading at every point pair of an actual map is diagonal in the points of the pair (`RNatCell.pairReadAll_pinDiag`):
it commutes with the left multiplications of the one-slot algebra (`RNatCell.pairReadAll_left`), the point
projections among them (`pinDiag_of_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

section PinDiag

variable {X U V : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- **A matrix commuting with the point projections of the pins is diagonal in the pins.** -/
theorem pinDiag_of_comm {f : Matrix (X × V) (X × U) ℂ}
    (h : ∀ t, f * (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix V V ℂ)) * f)
    {a a' : X} (ha : a' ≠ a) (v : V) (u : U) : f (a', v) (a, u) = 0 := by
  have h1 := congrFun (congrFun (h a) (a', v)) (a, u)
  simp only [leftMulR_copyReg, Matrix.mul_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Pi.single_apply, ha, ite_false, zero_mul, mul_ite, mul_one, mul_zero, ite_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  simpa using h1

end PinDiag

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Codes.BundleCodeReads

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- **The product before scaling is right linear over `K` in its second input**: the right action through the cable
of the passages is the right action through the passage after the product (`jt_right`, `M_right`). -/
theorem m_right (z : X → ℂ) : R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ passRightAct (copyReg X) R.PT z) =
    passRightAct (copyReg X) R.PT z * R.m := by
  rw [BundleCodeReads.m, BundleCodeReads.J, Matrix.mul_assoc,
    jt_right (copyReg X) copyReg_assoc R.PT R.PT R.T_passLeft z, ← Matrix.mul_assoc, R.M_right z, Matrix.mul_assoc]

/-- The unit column acted on the right by `z` through the trivial passage is the column of `z`. -/
theorem passRightAct_trivial_colA (z : X → ℂ) :
    passRightAct (copyReg X) (RefPassage.trivial X ℂ) z * colA X =
      Matrix.of fun (p : X × Unit) (_ : Unit) => z p.1 := by
  ext ⟨a, ⟨⟩⟩ ⟨⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, passRightAct_trivial_apply]

/-- **The unit read at a point is the right action of the point on the unit column** (`U_right`). -/
theorem U_point_right (t : X) : R.U.submatrix id (fun _ : Unit => (t, ())) =
    passRightAct (copyReg X) R.PT (Pi.single t 1) * R.η₀ := by
  rw [BundleCodeReads.η₀, ← Matrix.mul_assoc, ← R.U_right, Matrix.mul_assoc, passRightAct_trivial_colA]
  ext h ⟨⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply]

/-- Placing a unit after a column moved by `A` is moving the first factor by `A`. -/
theorem insertRightUnit_one_kron_mul {Z : Type} [Fintype Z] [DecidableEq Z] (A : Matrix Z Z ℂ)
    (η : Matrix Z Unit ℂ) : insertRightUnit (A * η) = ((1 : Matrix Z Z ℂ) ⊗ₖ A) * insertRightUnit η := by
  ext ⟨z, z'⟩ w
  simp only [insertRightUnit, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, id]
  by_cases h : z = w
  · subst h
    simp
  · simp [h]

/-- **The right multiplication by the image of a point is the right action of the point on the projection**
(Section 15): with `a b = 1`, the product scaled by `a` applied on the right to the relative unit at `t`
is the right action of `t` through the passage, on the projection. -/
theorem rel_rightMul {a b : ℂ} (hab : a * b = 1) (t : X) :
    frobeniusRightAction (a • R.m) (Matrix.of fun h (_ : Unit) => R.rel b h t) =
      passRightAct (copyReg X) R.PT (Pi.single t 1) * R.E := by
  have hcol : (Matrix.of fun h (_ : Unit) => R.rel b h t) =
      b • (passRightAct (copyReg X) R.PT (Pi.single t 1) * R.η₀) := by
    rw [← R.U_point_right t]
    ext h ⟨⟩
    simp [BundleCodeReads.rel]
  rw [frobeniusRightAction, hcol, Fine.insertRightUnit_smul, insertRightUnit_one_kron_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hab, one_smul, ← Matrix.mul_assoc, R.m_right, Matrix.mul_assoc, R.m_unitRight]

end SymPlGH.Evaluation.Odd.Codes.BundleCodeReads

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY

/-- **The reading at every point pair of an actual map is diagonal in the points of the pair** (Lemma 15.17, the
opened `A`-actions): it commutes with the point projections of the one-slot algebra. -/
theorem pairReadAll_pinDiag {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {a a' : oneSlotPt S} (ha : a' ≠ a) (v : wordTy (YB) ((CBaseY) W)) (u : wordTy (YB) ((CBaseY) U)) :
    pairReadAll Y g (a', v) (a, u) = 0 :=
  pinDiag_of_comm (fun t => pairReadAll_left Y hg t) ha v u

end SymPlGH.Evaluation.Odd.Record.RNatCell
