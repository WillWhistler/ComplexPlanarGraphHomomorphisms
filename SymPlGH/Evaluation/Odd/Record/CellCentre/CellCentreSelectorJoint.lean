module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelectorThree
public import SymPlGH.Evaluation.Odd.Record.JointSelectorExpand

/-!
# The multiplier of the centre selector on the three-reader pieces is the joint selector

Lemma 15.17, (A), Lemma 15.17.

The right multiplier of a slot at a point is the right multiplication by the copairing column of the slot
(`oldMult_eq_cupMult`). So for a controlled first marginal `F` the operator
`G = Σ_(z, b, p) conj(F((b, p), z)) R(γ_x(e_z)) B_J(b) B^R(p_R) B^L(p_L)` of `RNatCell.placeCut_three_cell` is the right
multiplication by the joint selector of the ordered word `J ⊗ (O ⊗ L)` mapped by `M(z, (b, (p_R, p_L))) =
conj(F((b, (p_L, p_R)), z))`, at the comparison slot, the old places and the place of the centre
(`centreJointSelector`, `rightMulM_centreJointSelector`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

/-- **The right multiplier of a slot at a point is the right multiplication by its copairing column**. -/
theorem oldMult_eq_cupMult {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
    (R : C.FrameResolution k) (s : σ) (i : Fin (Fintype.card (C.X s))) (x : (F.code s).H) :
    CentreSelector.oldMult (F.code s) (fun h => rightMulM R.toSlotFrame.mul (R.copyImage s i h)) x =
      JointSelector.cupMult R s i x := by
  unfold CentreSelector.oldMult JointSelector.cupMult
  refine Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (fun t => t • _) ?_
  simp only [FrobCode.starVec, CentreSelector.slotPointCol, Matrix.of_apply, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- **The multiplier with the old places swapped is the joint selector**: for `F'` on `J × (L × O)`,
`Σ_(z, y) conj(F'(y, z)) R(γ_Z(e_z)) B_J(y_J) B_O(y_O) B_L(y_L) = R(g)` for the joint selector of
`M(z, (b, (o, l))) = conj(F'((b, (l, o)), z))`. -/
theorem rightMulM_jointSelector_swap {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords}
    {k : ℕ} (R : C.FrameResolution k) (sL sO sJ sZ : σ)
    (F' : (F.code sJ).H × ((F.code sL).H × (F.code sO).H) → (F.code sZ).H → ℂ)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) :
    ∑ z, ∑ y, star (F' y z) •
        (rightMulM R.toSlotFrame.mul (R.copyImage sZ iZ z) *
          (CentreSelector.oldMult (F.code sJ) (fun b => rightMulM R.toSlotFrame.mul (R.copyImage sJ iJ b)) y.1 *
            (CentreSelector.oldMult (F.code sO) (fun h => rightMulM R.toSlotFrame.mul (R.copyImage sO iO h)) y.2.2 *
              CentreSelector.oldMult (F.code sL) (fun h => rightMulM R.toSlotFrame.mul (R.copyImage sL iL h)) y.2.1))) =
      rightMulM R.toSlotFrame.mul (JointSelector.jointSelector R sL sO sJ sZ
        (Matrix.of fun z y => star (F' (y.1, (y.2.2, y.2.1)) z)) iL iO iJ iZ) := by
  rw [JointSelector.rightMulM_jointSelector]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) _ _ fun y => ?_
  simp only [oldMult_eq_cupMult, Matrix.mul_assoc, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.prodComm_apply, Prod.map, Prod.fst_swap, Prod.snd_swap]

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}

/-- **The map of the ordered word of a controlled first marginal**:
`M(z, (b, (p_R, p_L))) = conj(F((b, (p_L, p_R)), z))`. -/
def marginalWordMap (a : Fin 2)
    (F' : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → ℂ) :
    Matrix ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H
      (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H ×
        (((openedNewCodes Dt L).family.code (Sum.inl true)).H × ((openedNewCodes Dt L).family.code (Sum.inl false)).H))
      ℂ :=
  Matrix.of fun z y => star (F' (y.1, (y.2.2, y.2.1)) z)

/-- **The centre selector of a controlled first marginal on a three-reader piece**: the joint selector of
`J ⊗ (O ⊗ L)` mapped by `marginalWordMap F'`, at the slot `i` of the comparison code, the old places `c` and the
place `x` of the centre. -/
def centreJointSelector (R' : Cd.FrameResolution k) (a : Fin 2)
    (F' : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → ℂ)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) : Fin k → ℂ :=
  JointSelector.jointSelector R' (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a)) (Sum.inr RNatSort.centre)
    (marginalWordMap a F') c.1 c.2 i x

/-- **The multiplier of the centre selector on a three-reader piece is the joint selector**:
`Σ_(z, b, p) conj(F((b, p), z)) R(γ_x(e_z)) B_J(b) B^R(p_R) B^L(p_L) = R(g)`. -/
theorem rightMulM_centreJointSelector (R' : Cd.FrameResolution k) (a : Fin 2)
    (F' : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → ℂ)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    ∑ z, ∑ y, star (F' y z) •
        (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inr RNatSort.centre) x z) *
          (CentreSelector.oldMult ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a)))
              (fun b => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp a)) i b)) y.1 *
            (CentreSelector.oldMult ((openedNewCodes Dt L).family.code (Sum.inl true))
                (fun h => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 h)) y.2.2 *
              CentreSelector.oldMult ((openedNewCodes Dt L).family.code (Sum.inl false))
                (fun h => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 h)) y.2.1))) =
      rightMulM R'.toSlotFrame.mul (centreJointSelector R' a F' i c x) := by
  exact rightMulM_jointSelector_swap R' (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a))
    (Sum.inr RNatSort.centre) F' c.1 c.2 i x

end SymPlGH.Evaluation.Odd.Record
