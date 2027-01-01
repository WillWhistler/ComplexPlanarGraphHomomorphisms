module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedArmOrder
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamPieces

/-!
# Name the actual site circuit in the exchanged wheel order

The arm order and the new leaf pairing name the same fixed
three-port circuit positions. A signed arm remains on the
site shore and a leaf retains both named rails in row-column
order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Bridge.RotationContour (finRotate_value)
open scoped Classical

variable (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (v : PublicExteriorSite input) (n : ℕ)
    (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)
    (place : Fin (n+1) ≃ CheckerboardPrintedArms input v)

abbrev oldPlace := (finCongr count.symm).trans (checkerboardPrintedArmOrder input success v)
abbrev BlackFaceNativeExchangedSiteWord.oldLeaf := checkerboardPrintedArmLeafPair input well success v
open BlackFaceNativeExchangedSiteWord
abbrev newLeaf := checkerboardExchangedSiteLeafPair input success seed v well
abbrev turn_blackFaceNativeExchangedSiteWord := checkerboardExchangedSiteRotation input success seed v

/-- The arms and the leaves have separate permutations of their
original names. The two rails within a leaf keep their order. -/
def checkerboardNativeExchangedSiteNames : Equiv.Perm (CheckerboardSiteRailSlot input v) :=
  ((oldPlace input success v n count).symm.trans place).sumCongr
    ((((oldPlace input success v n count).trans (oldLeaf input well success v)).symm.trans
      (place.trans (newLeaf input well success seed v))).prodCongr (Equiv.refl (Fin 2)))

/-- This exact index can be used on the original charged site
circuit, whose port roles are arm, row and column in each block. -/
def checkerboardNativeExchangedSiteWord : Fin (checkerboardSiteArity n) ≃ CheckerboardSiteRailSlot input v :=
  (checkerboardSiteRailSlot input well success v n count).trans
    (checkerboardNativeExchangedSiteNames input well success seed v n count place)

abbrev BlackFaceNativeExchangedSiteWord.name := checkerboardNativeExchangedSiteWord input well success seed v n count place
abbrev BlackFaceNativeExchangedSiteWord.index := checkerboardSiteTripleIndex n

/-- The exchanged site word names the arm at each arm position. -/
@[simp] theorem checkerboardNativeExchangedSiteWord_arm (a : Fin (n+1)) :
    name input well success seed v n count place (index n (a,0)) = .inl (place a) := by
  unfold name checkerboardNativeExchangedSiteWord
  rw [Equiv.trans_apply,checkerboardSiteRailSlot_arm]
  change Sum.inl (place ((oldPlace input success v n count).symm ((oldPlace input success v n count) a))) = _
  rw [Equiv.symm_apply_apply]

/-- The exchanged site word names the leaves at the leaf positions. -/
@[simp] theorem checkerboardNativeExchangedSiteWord_leaf (a : Fin (n+1)) (k : Fin 2) :
    name input well success seed v n count place (index n (a,k.succ)) =
      .inr (newLeaf input well success seed v (place a),k) := by
  unfold name checkerboardNativeExchangedSiteWord
  rw [Equiv.trans_apply,checkerboardSiteRailSlot_leaf]
  let before := (oldPlace input success v n count).trans (oldLeaf input well success v)
  change Sum.inr (newLeaf input well success seed v (place (before.symm (before a))),k) = _
  rw [Equiv.symm_apply_apply]

private theorem step_inside (a : Fin (n+1)) (k : Fin 2) :
    finRotate (checkerboardSiteArity n) (index n (a,k.castAdd 1)) = index n (a,k.succ) := by
  apply Fin.ext
  simp only [finRotate_value,checkerboardSiteTripleIndex_val,checkerboardSiteArity_eq,Fin.val_castAdd,Fin.val_succ]
  have aBound := a.isLt
  have kBound := k.isLt
  split <;> omega

private theorem step_between (a : Fin (n+1)) :
    finRotate (checkerboardSiteArity n) (index n (a,2)) = index n (finRotate (n+1) a,0) := by
  apply Fin.ext
  simp only [finRotate_value,checkerboardSiteTripleIndex_val,checkerboardSiteArity_eq]
  have aBound := a.isLt
  split <;> split <;> omega

/-- Consecutive named site slots give precisely the three arms
of each return step in the positive exchanged rotation. -/
theorem checkerboardNativeExchangedSiteWord_next
    (consecutive : ∀ a, place (finRotate (n+1) a) = checkerboardExchangedSiteArmRotation input success seed v well (place a))
    (i : Fin (checkerboardSiteArity n)) :
    name input well success seed v n count place (finRotate (checkerboardSiteArity n) i) =
      turn_blackFaceNativeExchangedSiteWord input success seed v (name input well success seed v n count place i) := by
  obtain ⟨⟨a,k⟩,rfl⟩ := (index n).surjective i
  have choices : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases choices k with rfl | rfl | rfl
  · have step : finRotate (checkerboardSiteArity n) (index n (a,0)) = index n (a,(0 : Fin 2).succ) :=
      step_inside n a 0
    rw [step,checkerboardNativeExchangedSiteWord_leaf,checkerboardNativeExchangedSiteWord_arm]
    exact (checkerboardExchangedSiteRotation_arm input success seed v well (place a)).symm
  · have step : finRotate (checkerboardSiteArity n) (index n (a,(0 : Fin 2).succ)) = index n (a,(1 : Fin 2).succ) :=
      step_inside n a 1
    change name input well success seed v n count place (finRotate (checkerboardSiteArity n) (index n (a,(0 : Fin 2).succ))) =
      turn_blackFaceNativeExchangedSiteWord input success seed v (name input well success seed v n count place (index n (a,(0 : Fin 2).succ)))
    rw [step,checkerboardNativeExchangedSiteWord_leaf,checkerboardNativeExchangedSiteWord_leaf]
    exact (checkerboardExchangedSiteRotation_leaf_zero input success seed v (newLeaf input well success seed v (place a))).symm
  · rw [step_between,checkerboardNativeExchangedSiteWord_arm,consecutive]
    change Sum.inl (checkerboardExchangedSiteArmRotation input success seed v well (place a)) =
      turn_blackFaceNativeExchangedSiteWord input success seed v (name input well success seed v n count place (index n (a,(1 : Fin 2).succ)))
    rw [checkerboardNativeExchangedSiteWord_leaf]
    exact (checkerboardExchangedSiteRotation_leaf_one input success seed v well (newLeaf input well success seed v (place a))).symm

/-- A changed name stays in the same physical role and hence in
the same shore of the fixed native palette. -/
theorem checkerboardNativeExchangedSiteNames_shore (p : CheckerboardSiteRailSlot input v) :
    checkerboardNativeWireShore input success (checkerboardSiteSlotWire input success v
      (checkerboardNativeExchangedSiteNames input well success seed v n count place p)) =
      checkerboardNativeWireShore input success (checkerboardSiteSlotWire input success v p) := by
  rcases p with a | ⟨leaf,k⟩
  · exact (checkerboardSiteSlotWire_arm_shore input success v _).trans
      (checkerboardSiteSlotWire_arm_shore input success v a).symm
  · rfl

end SymPlGH.Record
