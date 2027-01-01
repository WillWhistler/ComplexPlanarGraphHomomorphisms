module

public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Core.PoweredSourceCubeRangeOverlap

/-!
# The reflected charged four-cycle in the original palette

Exchange the two physical shores and conjugate the original
four bundles. The carrier current is then the positive power
on the left, with the right probe in its original colour order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {q period copies : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "cur[" z "]" => (fun _ : Fin 1 => z)
local notation "leftSite" => site[false]
local notation "rightSite" => site[true]
local notation "leftPins" => leftColourEmbedding q q
local notation "rightPins" => controlEmbedding q q
local notation "H" => physicalPinChart leftPins
local notation "K" => physicalPinChart rightPins

/-- The reflected crossing uses the same four-cycle with both
original power labels, and the conjugate mark in the original field. -/
def placedRightChargedCycle (a b : Fin period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : (-(copies : R.PortCurrent)).1 = (b.val : ZMod R.leftOrder) - (a.val : ZMod R.leftOrder))
    (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append rightSite leftSite) (Fin.append leftSite rightSite)
      (Fin.append cur[0] cur[↑copies]) (Fin.append cur[↑copies] cur[0]) :=
  let G := AllBoundaryFourCycle.chargedPassage R.transpose a b rightDivides leftDivides
    (current := -(copies : R.transpose.PortCurrent)) grade
  let F := G.swapShores.conjugate mirror
  F.castWordsAndCurrents (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    (by
      funext i
      fin_cases i
      · change -(0 : R.PortCurrent) = 0
        exact neg_zero
      · change -(-(copies : R.PortCurrent)) = (copies : R.PortCurrent)
        exact neg_neg _)
    (by
      funext i
      fin_cases i
      · change -(-(copies : R.PortCurrent)) = (copies : R.PortCurrent)
        exact neg_neg _
      · change -(0 : R.PortCurrent) = 0
        exact neg_zero)

/-- The literal right ratio at the original input and output. -/
def rightChargedCycleMatrix (embed : P.field.K →+* ℂ) (a b : Fin period) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun y x =>
    let ratio := poweredRightRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) x.1 y.2
    ratio y.1 * star (ratio x.2)

/-- The reflected cycle has precisely the outer products of the
original right ratio. -/
theorem rightChargedCycleMatrix_block (embed : P.field.K →+* ℂ) (a b : Fin period) (l w : Fin q) :
    let v := poweredRightRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) w l
    passageBlock (rightChargedCycleMatrix embed a b) l w = vecMulVec v (star v) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The whole exact right passage at the positive left current. -/
theorem table_map_rightChargedCycle (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (a b : Fin period) (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : (-(copies : R.PortCurrent)).1 = (b.val : ZMod R.leftOrder) - (a.val : ZMod R.leftOrder))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1) :
    (placedRightChargedCycle a b leftDivides rightDivides grade mirror).table.map embed =
      orderedProductChart H K * rightChargedCycleMatrix embed a b * (orderedProductChart K H)ᴴ := by
  let G := AllBoundaryFourCycle.chargedPassage R.transpose a b rightDivides leftDivides
    (current := -(copies : R.transpose.PortCurrent)) grade
  let F := placedRightChargedCycle a b leftDivides rightDivides grade mirror
  let U := rightChargedCycleMatrix embed a b
  let E := returnAppendPins rightPins leftPins
  let I := returnAppendPins leftPins rightPins
  let emb : P.transpose.field.K →+* ℂ := embed
  have oppositeRead : (G.table.submatrix E I).map emb = leftChargedCycleMatrix (P := P.transpose) emb a b := by
    let A := leftChargedCycleMatrix (P := P.transpose) emb a b
    have complete := table_map_leftChargedCycle (P := P.transpose) (R := R.transpose)
      emb a b rightDivides leftDivides (d := -(copies : R.transpose.PortCurrent)) grade
      (fun x y => torsion y x) (fun x y => unit y x)
    rw [← Matrix.submatrix_map, complete, ← physicalPinChart_returnAppendPins, ← physicalPinChart_returnAppendPins]
    change (physicalPinChart E * A * (physicalPinChart I)ᴴ).submatrix E I = A
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (Fin q × Fin q)) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (Fin q × Fin q)) _,
      ← Matrix.conjTranspose_submatrix, Equiv.coe_refl,physicalPinChart_read,
      Matrix.submatrix_id_id, physicalPinChart_read, Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have actualRead : (F.table.submatrix I E).map embed = U := by
    ext ⟨j,l⟩ ⟨w,i⟩
    change embed (F.table (Fin.append cur[Sum.inl j] cur[Sum.inr l]) (Fin.append cur[Sum.inr w] cur[Sum.inl i])) = _
    have out : Fin.append cur[Sum.inl j] cur[Sum.inr l] = Sum.swap ∘ Fin.append cur[Sum.inr j] cur[Sum.inl l] := by
      funext k
      fin_cases k <;> rfl
    have input : Fin.append cur[Sum.inr w] cur[Sum.inl i] =
        Sum.swap ∘ Fin.append cur[Sum.inl w] cur[Sum.inr i] := by
      funext k
      fin_cases k <;> rfl
    have castTable : F.table = (G.swapShores.conjugate mirror).table :=
      table_castWordsAndCurrents (G.swapShores.conjugate mirror) _ _ _ _
    have conjugated : (G.swapShores.conjugate mirror).table = G.swapShores.table.map conj :=
      table_conjugate G.swapShores mirror conj edge left right
    have turn := G.table_swapShores (Fin.append cur[Sum.inr j] cur[Sum.inl l])
      (Fin.append cur[Sum.inl w] cur[Sum.inr i])
    rw [castTable,conjugated]
    change embed (conj (G.swapShores.table (Fin.append cur[Sum.inl j] cur[Sum.inr l])
      (Fin.append cur[Sum.inr w] cur[Sum.inl i]))) = _
    rw [compatible,out,input,turn]
    have h := congrArg (fun T : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ => T (j,l) (w,i)) oppositeRead
    change embed (G.table (Fin.append cur[Sum.inr j] cur[Sum.inl l])
      (Fin.append cur[Sum.inl w] cur[Sum.inr i])) = _ at h
    rw [h]
    simp only [U,rightChargedCycleMatrix,Matrix.of_apply,poweredRightRatio,leftPowerSourceMatrix,
      leftChargedCycleMatrix,leftChargedCycleVector,leftPowerRows,Presentation.transpose,emb,star_mul,star_star]
    ring
  simpa only [map_one,one_smul,Matrix.mul_one,transportCodePassage,Matrix.one_kronecker_one,
    Matrix.one_mul,Matrix.conjTranspose_one] using
    F.table_map_numberedCarrierPassage rightPins leftPins controlEmbedding_complete leftColourEmbedding_complete
      embed (1 : Matrix (Fin q) (Fin q) ℂ) U (1 : P.field.K)
      (by simpa only [map_one,one_smul,transportCodePassage,Matrix.one_kronecker_one,
        Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one] using actualRead)

end SymPlGH.TwoSorted.FieldReaderCycle
