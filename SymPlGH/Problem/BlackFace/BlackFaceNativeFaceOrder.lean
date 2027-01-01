module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeFaceDartOrder
public import SymPlGH.Problem.BlackFace.BlackFaceNativeCouponOrder
public import SymPlGH.Bridge.RotationContourNoncrossing
public import SymPlGH.Source.OrientedCyclePairing

/-!
# The centre rotation and the flattened face word

The physical wheel reverses the direction of the visits at the
centre while retaining the order of the two rails within a visit.
Reversing the whole flattened word reverses both. Exchanging the
rails at every visit is visible to the original trace tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Bridge.RotationContour (finRotate_value)
open scoped BigOperators Classical

/-- Reverse visits and keep their internal rail order. -/
def checkerboardFaceWheelOrder (n : ℕ) : Fin (n*2) ≃ Fin n × Fin 2 :=
  finProdFinEquiv.symm.trans (Fin.revPerm.prodCongr (Equiv.refl _))

/-- The centre advances through both rails before moving to the
preceding visit in the original printed contour. -/
def checkerboardFaceWheelSuccessor {n : ℕ} (p : Fin n × Fin 2) : Fin n × Fin 2 :=
  if p.2 = 0 then (p.1,1) else ((finRotate n).symm p.1,0)

private theorem flattenedStep_zero {n : ℕ} (j : Fin n) :
    finRotate (n*2) (finProdFinEquiv (j,(0 : Fin 2))) = finProdFinEquiv (j,(1 : Fin 2)) := by
  apply Fin.ext
  simp only [finRotate_value, finProdFinEquiv_apply_val]
  have jBound := j.isLt
  split <;> omega

private theorem flattenedStep_one {n : ℕ} (j : Fin n) :
    finRotate (n*2) (finProdFinEquiv (j,(1 : Fin 2))) = finProdFinEquiv (finRotate n j,(0 : Fin 2)) := by
  apply Fin.ext
  simp only [finRotate_value, finProdFinEquiv_apply_val]
  have jBound := j.isLt
  split <;> split <;> omega

private theorem checkerboardFaceWheelOrder_at_pair {n : ℕ} (j : Fin n) (rail : Fin 2) :
    checkerboardFaceWheelOrder n (finProdFinEquiv (j,rail)) = (j.rev,rail) := by
  simp [checkerboardFaceWheelOrder]

/-- The index reversing only the order of visits reads the exact
ribbon successor even at the last rail. -/
theorem checkerboardFaceWheelOrder_next {n : ℕ} (i : Fin (n*2)) :
    checkerboardFaceWheelOrder n (finRotate (n*2) i) =
      checkerboardFaceWheelSuccessor (checkerboardFaceWheelOrder n i) := by
  obtain ⟨⟨j,rail⟩,rfl⟩ := finProdFinEquiv.surjective i
  have two : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  rcases two rail with rfl | rfl
  · rw [flattenedStep_zero,checkerboardFaceWheelOrder_at_pair,checkerboardFaceWheelOrder_at_pair]
    rfl
  · rw [flattenedStep_one,checkerboardFaceWheelOrder_at_pair,checkerboardFaceWheelOrder_at_pair]
    change ((finRotate n j).rev,(0 : Fin 2)) = ((finRotate n).symm j.rev,0)
    rw [finRotate_symm_apply_rev]

private def reversedFlat (n : ℕ) : Fin (n*2) ≃ Fin n × Fin 2 :=
  Fin.revPerm.trans finProdFinEquiv.symm

private theorem reversedFlat_at_pair {n : ℕ} (j : Fin n) (rail : Fin 2) :
    reversedFlat n (finProdFinEquiv (j,rail)) = (j.rev,rail.rev) := by
  apply finProdFinEquiv.injective
  rw [reversedFlat,Equiv.trans_apply,Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [Fin.revPerm_apply,Fin.val_rev,finProdFinEquiv_apply_val]
  have jBound := j.isLt
  have railBound := rail.isLt
  omega

/-- The visit-wise order differs from reversing the flat word
by exchanging the two rail addresses at each visit. -/
theorem checkerboardFaceWheelOrder_eq_swap_reversedFlat {n : ℕ} (i : Fin (n*2)) :
    let flat := ((Fin.revPerm : Equiv.Perm (Fin (n*2))).trans finProdFinEquiv.symm) i
    checkerboardFaceWheelOrder n i = (flat.1,flat.2.rev) := by
  obtain ⟨⟨j,rail⟩,rfl⟩ := finProdFinEquiv.surjective i
  change checkerboardFaceWheelOrder n (finProdFinEquiv (j,rail)) =
    ((reversedFlat n (finProdFinEquiv (j,rail))).1,(reversedFlat n (finProdFinEquiv (j,rail))).2.rev)
  rw [reversedFlat_at_pair]
  simp [checkerboardFaceWheelOrder]

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (f : CheckerboardNativeFace input seed)

abbrev BlackFaceNativeFaceOrder.width := checkerboardNativeFaceWidth input seed f
open BlackFaceNativeFaceOrder
abbrev BlackFaceNativeFaceOrder.order := checkerboardFaceWheelOrder (width input seed f)
abbrev BlackFaceNativeFaceOrder.dart (p : Fin (width input seed f) × Fin 2) :=
  checkerboardNativeSocketDart input success seed (.inr (.inr f)) p
abbrev BlackFaceNativeFaceOrder.row := (checkerboardNativeRotationRows input success seed).rotation

private theorem native_next (p : Fin (width input seed f) × Fin 2) :
    row input success seed (dart input success seed f p) =
      dart input success seed f (checkerboardFaceWheelSuccessor p) := by
  rcases p with ⟨j,rail⟩
  fin_cases rail
  · exact checkerboardNativeFaceDart_next_zero input success seed f j
  · exact checkerboardNativeFaceDart_next_one input success seed f j

/-- The visit-wise index is the exact order of the real compiled
face darts, keeping all original rail names. -/
theorem checkerboardNativeFaceWheelOrder_next (i : Fin (width input seed f*2)) :
    dart input success seed f (order input seed f (finRotate (width input seed f*2) i)) =
      row input success seed (dart input success seed f (order input seed f i)) := by
  rw [checkerboardFaceWheelOrder_next,native_next]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (current : Fin (checkerboardNativeFaceWidth input seed f*2) → R.PortCurrent)
    (trace : MarkedRectangularOperator R (fun _ : Fin (checkerboardNativeFaceWidth input seed f*2) => false)
      Fin.elim0 current Fin.elim0)

end SymPlGH.Record
