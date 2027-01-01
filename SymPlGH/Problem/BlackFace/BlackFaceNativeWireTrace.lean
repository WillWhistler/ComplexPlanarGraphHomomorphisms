module

public import SymPlGH.Problem.RepeatedMarkedBoundary
public import SymPlGH.Problem.Marked.MarkedDihedralBoundary
public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Bridge.RotationContourNoncrossing

/-!
# Actual checkerboard face traces from evaluation wires

There is one original left-shore cap at each gap between visits.
A cyclic change of cut puts its last endpoint first, so the contour
reverses the interleaved row and column input word of the face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open SymPlGH.Bridge.RotationContour (finRotate_value)
open SymPlGH.Source.Permutation (finRotate_symm_apply_rev)
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

abbrev BlackFaceNativeWireTrace.capWord := fun _ : Fin 2 => false
open BlackFaceNativeWireTrace
abbrev BlackFaceNativeWireTrace.faceWord (n : ℕ) := fun _ : Fin (n*2) => false

variable (cap : ResidueBoundaryGadget R capWord)

/-- Retain the repeated cap and move the final endpoint to the
front of the physical contour. The graph and mark lists stay fixed. -/
def nativeFaceWireBoundary (n : ℕ) : ResidueBoundaryGadget R (faceWord n) :=
  let repeated := cap.repeatedBoundary n
  let step := finRotate (n*2)
  repeated.reindexMarkedPorts step.symm (repeated.ordered.reindex_dihedral step.symm
    (Or.inl (fun i => by change step.symm (step i) = step (step.symm i); simp)))

/-- The face wire boundary has the `n`-fold repeated cap diagram as input. -/
@[simp] theorem nativeFaceWireBoundary_input (n : ℕ) :
    (nativeFaceWireBoundary cap n).input = cap.input.repeatDiagram n :=
  cap.repeatedBoundary_input n

theorem nativeFaceWireBoundary_current (n : ℕ) (i : Fin n) (j : Fin 2) :
    (nativeFaceWireBoundary cap n).portCurrent (finRotate (n*2) (finProdFinEquiv (i,j))) =
      cap.portCurrent j := by
  unfold nativeFaceWireBoundary
  rw [ResidueBoundaryGadget.reindexMarkedPorts_current,Equiv.symm_apply_apply]
  exact cap.repeatedBoundary_current n i j

theorem row_leg (n : ℕ) (i : Fin n) :
    (finRotate (n*2) (finProdFinEquiv (i,(0 : Fin 2)))).rev = finProdFinEquiv (i.rev,0) := by
  apply Fin.ext
  simp only [Fin.val_rev,finRotate_value,finProdFinEquiv_apply_val,Fin.val_zero]
  have range := i.isLt
  split <;> omega

theorem column_leg (n : ℕ) (i : Fin n) :
    (finRotate (n*2) (finProdFinEquiv (i,(1 : Fin 2)))).rev = finProdFinEquiv ((finRotate n i).rev,1) := by
  apply Fin.ext
  simp only [Fin.val_rev,finRotate_value,finProdFinEquiv_apply_val,Fin.val_one]
  have range := i.isLt
  split <;> split <;> omega

theorem input_contour (n : ℕ) :
    faceWord n = operatorContour (faceWord n) (Fin.elim0 : Fin 0 → Bool) := by
  funext i
  exact (Fin.append_left (faceWord n ∘ Fin.rev) (Fin.elim0 : Fin 0 → Bool) i).symm

/-- Row and column inputs have opposite requested currents. -/
def nativeFaceWireCurrent (leaf : R.PortCurrent) (n : ℕ) (i : Fin (n*2)) : R.PortCurrent :=
  if (finProdFinEquiv.symm i).2 = 0 then leaf else -leaf

variable (leaf : R.PortCurrent)
variable (compensated : ∀ j : Fin 2, R.CurrentNeutral false
  (cap.portCurrent j + (if j = 0 then leaf else -leaf)))

include compensated in
/-- The trace is an input-only operator with the original
compensated left-shore wires and no new marked fields. -/
def nativeFaceWireTrace (n : ℕ) :
    MarkedRectangularOperator R (faceWord n) Fin.elim0
      (nativeFaceWireCurrent leaf n) Fin.elim0 where
  gadget := input_contour n ▸ nativeFaceWireBoundary cap n
  entry k := by
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [nativeFaceWireCurrent,Equiv.symm_apply_apply]
    change R.CurrentNeutral false
      ((nativeFaceWireBoundary cap n).portCurrent (finProdFinEquiv (i,j)).rev +
        if j = 0 then leaf else -leaf)
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) j with rfl | rfl
    · have place := congrArg Fin.rev (row_leg n i.rev)
      simp only [Fin.rev_rev] at place
      rw [← place,nativeFaceWireBoundary_current]
      exact compensated 0
    · have place := congrArg Fin.rev (column_leg n ((finRotate n).symm i.rev))
      simp only [Fin.rev_rev,Equiv.apply_symm_apply] at place
      rw [← place,nativeFaceWireBoundary_current]
      exact compensated 1
  exit j := j.elim0

/-- The native face wire trace of length `n` has as input the cap input repeated `n` times. -/
@[simp] theorem nativeFaceWireTrace_input (n : ℕ) :
    (nativeFaceWireTrace cap leaf compensated n).gadget.input = cap.input.repeatDiagram n := by
  unfold nativeFaceWireTrace
  have inputOfCast {q : ℕ} {u v : Fin q → Bool} (same : u = v) (H : ResidueBoundaryGadget R u) :
      (same ▸ H : ResidueBoundaryGadget R v).input = H.input := by
    subst v
    rfl
  rw [inputOfCast,nativeFaceWireBoundary_input]

/-- Each port of the native face wire trace gadget has the same local socket number as the
    corresponding port of the wire boundary. -/
theorem nativeFaceWireTrace_ports (n : ℕ) (i : Fin (n*2)) :
    NativeRailPiece.localSocketNumber ((nativeFaceWireTrace cap leaf compensated n).gadget.ports i) =
      NativeRailPiece.localSocketNumber ((nativeFaceWireBoundary cap n).ports i) := by
  unfold nativeFaceWireTrace
  have portsOfCast {q : ℕ} {u v : Fin q → Bool} (same : u = v) (H : ResidueBoundaryGadget R u) (j : Fin q) :
      NativeRailPiece.localSocketNumber ((same ▸ H : ResidueBoundaryGadget R v).ports j) =
        NativeRailPiece.localSocketNumber (H.ports j) := by
    subst v
    rfl
  exact portsOfCast _ _ _

private theorem trace_pin_rows (n : ℕ) (pins : Fin (n*2) → Fin l) (i : Fin n) :
    ((operatorContour (Sum.inl ∘ pins) (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r)) ∘ finRotate (n*2))
        ∘ (fun j : Fin 2 => finProdFinEquiv (i,j)) =
      fun j => Sum.inl (if j = 0 then pins (finProdFinEquiv (i.rev,0))
        else pins (finProdFinEquiv ((finRotate n i).rev,1))) := by
  funext j
  have atInput (k : Fin (n*2)) :
      operatorContour (Sum.inl ∘ pins) (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) k = Sum.inl (pins k.rev) :=
    Fin.append_left _ _ k
  simp only [Function.comp_apply,atInput]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) j with rfl | rfl
  · rw [row_leg]
    rfl
  · rw [column_leg]
    rfl

private theorem capTable_at (scale : P.field.K)
    (read : ∀ x y : Fin l,
      cap.tensor ![.inl x,.inl y] = scale * (if x = y then 1 else 0))
    (n : ℕ) (pins : Fin (n*2) → Fin l) (i : Fin n) :
    cap.tensor (fun j => Sum.inl (if j = 0 then pins (finProdFinEquiv (i.rev,0))
      else pins (finProdFinEquiv ((finRotate n i).rev,1)))) =
      scale * (if pins (finProdFinEquiv (i.rev,0)) = pins (finProdFinEquiv ((finRotate n i).rev,1)) then 1 else 0) := by
  rw [← read]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- One cap pairs a column with the next row, including the
closing visit. A fixed scaled cap contributes one factor per visit. -/
theorem table_nativeFaceWireTrace (scale : P.field.K)
    (read : ∀ x y : Fin l,
      cap.tensor ![.inl x,.inl y] = scale * (if x = y then 1 else 0))
    (n : ℕ) (pins : Fin (n*2) → Fin l) :
    (nativeFaceWireTrace cap leaf compensated n).table Fin.elim0 (Sum.inl ∘ pins) =
      scale^n * ∏ i : Fin n,
        if pins (finProdFinEquiv (i,(1 : Fin 2))) = pins (finProdFinEquiv (finRotate n i,(0 : Fin 2))) then 1 else 0 := by
  have readTable :
      (nativeFaceWireTrace cap leaf compensated n).table Fin.elim0 (Sum.inl ∘ pins) =
        (nativeFaceWireTrace cap leaf compensated n).gadget.tensor
          (operatorContour (Sum.inl ∘ pins) (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r)) := rfl
  have body : (nativeFaceWireTrace cap leaf compensated n).gadget =
      (input_contour n ▸ nativeFaceWireBoundary cap n : ResidueBoundaryGadget R _) := rfl
  rw [readTable,body,ResidueBoundaryGadget.castMarkedWord_tensor]
  unfold nativeFaceWireBoundary
  rw [ResidueBoundaryGadget.reindexMarkedPorts_tensor,ResidueBoundaryGadget.repeatedBoundary_tensor]
  simp only [Equiv.symm_symm]
  let pair (i : Fin n) : Fin 2 → Fin l ⊕ Fin r :=
    ((operatorContour (Sum.inl ∘ pins) (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r)) ∘ finRotate (n*2)) ∘
      (fun j : Fin 2 => finProdFinEquiv (i,j))
  change (∏ i : Fin n, cap.tensor (pair i)) = _
  simp_rw [pair,trace_pin_rows,capTable_at cap scale read]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply congrArg (scale^n * ·)
  apply Fintype.prod_equiv ((finRotate n).trans Fin.revPerm)
  intro i
  have shift : finRotate n (finRotate n i).rev = i.rev := by
    rw [← finRotate_symm_apply_rev n i,Equiv.apply_symm_apply]
  change (if pins (finProdFinEquiv (i.rev,(0 : Fin 2))) = pins (finProdFinEquiv ((finRotate n i).rev,(1 : Fin 2)))
      then 1 else 0) = (if pins (finProdFinEquiv ((finRotate n i).rev,(1 : Fin 2))) =
        pins (finProdFinEquiv (finRotate n (finRotate n i).rev,(0 : Fin 2))) then 1 else 0)
  rw [shift]
  by_cases equal : pins (finProdFinEquiv (i.rev,(0 : Fin 2))) =
      pins (finProdFinEquiv ((finRotate n i).rev,(1 : Fin 2)))
  · simp only [equal,ite_true]
  · simp only [equal,Ne.symm equal,ite_false]

end SymPlGH.Record
