module

public import SymPlGH.Problem.BlackFace.BlackFaceRankOneTrace
public import SymPlGH.Diagram.OrderedGadgetIdentity
public import SymPlGH.Diagram.OrderedGadgetRotation

/-!
# The original paired-leg trace of a face

Each occurrence has its two adjacent matrix ports. A cyclic
rotation of adjacent strands pairs the second port of each
occurrence with the first of the next. This realizes the original
cyclic host by ordinary planar wires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

/-- The first of an occurrence's two ordered matrix ports. -/
def matrixRowPort {n : ℕ} (i : Fin n) : Fin (2*n) :=
  ⟨2*i.val, by have := i.isLt; omega⟩

/-- The second of an occurrence's two ordered matrix ports. -/
def matrixColumnPort {n : ℕ} (i : Fin n) : Fin (2*n) :=
  ⟨2*i.val+1, by have := i.isLt; omega⟩

def adjacentFaceWires (K : Type) (d : ℕ) : (n : ℕ) → OrderedGadget K d (2*n)
  | 0 => (empty K d).castPortCount (by decide)
  | n+1 => ((strand K d).juxtapose (adjacentFaceWires K d n)).castPortCount (by omega)

private theorem adjacentFaceWires_evaluate {K : Type} [CommSemiring K] {d : ℕ}
    (n : ℕ) (pins : Fin (2*n) → Domain d) :
    (adjacentFaceWires K d n).evaluate pins =
      ∏ i : Fin n, if pins (matrixRowPort i) = pins (matrixColumnPort i) then 1 else 0 := by
  induction n with
  | zero =>
    simp [adjacentFaceWires,evaluate_castPortCount]
  | succ n ih =>
    rw [adjacentFaceWires,evaluate_castPortCount,evaluate_juxtapose,evaluate_strand,ih,Fin.prod_univ_succ]
    have count : 2+2*n = 2*(n+1) := by omega
    let lifted := pins ∘ Fin.cast count
    let head : Fin 2 → Domain d := lifted ∘ Fin.castAdd (2*n)
    let tail : Fin (2*n) → Domain d := lifted ∘ Fin.natAdd 2
    change (if head 0 = head 1 then (1 : K) else 0) *
        (∏ i : Fin n, if tail (matrixRowPort i) = tail (matrixColumnPort i) then 1 else 0) =
      (if pins (matrixRowPort (0 : Fin (n+1))) = pins (matrixColumnPort (0 : Fin (n+1))) then 1 else 0) *
        (∏ i : Fin n, if pins (matrixRowPort i.succ) = pins (matrixColumnPort i.succ) then 1 else 0)
    have left : head 0 = pins (matrixRowPort (0 : Fin (n+1))) :=
      congrArg pins (Fin.ext rfl)
    have right : head 1 = pins (matrixColumnPort (0 : Fin (n+1))) :=
      congrArg pins (Fin.ext rfl)
    rw [left,right]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have first : tail (matrixRowPort i) = pins (matrixRowPort i.succ) :=
      congrArg pins (Fin.ext (by change 2+2*i.val = 2*(i.val+1); omega))
    have second : tail (matrixColumnPort i) = pins (matrixColumnPort i.succ) :=
      congrArg pins (Fin.ext (by change 2+(2*i.val+1) = 2*(i.val+1)+1; omega))
    rw [first,second]

/-- One noncrossing cyclic trace made only of equality strands. -/
def cyclicFaceWires (K : Type) (d n : ℕ) : OrderedGadget K d (2*(n+1)) :=
  (adjacentFaceWires K d (n+1)).rotateExternal

private theorem rotate_matrixRowPort (n : ℕ) (i : Fin (n+1)) :
    finRotate (2*(n+1)) (matrixRowPort i) = matrixColumnPort i := by
  have before : (matrixRowPort i).val + 1 < 2*(n+1) := by
    change 2*i.val + 1 < 2*(n+1)
    have := i.isLt
    omega
  let _ := (matrixRowPort i).neZero
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add_one_of_lt' before]
  rfl

private theorem rotate_matrixColumnPort (n : ℕ) (i : Fin (n+1)) :
    finRotate (2*(n+1)) (matrixColumnPort i) = matrixRowPort (labelledCycleNext n i) := by
  by_cases last : i.val = n
  · have endPort : matrixColumnPort i = Fin.last (2*n+1) := by
      apply Fin.ext
      change 2*i.val+1 = 2*n+1
      omega
    have lastPort :
        finRotate (2*(n+1)) (matrixColumnPort i) = (0 : Fin (2*(n+1))) := by
      exact (congrArg (finRotate (2*(n+1))) endPort).trans finRotate_last
    rw [lastPort]
    apply Fin.ext
    simp [matrixRowPort,labelledCycleNext,last]
  · have notLast : (matrixColumnPort i).val+1 < 2*(n+1) := by
      change 2*i.val+1+1 < 2*(n+1)
      have := i.isLt
      omega
    let _ := (matrixColumnPort i).neZero
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add_one_of_lt' notLast]
    have next : (labelledCycleNext n i).val = i.val+1 := by
      rw [labelledCycleNext,dite_eq_right last]
    change 2*i.val+1+1 = 2*(labelledCycleNext n i).val
    rw [next]
    omega

/-- Read two rows as the interleaved original face pin word. -/
def faceMatrixPins {m d : ℕ} (row column : Fin m → Domain d) : Fin (2*m) → Domain d :=
  fun pin =>
    let index : Fin m := ⟨pin.val/2,by have := pin.isLt; omega⟩
    if pin.val % 2 = 0 then row index else column index

/-- The face matrix pins take the value `row i` at the row port `i`. -/
@[simp] theorem faceMatrixPins_row {m d : ℕ} (row column : Fin m → Domain d) (i : Fin m) :
    faceMatrixPins row column (matrixRowPort i) = row i := by
  unfold faceMatrixPins matrixRowPort
  simp

/-- The face matrix pins take the value `column i` at the column port `i`. -/
@[simp] theorem faceMatrixPins_column {m d : ℕ} (row column : Fin m → Domain d) (i : Fin m) :
    faceMatrixPins row column (matrixColumnPort i) = column i := by
  unfold faceMatrixPins matrixColumnPort
  have divide : (2*i.val+1)/2 = i.val := by omega
  simp [divide]

/-- The original cyclic drawing gives the product of its physical
adjacent compatibility tests, including the closing pair. -/
theorem cyclicFaceWires_evaluate {K : Type} [CommSemiring K] {d : ℕ}
    (n : ℕ) (rows columns : Fin (n+1) → Domain d) :
    (cyclicFaceWires K d n).evaluate (faceMatrixPins rows columns) =
      ∏ i : Fin (n+1), if columns i = rows (labelledCycleNext n i) then 1 else 0 := by
  rw [cyclicFaceWires,evaluate_rotateExternal,adjacentFaceWires_evaluate]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply,rotate_matrixRowPort,rotate_matrixColumnPort,
    faceMatrixPins_row,faceMatrixPins_column]

end SymPlGH.Record
