module

public import SymPlGH.Decision.Even.Exist.Parts
public import SymPlGH.Decision.Compile.Bal.Compile

/-!
# The slots of an even certificate as one table

Section 42 (the finite data: the matrices of the certificate) and Lemma 43.2 (the matrix list of
a shape, its sizes and its constant matrices). The matrices of an even certificate are listed slot by slot
(`CertSlot`: the size, the literal entries of a constant slot, and the matrix). A list of slots gives the matrix list
of the parts (`slotMats`) and the assignment of the matrices (`slotA`). The slots are named, and the slot of a name is
its first position in the list of the names (`slot_getD_idxOf`, `slot_getD_map_idxOf`). At the shape of parts whose
matrix list is the list of the slots, the sizes and the constants are those of the slots (`rows_slot`, `cols_slot`,
`litOf_slot`), and the matrix of a slot is its matrix cut to its size (`mat_slot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-- **A slot of an even certificate**: its size, the literal entries of a constant slot, and its matrix. -/
structure CertSlot where
  rows : ℕ
  cols : ℕ
  lit : Option (List (List NumC))
  mat : FM

instance : Inhabited CertSlot := ⟨⟨0, 0, none, 0⟩⟩

/-- The code of a slot in the matrix list. -/
def CertSlot.code (x : CertSlot) : ℕ × ℕ × Option (List (List NumC)) := (x.rows, x.cols, x.lit)

/-- The matrix list of a list of slots. -/
def slotMats (l : List CertSlot) : List (ℕ × ℕ × Option (List (List NumC))) := l.map CertSlot.code

/-- The matrices of a list of slots. -/
def slotA (l : List CertSlot) : ℕ → FM := fun k => (l.getD k default).mat

/-- The `k`-th slot matrix is the code of the `k`-th slot. -/
theorem slotMats_getD (l : List CertSlot) (k : ℕ) :
    (slotMats l).getD k (0, 0, none) = (l.getD k default).code := by
  unfold slotMats
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
    rfl

/-- The slot table has one matrix per slot. -/
theorem length_slotMats (l : List CertSlot) : (slotMats l).length = l.length := by simp [slotMats]

/-! ### Named slots -/

section Names

variable {α : Type} [DecidableEq α]

/-- The index of a member of a list is below the length of the list. -/
theorem slot_idxOf_lt {l : List α} {n : α} (h : n ∈ l) : l.idxOf n < l.length := List.idxOf_lt_length_of_mem h

variable [Inhabited α]

/-- The name at the first position of a name is the name. -/
theorem slot_getD_idxOf {l : List α} {n : α} (h : n ∈ l) : l.getD (l.idxOf n) default = n := by
  rw [List.getD_eq_getElem _ _ (slot_idxOf_lt h)]
  exact List.getElem_idxOf (slot_idxOf_lt h)

omit [Inhabited α] in
/-- **The slot of a name** in a list of slots indexed by the names. -/
theorem slot_getD_map_idxOf {β : Type} [Inhabited β] (f : α → β) {l : List α} {n : α} (h : n ∈ l) :
    (l.map f).getD (l.idxOf n) default = f n := by
  rw [List.getD_eq_getElem _ _ (by simpa using slot_idxOf_lt h), List.getElem_map]
  congr 1
  exact List.getElem_idxOf (slot_idxOf_lt h)

end Names

/-! ### The slots at the shape of the parts -/

section Shape

variable {D : EvenParts} {l : List CertSlot} (hm : D.mats = slotMats l) (ex : List (List MTok × List MTok))
include hm

/-- The `k`-th slot of the shape has the row count of the `k`-th slot. -/
theorem rows_slot (k : ℕ) : (D.shapeWith ex).rows k = (l.getD k default).rows := by
  show (D.mats.getD k (0, 0, none)).1 = _
  rw [hm, slotMats_getD]; rfl

/-- The `k`-th slot of the shape has the column count of the `k`-th slot. -/
theorem cols_slot (k : ℕ) : (D.shapeWith ex).cols k = (l.getD k default).cols := by
  show (D.mats.getD k (0, 0, none)).2.1 = _
  rw [hm, slotMats_getD]; rfl

/-- The `k`-th slot of the shape has the literal entries of the `k`-th slot. -/
theorem litOf_slot (k : ℕ) : (D.shapeWith ex).litOf k = (l.getD k default).lit := by
  show (D.mats.getD k (0, 0, none)).2.2 = _
  rw [hm, slotMats_getD]; rfl

/-- The shape has one matrix per slot. -/
theorem length_mats_slot : (D.shapeWith ex).mats.length = l.length := by
  show D.mats.length = _
  rw [hm, length_slotMats]

/-- **The matrix of a slot** at the shape of the parts: its matrix cut to its size. -/
theorem mat_slot (k : ℕ) :
    (D.shapeWith ex).mat (slotA l) k = fbox (l.getD k default).rows (l.getD k default).cols (l.getD k default).mat := by
  show fbox ((D.shapeWith ex).rows k) ((D.shapeWith ex).cols k) ((l.getD k default).mat) = _
  rw [rows_slot hm ex, cols_slot hm ex]

end Shape

end SymPlGH.Decision.Even.Exist
