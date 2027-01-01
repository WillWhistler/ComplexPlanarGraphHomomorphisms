module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntCellTablesProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumList
public import Mathlib.Tactic

/-!
# Typed ports in the numbered Hunt cell forest

The initial forest puts one 64- or 66-dart block at each checked
lower-triangular request, in request order. Offsets use the actual
prefix lengths, so marked cells shift every later block by two darts.
The code only allocates blocks; no planar intercell join is asserted.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source

set_option maxRecDepth 8192

/-- The local port of a Hunt cell on a side. -/
def huntCellLocalPort (marked : Bool) (side : Fin 4) :
    Fin (huntCellDartCount marked) := by
  cases marked
  · exact huntWeakCrossoverPort side
  · exact huntMarkedCellPort side

/-- The local corner of a Hunt cell on a side. -/
def huntCellLocalCorner (marked : Bool) (side : Fin 4) :
    Fin (huntCellDartCount marked) := by
  cases marked
  · exact huntUnmarkedCellPortCorner side
  · exact huntMarkedCellPortCorner side

/-- The rotation of the hunt cell code sends the local corner of each side to the local port of
    that side. -/
theorem huntCellLocalCorner_target (marked : Bool) (side : Fin 4) :
    (huntCellCode marked).rotation
      (Fin.cast (huntCellCode_dartCount marked).symm
        (huntCellLocalCorner marked side)) =
      Fin.cast (huntCellCode_dartCount marked).symm
        (huntCellLocalPort marked side) := by
  cases marked
  · exact huntUnmarkedCellPortCorner_target side
  · exact huntMarkedCellPortCorner_target side

/-- The empty map code. -/
def huntCellEmptyCode : MapCode := ⟨0, id, id⟩

/-- The empty Hunt cell code is planar. -/
theorem huntCellEmptyCode_isPlanar : huntCellEmptyCode.IsPlanar := by
  decide

/-- The map codes of the Hunt cells of the requests. -/
def huntCellBlockCodes
    (requests : List ((ℕ × ℕ) × Bool)) : List MapCode :=
  requests.map fun request => huntCellCode request.2

/-- The disjoint sum of the Hunt cells. -/
def huntCellForestCode
    (requests : List ((ℕ × ℕ) × Bool)) : MapCode :=
  disjointSumList huntCellEmptyCode (huntCellBlockCodes requests)

/-- The hunt cell code is planar. -/
theorem huntCellCode_isPlanar (marked : Bool) :
    (huntCellCode marked).IsPlanar := by
  cases marked
  · exact (huntWeakCrossoverCode.isPlanar_iff_isPlane_of_connected
      huntWeakCrossoverCode_isPlane.2.2.1
      huntWeakCrossoverCode_isPlane.2.1).mpr
        huntWeakCrossoverCode_isPlane
  · exact (huntMarkedCellCode.isPlanar_iff_isPlane_of_connected
      huntMarkedCellCode_isPlane.2.2.1
      huntMarkedCellCode_isPlane.2.1).mpr
        huntMarkedCellCode_isPlane

/-- The Hunt cell forest code is planar. -/
theorem huntCellForestCode_isPlanar
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellForestCode requests).IsPlanar := by
  exact disjointSumList_isPlanar huntCellEmptyCode
    (huntCellBlockCodes requests) huntCellEmptyCode_isPlanar
    (by
      intro code hcode
      obtain ⟨request, _, rfl⟩ := List.mem_map.mp hcode
      exact huntCellCode_isPlanar request.2)

/-- The Hunt cell forest code has the printed number of darts. -/
theorem huntCellForestCode_dartCount
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellForestCode requests).dartCount =
      huntCellPrintedDarts requests := by
  rw [huntCellForestCode, disjointSumList_dartCount]
  simp only [huntCellEmptyCode, huntCellBlockCodes,
    huntCellPrintedDarts, List.map_map, Function.comp_def,
    zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro request _
  exact huntCellCode_dartCount request.2

/-- The dart offset of a cell in the forest. -/
def huntCellBlockOffset
    (requests : List ((ℕ × ℕ) × Bool)) (index : ℕ) : ℕ :=
  ((requests.map fun request => huntCellDartCount request.2).take index).sum

/-- The hunt cells print `64` darts per request plus `2` per flagged request. -/
theorem huntCellPrintedDarts_formula
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellPrintedDarts requests =
      64 * requests.length +
        2 * (requests.filter fun request => request.2).length := by
  induction requests with
  | nil => simp [huntCellPrintedDarts]
  | cons request rest ih =>
      rcases request with ⟨coordinates, marked⟩
      simp only [huntCellPrintedDarts, List.map_cons,
        List.sum_cons, List.length_cons] at ih ⊢
      cases marked <;>
        simp [huntCellDartCount] at * <;> omega

/-- The block offset of hunt cell `index` is `64` times the number of earlier requests plus `2`
    times the number of earlier requests with flag `true`. -/
theorem huntCellBlockOffset_formula
    (requests : List ((ℕ × ℕ) × Bool)) (index : ℕ) :
    huntCellBlockOffset requests index =
      64 * (requests.take index).length +
        2 * ((requests.take index).filter
          fun request => request.2).length := by
  rw [huntCellBlockOffset, ← List.map_take]
  change huntCellPrintedDarts (requests.take index) = _
  exact huntCellPrintedDarts_formula _

/-- Each hunt cell block ends within the total. -/
theorem huntCellBlockOffset_succ_le_total
    (requests : List ((ℕ × ℕ) × Bool))
    (index : ℕ) (hindex : index < requests.length) :
    huntCellBlockOffset requests index +
      huntCellDartCount requests[index].2 ≤
        huntCellPrintedDarts requests := by
  let lengths := requests.map fun request => huntCellDartCount request.2
  have hindex' : index < lengths.length := by
    simpa [lengths] using hindex
  have htake := List.sum_take_succ lengths index hindex'
  have hsplit :
      (lengths.take (index + 1)).sum ≤ lengths.sum := by
    calc
      _ ≤ (lengths.take (index + 1)).sum +
          (lengths.drop (index + 1)).sum := Nat.le_add_right _ _
      _ = lengths.sum := by
        rw [← List.sum_append, List.take_append_drop]
  change (lengths.take index).sum +
    huntCellDartCount requests[index].2 ≤ lengths.sum
  rw [← List.getElem_map (fun request => huntCellDartCount request.2)
    (l := requests) (i := index)]
  exact htake ▸ hsplit

/-- The forest port of a cell on a side. -/
def huntCellForestPort
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (huntCellForestCode requests).dartCount :=
  ⟨huntCellBlockOffset requests index.val +
      (huntCellLocalPort requests[index.val].2 side).val,
    by
      rw [huntCellForestCode_dartCount]
      have hbound := huntCellBlockOffset_succ_le_total
        requests index.val index.isLt
      have hlocal :=
        (huntCellLocalPort requests[index.val].2 side).isLt
      omega⟩

/-- The forest corner of a cell on a side. -/
def huntCellForestCorner
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (huntCellForestCode requests).dartCount :=
  ⟨huntCellBlockOffset requests index.val +
      (huntCellLocalCorner requests[index.val].2 side).val,
    by
      rw [huntCellForestCode_dartCount]
      have hbound := huntCellBlockOffset_succ_le_total
        requests index.val index.isLt
      have hlocal :=
        (huntCellLocalCorner requests[index.val].2 side).isLt
      omega⟩

/-- In the Hunt cell forest, the side port `side` of cell `index` has dart number the block offset
    of the cell plus the local port number of that side. -/
@[simp] theorem huntCellForestPort_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntCellForestPort requests index side).val =
      huntCellBlockOffset requests index.val +
        (huntCellLocalPort requests[index.val].2 side).val := rfl

/-- In the Hunt cell forest, the side corner `side` of cell `index` has dart number the block
    offset of the cell plus the local corner number of that side. -/
@[simp] theorem huntCellForestCorner_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntCellForestCorner requests index side).val =
      huntCellBlockOffset requests index.val +
        (huntCellLocalCorner requests[index.val].2 side).val := rfl

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
