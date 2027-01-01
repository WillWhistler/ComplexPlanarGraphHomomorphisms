module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PowerLinearCombination
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramMultilinearHomogeneous
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveRaw

/-!
# Source-wide homogeneous expansion of a marked right EQ₄

Every selected occurrence is a literal four-port right row, with its
original ordered incidence. This module keeps all unselected rows and
every free-circle factor in the common coefficient vector.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP (list_prod_filter_map_eq_prod_ite)
open scoped BigOperators Classical

noncomputable section

variable (P : Presentation 2)

/-- The literal source occurrences of one appended right four-port
label, retained in their original order and with repeated ports. -/
def caiFuFourMarkedRows (code : RawCode) :
    List (Row code.edgeCount) :=
  code.right.filter (fun row => decide (row.label = P.palette.right.length))

/-- The number of marked four-ary rows of a code. -/
def caiFuFourMarkedDegree (code : RawCode) : ℕ :=
  (caiFuFourMarkedRows P code).length

def BooleanCSPCaiFuTheorem55MarkedFourSource.unmarkedRows (code : RawCode) :
    List (Row code.edgeCount) :=
  code.right.filter (fun row => decide (row.label ≠ P.palette.right.length))
open BooleanCSPCaiFuTheorem55MarkedFourSource

def BooleanCSPCaiFuTheorem55MarkedFourSource.baseWeight (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : P.K :=
  (code.left.map (rowValue P.palette.left assignment)).prod *
    ((unmarkedRows P code).map (rowValue P.palette.right assignment)).prod

def BooleanCSPCaiFuTheorem55MarkedFourSource.firstWeight (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (i : Fin (caiFuFourMarkedDegree P code)) : P.K :=
  rowValue (P.palette.right ++ [caiFuFourTableSignature caiFuRightEQFourTable])
    assignment ((caiFuFourMarkedRows P code).get i)

def BooleanCSPCaiFuTheorem55MarkedFourSource.secondWeight (source : (Fin 4 → Fin 2) → P.K)
    (code : RawCode) (assignment : Fin code.edgeCount → Fin 2)
    (i : Fin (caiFuFourMarkedDegree P code)) : P.K :=
  rowValue (P.palette.right ++ [caiFuFourTableSignature source])
    assignment ((caiFuFourMarkedRows P code).get i)

/-- A single coefficient vector serves the virtual EQ₄ source and
every sampled physical power of the same right four-port source. -/
def caiFuFourMarkedCoefficient
    (source : (Fin 4 → Fin 2) → P.K) (code : RawCode) :
    Fin (caiFuFourMarkedDegree P code + 1) → P.K :=
  binaryUniformAssignmentCoefficient (baseWeight P code)
    (firstWeight P code) (secondWeight P source code)

private theorem row_cases {e : ℕ}
    (side : List (Statement.Signature P.K 2))
    (table : (Fin 4 → Fin 2) → P.K)
    (row : Row e)
    (valid : row.Valid (side ++ [caiFuFourTableSignature table])) :
    (row.label = side.length → row.ports.length = 4) ∧
      (row.label ≠ side.length → row.Valid side) := by
  obtain ⟨bound, arity⟩ := valid
  constructor
  · intro marked
    have same : (side ++ [caiFuFourTableSignature table]).get
        ⟨row.label, bound⟩ = caiFuFourTableSignature table := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    rw [same] at arity
    simpa [caiFuFourTableSignature] using arity
  · intro unmarked
    have existing : row.label < side.length := by simp at bound; omega
    refine ⟨existing, ?_⟩
    simpa only [List.get_eq_getElem,
      List.getElem_append_left existing] using arity

private theorem markedRowValue_linear {e : ℕ}
    (side : List (Statement.Signature P.K 2))
    (source target : (Fin 4 → Fin 2) → P.K)
    (a b : P.K)
    (htable : ∀ bits, target bits =
      a * caiFuRightEQFourTable bits + b * source bits)
    (assignment : Fin e → Fin 2) (row : Row e)
    (marked : row.label = side.length)
    (four : row.ports.length = 4) :
    rowValue (side ++ [caiFuFourTableSignature target]) assignment row =
      a * rowValue (side ++
        [caiFuFourTableSignature caiFuRightEQFourTable]) assignment row +
      b * rowValue (side ++ [caiFuFourTableSignature source]) assignment row := by
  let evaluate (sig : Statement.Signature P.K 2) : P.K :=
    if h : row.ports.length = sig.arity then
      sig.table (fun port => assignment (row.ports.get
        ⟨port.val, by simp [h, port.isLt]⟩))
    else 0
  have eval (table : (Fin 4 → Fin 2) → P.K) :
      rowValue (side ++ [caiFuFourTableSignature table]) assignment row =
        evaluate (caiFuFourTableSignature table) := by
    have bound : row.label < (side ++ [caiFuFourTableSignature table]).length :=
      by simp [marked]
    have lookup : (side ++ [caiFuFourTableSignature table]).get
        ⟨row.label, bound⟩ = caiFuFourTableSignature table := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    rw [rowValue, dite_eq_left bound]
    exact congrArg evaluate lookup
  rw [eval target, eval caiFuRightEQFourTable, eval source]
  simp only [evaluate, caiFuFourTableSignature, four, dite_true]
  exact htable _

private theorem rightProduct_exact
    (code : RawCode)
    (source target : (Fin 4 → Fin 2) → P.K)
    (a b : P.K)
    (htable : ∀ bits, target bits =
      a * caiFuRightEQFourTable bits + b * source bits)
    (valid : ∀ row ∈ code.right,
      row.Valid (P.palette.right ++ [caiFuFourTableSignature target]))
    (assignment : Fin code.edgeCount → Fin 2) :
    (code.right.map (rowValue
      (P.palette.right ++ [caiFuFourTableSignature target]) assignment)).prod =
      ((unmarkedRows P code).map
        (rowValue P.palette.right assignment)).prod *
        ∏ i : Fin (caiFuFourMarkedDegree P code),
          (a * firstWeight P code assignment i +
            b * secondWeight P source code assignment i) := by
  classical
  let f (row : Row code.edgeCount) : P.K :=
    a * rowValue (P.palette.right ++
      [caiFuFourTableSignature caiFuRightEQFourTable]) assignment row +
    b * rowValue (P.palette.right ++
      [caiFuFourTableSignature source]) assignment row
  have indexed :
      (∏ i : Fin (caiFuFourMarkedDegree P code),
        (a * firstWeight P code assignment i +
          b * secondWeight P source code assignment i)) =
        ((caiFuFourMarkedRows P code).map f).prod := by
    change (∏ i : Fin (caiFuFourMarkedRows P code).length,
      f (caiFuFourMarkedRows P code)[i.val]) = _
    calc
      _ = (List.ofFn (fun i : Fin (caiFuFourMarkedRows P code).length =>
          f (caiFuFourMarkedRows P code)[i.val])).prod :=
        List.prod_ofFn.symm
      _ = _ := by rw [List.ofFn_getElem_eq_map]
  rw [indexed]
  unfold unmarkedRows caiFuFourMarkedRows
  rw [list_prod_filter_map_eq_prod_ite,
    list_prod_filter_map_eq_prod_ite, ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro row member
  obtain ⟨four, existing⟩ := row_cases P P.palette.right target row
    (valid row member)
  by_cases marked : row.label = P.palette.right.length
  · have h := markedRowValue_linear P P.palette.right source target
      a b htable assignment row marked (four marked)
    simpa [marked, Function.comp_apply, f] using h
  · simpa [marked] using
      rowValue_append P.palette.right [caiFuFourTableSignature target]
        assignment row (existing marked)

/-- Every complete encoded source value with a uniform appended
four-port table `a EQ₄ + b source` is a homogeneous polynomial in
`a,b`, with one coefficient vector independent of the sample. -/
theorem caiFuFourMarkedSource_value_eq_homogeneous
    (source target : (Fin 4 → Fin 2) → P.K)
    (a b : P.K)
    (htable : ∀ bits, target bits =
      a * caiFuRightEQFourTable bits + b * source bits)
    (input : PlaneInput (P.extend [] [caiFuFourTableSignature target])) :
    planarHolantTarget (P.extend [] [caiFuFourTableSignature target]) input =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuFourMarkedCoefficient P source input.val) a b := by
  unfold caiFuFourMarkedCoefficient
  rw [← binaryUniformAssignmentSum_eq_homogeneous]
  change holant (P.palette.extend [] [caiFuFourTableSignature target]) input.val = _
  unfold holant Palette.extend
  simp only [List.append_nil]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [rightProduct_exact P input.val source target a b htable
    input.property.1.2.1 assignment]
  unfold baseWeight
  ring

end

end SymPlGH.Bridge
