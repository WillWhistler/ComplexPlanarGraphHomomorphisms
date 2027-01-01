module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalInterpolationMatrix
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyIncidencePrinter
public import SymPlGH.Bridge.SmallDomainAlgorithm
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveRaw

/-!
# Homogeneous diagonal values on the actual encoded source

All occurrences of one appended left label receive the same diagonal
table. The source retains every row, cyclic port order and edge index.
The degree of the homogeneous value is the physical number of marked
rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP (list_prod_filter_map_eq_prod_ite)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform
open scoped Matrix Classical

noncomputable section

variable {K : Type} [Field K]

/-- The binary recognizer with entries `valueZero, 0, valueOne`, in
the same zero/one order as the finisher column rows. -/
def guoWilliamsMarkedDiagonalSignature (valueZero valueOne : K) : Statement.Signature K 2 :=
  ⟨2, fun assignment => if assignment 0 = assignment 1 then
    if assignment 0 = 1 then valueOne else valueZero else 0⟩

/-- The marked diagonal signature has the diagonal binary table with the given two values. -/
theorem guoWilliamsMarkedDiagonalSignature_table
    (valueZero valueOne : K) (assignment : Fin 2 → Fin 2) :
    (guoWilliamsMarkedDiagonalSignature valueZero valueOne).table assignment =
      guoWilliamsDiagonal valueZero valueOne (assignment 0) (assignment 1) := by
  change (if assignment 0 = assignment 1 then
    if assignment 0 = 1 then valueOne else valueZero else 0) = _
  generalize assignment 0 = i
  generalize assignment 1 = j
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsDiagonal]

/-- The old palette with one literal left label appended. -/
def guoWilliamsMarkedDiagonalPresentation (P : Presentation 2) (valueZero valueOne : P.K) :
    Presentation 2 :=
  P.extend [guoWilliamsMarkedDiagonalSignature valueZero valueOne] []

/-- The literal selected occurrence list. -/
def guoWilliamsMarkedDiagonalRows (palette : Palette K 2) (code : RawCode) :
    List (Row code.edgeCount) :=
  code.left.filter (fun row => decide (row.label = palette.left.length))

/-- The number of marked diagonal rows of a code. -/
def guoWilliamsMarkedDiagonalDegree (palette : Palette K 2) (code : RawCode) : ℕ :=
  (guoWilliamsMarkedDiagonalRows palette code).length

/-- The unary interpolation degree is extracted from the complete
encoded source by parsing its left row frames. -/
def guoWilliamsMarkedDiagonalDegreeProgram (P : Presentation 2) (valueZero valueOne : P.K) :
    let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
    Program (PlaneInput Q) ℕ (planeInputBitEncoding Q) unaryNatBitEncoding := by
  let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
  let marked := equal.comp ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
    (constant flatRowEncoding natBitEncoding P.palette.left.length))
  exact (framedListLengthUnary flatRowEncoding).comp
    ((filterFramedList marked).comp (rawCodeLeftFlatRowsProgram.comp (planeInputRawCodeProgram Q)))

/-- The marked diagonal degree program computes the degree data of the input. -/
@[simp] theorem guoWilliamsMarkedDiagonalDegreeProgram_exact (P : Presentation 2)
    (valueZero valueOne : P.K) (input : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne)) :
    (guoWilliamsMarkedDiagonalDegreeProgram P valueZero valueOne).run input =
      guoWilliamsMarkedDiagonalDegree P.palette input.val := by
  change ((filterFramedList (equal.comp
    ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
      (constant flatRowEncoding natBitEncoding P.palette.left.length)))).run
      (rawCodeLeftFlatRowsProgram.run input.val)).length = _
  rw [rawCodeLeftFlatRowsProgram_run, filterFramedList_run, List.filter_map, List.length_map]
  rfl

def diagonalPortColors {e : ℕ} (assignment : Fin e → Fin 2) (row : Row e) :
    Fin 2 × Fin 2 :=
  ((row.ports[0]?.map assignment).getD 0, (row.ports[1]?.map assignment).getD 0)

private def diagonalColorWeight (valueZero valueOne : K) (pair : Fin 2 × Fin 2) : K :=
  if pair.1 = pair.2 then if pair.1 = 1 then valueOne else valueZero else 0

private theorem markedDiagonalRowValue_exact {e : ℕ} (side : List (Statement.Signature K 2))
    (valueZero valueOne : K) (assignment : Fin e → Fin 2) (row : Row e)
    (marked : row.label = side.length) (binary : row.ports.length = 2) :
    rowValue (side ++ [guoWilliamsMarkedDiagonalSignature valueZero valueOne]) assignment row =
      diagonalColorWeight valueZero valueOne (diagonalPortColors assignment row) := by
  let sig := guoWilliamsMarkedDiagonalSignature valueZero valueOne
  have bound : row.label < (side ++ [sig]).length := by simp [marked]
  have lookup : (side ++ [sig]).get ⟨row.label, bound⟩ = sig := by
    rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
    simp [marked]
  let evaluate (s : Statement.Signature K 2) :=
    if h : row.ports.length = s.arity then
      s.table (fun port => assignment (row.ports.get ⟨port.val, by simp [h, port.isLt]⟩))
    else 0
  have eval : rowValue (side ++ [sig]) assignment row = evaluate sig := by
    rw [rowValue, dite_eq_left bound]
    exact congrArg evaluate lookup
  rw [eval]
  simp [evaluate, sig, guoWilliamsMarkedDiagonalSignature, diagonalColorWeight,
    diagonalPortColors, binary]

private theorem diagonal_color_product (valueZero valueOne : K) (pairs : List (Fin 2 × Fin 2)) :
    (pairs.map (diagonalColorWeight valueZero valueOne)).prod =
      if ∀ pair ∈ pairs, pair.1 = pair.2 then
        valueOne ^ pairs.countP (fun pair => decide (pair.1 = 1)) *
          valueZero ^ (pairs.length - pairs.countP (fun pair => decide (pair.1 = 1)))
      else 0 := by
  induction pairs with
  | nil => simp
  | cons pair pairs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases same : pair.1 = pair.2
      · by_cases rest : ∀ pair ∈ pairs, pair.1 = pair.2
        · have all : ∀ other ∈ pair :: pairs, other.1 = other.2 :=
            List.forall_mem_cons.mpr ⟨same, rest⟩
          rw [ite_eq_left rest, ite_eq_left all, diagonalColorWeight, ite_eq_left same]
          simp only [List.length_cons, List.countP_cons]
          by_cases one : pair.1 = 1
          · simp only [one, decide_true, ite_true, Nat.add_sub_add_right, pow_succ]
            ring
          · let count := pairs.countP (fun pair => decide (pair.1 = 1))
            have fits : count ≤ pairs.length := List.countP_le_length
            have sub : pairs.length + 1 - count = (pairs.length - count) + 1 := by omega
            dsimp [count] at sub
            simp only [one, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero, sub, pow_succ]
            ring
        · have failure : ¬ ∀ other ∈ pair :: pairs, other.1 = other.2 :=
            fun all => rest (List.forall_mem_cons.mp all).2
          rw [ite_eq_right rest, ite_eq_right failure, mul_zero]
      · have failure : ¬ ∀ other ∈ pair :: pairs, other.1 = other.2 :=
          fun all => same (List.forall_mem_cons.mp all).1
        rw [ite_eq_right failure, diagonalColorWeight, ite_eq_right same, zero_mul]

def markedDiagonalPairs (palette : Palette K 2) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : List (Fin 2 × Fin 2) :=
  (guoWilliamsMarkedDiagonalRows palette code).map (diagonalPortColors assignment)

def markedDiagonalOneCount (palette : Palette K 2) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : Fin (guoWilliamsMarkedDiagonalDegree palette code + 1) :=
  ⟨(markedDiagonalPairs palette code assignment).countP (fun pair => decide (pair.1 = 1)), by
    apply Nat.lt_succ_of_le
    simpa only [markedDiagonalPairs, List.length_map, guoWilliamsMarkedDiagonalDegree] using
      (List.countP_le_length (p := fun pair => decide (pair.1 = 1))
        (l := markedDiagonalPairs palette code assignment))⟩

def unmarkedDiagonalRows (palette : Palette K 2) (code : RawCode) : List (Row code.edgeCount) :=
  code.left.filter (fun row => decide (row.label ≠ palette.left.length))

def markedDiagonalBaseWeight (palette : Palette K 2) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : K :=
  if ∀ pair ∈ markedDiagonalPairs palette code assignment, pair.1 = pair.2 then
    ((unmarkedDiagonalRows palette code).map (rowValue palette.left assignment)).prod *
      (code.right.map (rowValue palette.right assignment)).prod
  else 0

/-- Group the assignment sum by the number of marked equality ports
coloured one. A mismatched marked port contributes zero. -/
def guoWilliamsMarkedDiagonalCoefficient (palette : Palette K 2) (code : RawCode) :
    Fin (guoWilliamsMarkedDiagonalDegree palette code + 1) → K :=
  guoWilliamsDiagonalGroupedCoefficient (markedDiagonalBaseWeight palette code) (markedDiagonalOneCount palette code)

omit [Field K] in
theorem markedDiagonalRow_cases {e : ℕ}
    (side : List (Statement.Signature K 2)) (sig : Statement.Signature K 2) (row : Row e)
    (valid : row.Valid (side ++ [sig])) :
    (row.label = side.length → row.ports.length = sig.arity) ∧
      (row.label ≠ side.length → row.Valid side) := by
  obtain ⟨bound, arity⟩ := valid
  have size : (side ++ [sig]).length = side.length + 1 := by simp
  constructor
  · intro marked
    have same : (side ++ [sig]).get ⟨row.label, bound⟩ = sig := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    simpa only [same] using arity
  · intro unmarked
    have existing : row.label < side.length := by omega
    refine ⟨existing, ?_⟩
    simpa only [List.get_eq_getElem, List.getElem_append_left existing] using arity

/-- Retuning the appended diagonal row changes no physical input or
planar rotation. The label still has arity two. -/
def guoWilliamsMarkedDiagonalReweight (P : Presentation 2)
    (oldZero oldOne valueZero valueOne : P.K)
    (input : PlaneInput (guoWilliamsMarkedDiagonalPresentation P oldZero oldOne)) :
    PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne) := by
  refine ⟨input.val, ⟨⟨?_, input.property.1.2⟩, input.property.2⟩⟩
  intro row member
  let old := guoWilliamsMarkedDiagonalSignature oldZero oldOne
  let new := guoWilliamsMarkedDiagonalSignature valueZero valueOne
  have valid : row.Valid (P.palette.left ++ [old]) := input.property.1.1 row member
  obtain ⟨binary, existing⟩ := markedDiagonalRow_cases P.palette.left old row valid
  change row.Valid (P.palette.left ++ [new])
  by_cases marked : row.label = P.palette.left.length
  · have bound : row.label < (P.palette.left ++ [new]).length := by simp [marked]
    refine ⟨bound, ?_⟩
    have lookup : (P.palette.left ++ [new]).get ⟨row.label, bound⟩ = new := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    rw [lookup]
    exact binary marked
  · exact Row.valid_append row P.palette.left [new] (existing marked)

/-- Reweighting the marked diagonal keeps the underlying instance. -/
@[simp] theorem guoWilliamsMarkedDiagonalReweight_val (P : Presentation 2)
    (oldZero oldOne valueZero valueOne : P.K)
    (input : PlaneInput (guoWilliamsMarkedDiagonalPresentation P oldZero oldOne)) :
    (guoWilliamsMarkedDiagonalReweight P oldZero oldOne valueZero valueOne input).val = input.val := rfl

private theorem marked_diagonal_left_product (palette : Palette K 2) (code : RawCode)
    (valueZero valueOne : K)
    (valid : ∀ row ∈ code.left,
      row.Valid (palette.left ++ [guoWilliamsMarkedDiagonalSignature valueZero valueOne]))
    (assignment : Fin code.edgeCount → Fin 2) :
    (code.left.map (rowValue (palette.left ++ [guoWilliamsMarkedDiagonalSignature valueZero valueOne])
      assignment)).prod =
      ((unmarkedDiagonalRows palette code).map (rowValue palette.left assignment)).prod *
        ((markedDiagonalPairs palette code assignment).map (diagonalColorWeight valueZero valueOne)).prod := by
  classical
  unfold unmarkedDiagonalRows markedDiagonalPairs guoWilliamsMarkedDiagonalRows
  rw [List.map_map]
  rw [list_prod_filter_map_eq_prod_ite, list_prod_filter_map_eq_prod_ite, ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro row member
  let sig := guoWilliamsMarkedDiagonalSignature valueZero valueOne
  obtain ⟨binary, existing⟩ := markedDiagonalRow_cases palette.left sig row (valid row member)
  by_cases marked : row.label = palette.left.length
  · simpa [marked, Function.comp_apply] using
      markedDiagonalRowValue_exact palette.left valueZero valueOne assignment row marked (binary marked)
  · simpa [marked] using rowValue_append palette.left [sig] assignment row (existing marked)

/-- Every simultaneous diagonal replacement has the same homogeneous
coefficients on the actual raw source. This includes repeated physical
occurrences, zero weights, and the case of no marked row. -/
theorem guoWilliamsMarkedDiagonal_value_eq_homogeneous (palette : Palette K 2) (code : RawCode)
    (valueZero valueOne : K)
    (well : code.WellFormed (palette.extend [guoWilliamsMarkedDiagonalSignature valueZero valueOne] [])) :
    holant (palette.extend [guoWilliamsMarkedDiagonalSignature valueZero valueOne] []) code =
      guoWilliamsDiagonalHomogeneousValue (guoWilliamsMarkedDiagonalCoefficient palette code) valueOne valueZero := by
  unfold guoWilliamsMarkedDiagonalCoefficient
  rw [← guoWilliamsDiagonalAssignmentSum_eq_homogeneous]
  unfold holant Palette.extend
  simp only [List.append_nil]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [marked_diagonal_left_product palette code valueZero valueOne well.1, diagonal_color_product]
  unfold markedDiagonalBaseWeight
  by_cases good : ∀ pair ∈ markedDiagonalPairs palette code assignment, pair.1 = pair.2
  · simp only [ite_eq_left good]
    simp only [markedDiagonalOneCount, markedDiagonalPairs, List.length_map, guoWilliamsMarkedDiagonalDegree]
    ring
  · simp only [ite_eq_right good, mul_zero, zero_mul]

/-- The exact official planar source value has the coefficient vector
at the source-paid interpolation degree. -/
theorem guoWilliamsMarkedDiagonalPlaneValue_eq_homogeneous (P : Presentation 2)
    (valueZero valueOne : P.K)
    (input : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne)) :
    planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne) input =
      guoWilliamsDiagonalHomogeneousValue
        (guoWilliamsMarkedDiagonalCoefficient P.palette input.val) valueOne valueZero :=
  guoWilliamsMarkedDiagonal_value_eq_homogeneous P.palette input.val valueZero valueOne input.property.1

end

end SymPlGH.Bridge
