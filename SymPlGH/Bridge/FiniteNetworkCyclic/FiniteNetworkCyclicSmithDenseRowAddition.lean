module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSystem
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid addition of fixed-width cyclic rows

The source scalar and both framed dense rows pay for every printed
coordinate. The target row determines the physical output width;
the pivot is read by indexed framed lookup, with zero for a missing
coordinate. The fixed modulus is compiled into a standard TM2.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev FiniteNetworkCyclicSmithDenseRowAddition.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseRowAddition
abbrev FiniteNetworkCyclicSmithDenseRowAddition.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseRowAddition.DenseRow := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseRowAddition.ScalarRow := prodBitEncoding N DenseRow
abbrev FiniteNetworkCyclicSmithDenseRowAddition.Input := prodBitEncoding ScalarRow DenseRow
abbrev ArithmeticInput := prodBitEncoding (prodBitEncoding N N) N
abbrev FiniteNetworkCyclicSmithDenseRowAddition.Retained := prodBitEncoding N NL
abbrev FiniteNetworkCyclicSmithDenseRowAddition.Indexed := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithDenseRowAddition.Cell := prodBitEncoding Retained Indexed

/-- Canonical modular value of `target + scalar * pivot`. -/
def denseAddValue (modulus scalar pivot target : ℕ) : ℕ :=
  (target + scalar * pivot) % modulus

/-- Standard TM2 for one source-paid modular add-and-multiply. -/
noncomputable def denseAddValueProgram (modulus : ℕ) :
    Program ((ℕ × ℕ) × ℕ) ℕ ArithmeticInput N := by
  let first : Program _ (ℕ × ℕ) ArithmeticInput
      (prodBitEncoding N N) :=
    projectFirst (prodBitEncoding N N) N
  let scalar : Program _ ℕ ArithmeticInput N :=
    (projectFirst N N).comp first
  let pivot : Program _ ℕ ArithmeticInput N :=
    (projectSecond N N).comp first
  let target : Program _ ℕ ArithmeticInput N :=
    projectSecond (prodBitEncoding N N) N
  let product : Program _ ℕ ArithmeticInput N :=
    multiplication.comp (scalar.fanout pivot)
  let total : Program _ ℕ ArithmeticInput N :=
    add.comp (target.fanout product)
  exact (projectSecond N N).comp
    (naturalDivMod.comp
      (total.fanout (constant ArithmeticInput N modulus)))

/-- The value addition program adds the scaled pivot value modulo the modulus. -/
@[simp] theorem denseAddValueProgram_run
    (modulus scalar pivot target : ℕ) :
    (denseAddValueProgram modulus).run ((scalar, pivot), target) =
      denseAddValue modulus scalar pivot target := by
  simp [denseAddValueProgram, denseAddValue]

/-- One indexed coordinate uses the pivot's literal framed word. -/
noncomputable def denseAddCellProgram (modulus : ℕ) :
    Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ Cell N := by
  let retained : Program _ (ℕ × List ℕ) Cell Retained :=
    projectFirst Retained Indexed
  let indexed : Program _ (ℕ × ℕ) Cell Indexed :=
    projectSecond Retained Indexed
  let scalar : Program _ ℕ Cell N :=
    (projectFirst N NL).comp retained
  let pivot : Program _ (List ℕ) Cell NL :=
    (projectSecond N NL).comp retained
  let index : Program _ ℕ Cell N :=
    (projectFirst N N).comp indexed
  let target : Program _ ℕ Cell N :=
    (projectSecond N N).comp indexed
  let pivotValue : Program _ ℕ Cell N :=
    (selectFramedListGetD N 0).comp (index.fanout pivot)
  exact (denseAddValueProgram modulus).comp
    ((scalar.fanout pivotValue).fanout target)

/-- The cell addition program adds the scaled pivot entry to a cell. -/
@[simp] theorem denseAddCellProgram_run
    (modulus scalar index target : ℕ) (pivot : List ℕ) :
    (denseAddCellProgram modulus).run
        ((scalar, pivot), (index, target)) =
      denseAddValue modulus scalar
        (pivot[index]?.getD 0) target := by
  simp [denseAddCellProgram]

/-- Add the pivot row to the target in the target's physical column
order, reducing every coefficient and the right-hand side. -/
def denseAddRow (modulus scalar : ℕ)
    (pivot target : List ℕ × ℕ) : List ℕ × ℕ :=
  (target.1.mapIdx fun index coefficient =>
      denseAddValue modulus scalar
        (pivot.1[index]?.getD 0) coefficient,
    denseAddValue modulus scalar pivot.2 target.2)

/-- Standard TM2 with source-encoded scalar and framed input rows. -/
noncomputable def denseAddRowProgram (modulus : ℕ) :
    Program ((ℕ × (List ℕ × ℕ)) × (List ℕ × ℕ))
      (List ℕ × ℕ) Input DenseRow := by
  let first : Program _ (ℕ × (List ℕ × ℕ)) Input ScalarRow :=
    projectFirst ScalarRow DenseRow
  let target : Program _ (List ℕ × ℕ) Input DenseRow :=
    projectSecond ScalarRow DenseRow
  let scalar : Program _ ℕ Input N :=
    (projectFirst N DenseRow).comp first
  let pivot : Program _ (List ℕ × ℕ) Input DenseRow :=
    (projectSecond N DenseRow).comp first
  let pivotCoefficients : Program _ (List ℕ) Input NL :=
    (projectFirst NL N).comp pivot
  let targetCoefficients : Program _ (List ℕ) Input NL :=
    (projectFirst NL N).comp target
  let retained : Program _ (ℕ × List ℕ) Input Retained :=
    scalar.fanout pivotCoefficients
  let coefficients : Program _ (List ℕ) Input NL :=
    (indexedRetainedWordRow
      (denseAddCellProgram modulus)).comp
        (retained.fanout targetCoefficients)
  let pivotRhs : Program _ ℕ Input N :=
    (projectSecond NL N).comp pivot
  let targetRhs : Program _ ℕ Input N :=
    (projectSecond NL N).comp target
  let rhs : Program _ ℕ Input N :=
    (denseAddValueProgram modulus).comp
      ((scalar.fanout pivotRhs).fanout targetRhs)
  exact coefficients.fanout rhs

/-- The row addition program adds the scaled pivot row to a row. -/
@[simp] theorem denseAddRowProgram_run
    (modulus scalar : ℕ)
    (pivot target : List ℕ × ℕ) :
    (denseAddRowProgram modulus).run ((scalar, pivot), target) =
      denseAddRow modulus scalar pivot target := by
  simp [denseAddRowProgram, denseAddRow]

/-- The physical output width is exactly the target width; for a
positive fixed modulus all its printed entries are canonical. -/
theorem denseAddRow_width_and_bound
    (modulus scalar : ℕ)
    (pivot target : List ℕ × ℕ)
    (hpositive : 0 < modulus) :
    (denseAddRow modulus scalar pivot target).1.length =
        target.1.length ∧
      (∀ coefficient ∈
        (denseAddRow modulus scalar pivot target).1,
          coefficient < modulus) ∧
      (denseAddRow modulus scalar pivot target).2 < modulus := by
  refine ⟨by simp [denseAddRow], ?_, ?_⟩
  · intro coefficient hcoefficient
    obtain ⟨index, _, rfl⟩ := List.mem_mapIdx.mp
      (by simpa [denseAddRow] using hcoefficient)
    exact Nat.mod_lt _ hpositive
  · exact Nat.mod_lt _ hpositive

/-- Modulo the modulus, the row addition value is `target + scalar * pivot`. -/
@[simp] theorem denseAddValue_cast
    (modulus scalar pivot target : ℕ) :
    ((denseAddValue modulus scalar pivot target : ℕ) :
        ZMod modulus) =
      (target : ZMod modulus) +
        (scalar : ZMod modulus) * (pivot : ZMod modulus) := by
  simp [denseAddValue, ZMod.natCast_mod]

/-- A dense row addition has the ordinary linear row identity in
`ZMod`, with no canonical-input requirement. The target's declared
width ensures every finite coordinate is physically present. -/
theorem denseCyclicRowValue_addRow
    (modulus count scalar : ℕ)
    (pivot target : List ℕ × ℕ) (labels : List ℕ)
    (htarget : target.1.length = count) :
    denseCyclicRowValue modulus count
        (denseAddRow modulus scalar pivot target).1 labels =
      denseCyclicRowValue modulus count target.1 labels +
        (scalar : ZMod modulus) *
          denseCyclicRowValue modulus count pivot.1 labels := by
  have hcoordinate (index : Fin count) :
      ((denseAddRow modulus scalar pivot target).1[index.val]?.getD 0 : ℕ) =
        denseAddValue modulus scalar
          (pivot.1[index.val]?.getD 0)
          (target.1[index.val]?.getD 0) := by
    have hindex : index.val < target.1.length := by
      rw [htarget]
      exact index.isLt
    simp [denseAddRow, List.getElem?_eq_getElem hindex]
  unfold denseCyclicRowValue
  simp_rw [hcoordinate, denseAddValue_cast]
  simp only [add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- When the retained pivot equation holds, replacing the target by
its dense row sum preserves the target equation exactly. -/
theorem denseAddRow_equation_iff
    (modulus count scalar : ℕ)
    (pivot target : List ℕ × ℕ) (labels : List ℕ)
    (htarget : target.1.length = count)
    (hpivot : denseCyclicRowValue modulus count pivot.1 labels =
      (pivot.2 : ZMod modulus)) :
    denseCyclicRowValue modulus count
        (denseAddRow modulus scalar pivot target).1 labels =
        ((denseAddRow modulus scalar pivot target).2 :
          ZMod modulus) ↔
      denseCyclicRowValue modulus count target.1 labels =
        (target.2 : ZMod modulus) := by
  rw [denseCyclicRowValue_addRow modulus count scalar
    pivot target labels htarget]
  change _ = ((denseAddValue modulus scalar pivot.2 target.2 : ℕ) :
    ZMod modulus) ↔ _
  rw [denseAddValue_cast, hpivot]
  exact add_right_cancel_iff

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
