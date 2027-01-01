module

public import SymPlGH.Statement.FieldQuadraticPairValueRowProgram
public import SymPlGH.Statement.FieldQuadraticCyclicValueRowProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Fixed-range field powers with a binary exponent input

Quadratic generator-word phases use natural exponents read from
canonical residues of a fixed modulus. A construction-time fixed
table of exact field power programs makes each such variable-index
power a standard-TM2 computation. Out-of-range indices return one;
all later clients prove the canonical bound at the source interface.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev FieldBoundedPowerProgram.N := natBitEncoding
open FieldBoundedPowerProgram
noncomputable abbrev FieldBoundedPowerProgram.E (P : Presentation d) :=
  P.bitEncoding
noncomputable abbrev FieldBoundedPowerProgram.Input (P : Presentation d) :=
  prodBitEncoding (E P) N

/-- Read one binary exponent and select the corresponding exact
fixed-field power from a bounded construction-time table. -/
noncomputable def Presentation.fieldBoundedPowerProgram
    (limit : ℕ) :
    Program (P.K × ℕ) P.K (Input P) (E P) := by
  let base : Program (P.K × ℕ) P.K
      (Input P) (E P) :=
    projectFirst (E P) N
  let exponent : Program (P.K × ℕ) ℕ
      (Input P) N :=
    projectSecond (E P) N
  let powers : Program (P.K × ℕ) (List P.K)
      (Input P) (listBitEncoding (E P)) :=
    listFixedPrograms (Input P) (E P)
      ((List.finRange limit).map fun i =>
        (P.fieldFixedPowerProgram i.val).comp base)
  exact (selectFramedListGetD (E P) 1).comp
    (exponent.fanout powers)

/-- Running `P.fieldBoundedPowerProgram` on `(base, exponent)` returns `(((List.finRange limit).map
    fun i => base ^ i.val)[exponent]?).getD 1`. -/
@[simp] theorem Presentation.fieldBoundedPowerProgram_run
    (limit : ℕ) (base : P.K) (exponent : ℕ) :
    (P.fieldBoundedPowerProgram limit).run
        (base, exponent) =
      (((List.finRange limit).map fun i =>
        base ^ i.val)[exponent]?).getD 1 := by
  simp [fieldBoundedPowerProgram, List.map_map,
    Function.comp_def]

/-- On the canonical fixed-modulus exponent range, the printed value
is exactly the requested field power. -/
theorem Presentation.fieldBoundedPowerProgram_of_lt
    (limit : ℕ) (base : P.K) (exponent : ℕ)
    (hexponent : exponent < limit) :
    (P.fieldBoundedPowerProgram limit).run
        (base, exponent) = base ^ exponent := by
  rw [P.fieldBoundedPowerProgram_run]
  simp [hexponent]

noncomputable abbrev CyclicInput
    (P : Presentation d) :=
  prodBitEncoding
    (prodBitEncoding (E P) (E P)) N

/-- One canonical coefficient's full cyclic quadratic term, including
the even-order binomial self-polarization power. -/
noncomputable def Presentation.fieldBoundedQuadraticCyclicProgram
    (limit : ℕ) :
    Program ((P.K × P.K) × ℕ) P.K
      (CyclicInput P) (E P) := by
  let data : Program ((P.K × P.K) × ℕ)
      (P.K × P.K) (CyclicInput P)
      (prodBitEncoding (E P) (E P)) :=
    projectFirst (prodBitEncoding (E P) (E P)) N
  let coefficient : Program ((P.K × P.K) × ℕ) ℕ
      (CyclicInput P) N :=
    projectSecond (prodBitEncoding (E P) (E P)) N
  let values : Program ((P.K × P.K) × ℕ)
      (List P.K) (CyclicInput P)
      (listBitEncoding (E P)) :=
    listFixedPrograms (CyclicInput P) (E P)
      ((List.finRange limit).map fun i =>
        (P.fieldQuadraticCyclicEntryProgram i.val).comp data)
  exact (selectFramedListGetD (E P) 1).comp
    (coefficient.fanout values)

/-- Running `P.fieldBoundedQuadraticCyclicProgram` on `(data, coefficient)` returns
    `(((List.finRange limit).map fun i => quadraticCyclicFieldValue P data
    i.val)[coefficient]?).getD 1`. -/
@[simp] theorem Presentation.fieldBoundedQuadraticCyclicProgram_run
    (limit : ℕ) (data : P.K × P.K)
    (coefficient : ℕ) :
    (P.fieldBoundedQuadraticCyclicProgram limit).run
        (data, coefficient) =
      (((List.finRange limit).map fun i =>
        quadraticCyclicFieldValue P data i.val)[coefficient]?).getD 1 := by
  simp [fieldBoundedQuadraticCyclicProgram,
    List.map_map, Function.comp_def]

/-- Below the limit, the cyclic program computes the quadratic cyclic value. -/
theorem Presentation.fieldBoundedQuadraticCyclicProgram_of_lt
    (limit : ℕ) (data : P.K × P.K)
    (coefficient : ℕ)
    (hcoefficient : coefficient < limit) :
    (P.fieldBoundedQuadraticCyclicProgram limit).run
        (data, coefficient) =
      quadraticCyclicFieldValue P data coefficient := by
  rw [P.fieldBoundedQuadraticCyclicProgram_run]
  simp [hcoefficient]

noncomputable abbrev CrossInput
    (P : Presentation d) :=
  prodBitEncoding (E P) (prodBitEncoding N N)

/-- A fixed-range cross-polarization term at two variable canonical
coefficients. The exponent is multiplied in the standard binary
arithmetic machine before bounded field-power selection. -/
noncomputable def Presentation.fieldBoundedQuadraticCrossProgram
    (limit : ℕ) :
    Program (P.K × (ℕ × ℕ)) P.K
      (CrossInput P) (E P) := by
  let base : Program (P.K × (ℕ × ℕ)) P.K
      (CrossInput P) (E P) :=
    projectFirst (E P) (prodBitEncoding N N)
  let coefficients : Program (P.K × (ℕ × ℕ))
      (ℕ × ℕ) (CrossInput P)
      (prodBitEncoding N N) :=
    projectSecond (E P) (prodBitEncoding N N)
  let exponent : Program (P.K × (ℕ × ℕ)) ℕ
      (CrossInput P) N :=
    multiplication.comp coefficients
  exact (P.fieldBoundedPowerProgram (limit * limit)).comp
    (base.fanout exponent)

/-- Running `P.fieldBoundedQuadraticCrossProgram` on `(base, (first, second))` returns
    `(P.fieldBoundedPowerProgram (limit * limit)).run (base, first * second)`. -/
@[simp] theorem Presentation.fieldBoundedQuadraticCrossProgram_run
    (limit : ℕ) (base : P.K)
    (first second : ℕ) :
    (P.fieldBoundedQuadraticCrossProgram limit).run
        (base, (first, second)) =
      (P.fieldBoundedPowerProgram
        (limit * limit)).run
          (base, first * second) := by
  simp [fieldBoundedQuadraticCrossProgram]

/-- Below the limit, the cross program computes the base to the product exponent. -/
theorem Presentation.fieldBoundedQuadraticCrossProgram_of_lt
    (limit : ℕ) (base : P.K)
    (first second : ℕ)
    (hfirst : first < limit)
    (hsecond : second < limit) :
    (P.fieldBoundedQuadraticCrossProgram limit).run
        (base, (first, second)) =
      base ^ (first * second) := by
  rw [P.fieldBoundedQuadraticCrossProgram_run]
  apply P.fieldBoundedPowerProgram_of_lt
  by_cases hzero : second = 0
  · simp [hzero]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt hfirst)
  · exact (Nat.mul_lt_mul_of_pos_right hfirst
      (Nat.pos_of_ne_zero hzero)).trans_le
        (Nat.mul_le_mul_left limit (Nat.le_of_lt hsecond))

noncomputable abbrev FieldBoundedPowerProgram.WordInput
    (P : Presentation d) :=
  prodBitEncoding
    (listBitEncoding (CyclicInput P))
    (listBitEncoding (CrossInput P))

/-- Multiply a framed self-term row and a framed cross-term row after
evaluating every bounded field exponent. Every packet cell is charged
to the physical input. -/
noncomputable def Presentation.fieldBoundedQuadraticWordProgram
    (limit : ℕ) :
    Program
      (List ((P.K × P.K) × ℕ) ×
        List (P.K × (ℕ × ℕ)))
      P.K (WordInput P) (E P) := by
  let cyclicEncoding := listBitEncoding (CyclicInput P)
  let crossEncoding := listBitEncoding (CrossInput P)
  let cyclic : Program _ (List ((P.K × P.K) × ℕ))
      (WordInput P) cyclicEncoding :=
    projectFirst cyclicEncoding crossEncoding
  let cross : Program _ (List (P.K × (ℕ × ℕ)))
      (WordInput P) crossEncoding :=
    projectSecond cyclicEncoding crossEncoding
  let cyclicProduct : Program _ P.K
      (WordInput P) (E P) :=
    P.fieldListProduct.comp
      ((mapFramedList
        (P.fieldBoundedQuadraticCyclicProgram limit)).comp
          cyclic)
  let crossProduct : Program _ P.K
      (WordInput P) (E P) :=
    P.fieldListProduct.comp
      ((mapFramedList
        (P.fieldBoundedQuadraticCrossProgram limit)).comp
          cross)
  exact P.multiplicationProgram.comp
    (cyclicProduct.fanout crossProduct)

/-- The word program multiplies the cyclic and cross values. -/
@[simp] theorem Presentation.fieldBoundedQuadraticWordProgram_run
    (limit : ℕ)
    (cyclic : List ((P.K × P.K) × ℕ))
    (cross : List (P.K × (ℕ × ℕ))) :
    (P.fieldBoundedQuadraticWordProgram limit).run
        (cyclic, cross) =
      (cyclic.map fun entry =>
        (P.fieldBoundedQuadraticCyclicProgram limit).run
          entry).prod *
        (cross.map fun entry =>
          (P.fieldBoundedQuadraticCrossProgram limit).run
            entry).prod := by
  simp [fieldBoundedQuadraticWordProgram]

/-- On canonical fixed-modulus coefficient packets, the printed
field value is exactly the full quadratic self-and-cross product. -/
theorem Presentation.fieldBoundedQuadraticWordProgram_exact
    (limit : ℕ)
    (cyclic : List ((P.K × P.K) × ℕ))
    (cross : List (P.K × (ℕ × ℕ)))
    (hcyclic : ∀ entry ∈ cyclic, entry.2 < limit)
    (hcross : ∀ entry ∈ cross,
      entry.2.1 < limit ∧ entry.2.2 < limit) :
    (P.fieldBoundedQuadraticWordProgram limit).run
        (cyclic, cross) =
      (cyclic.map fun entry =>
        quadraticCyclicFieldValue P entry.1
          entry.2).prod *
        (cross.map fun entry =>
          entry.1 ^ (entry.2.1 * entry.2.2)).prod := by
  rw [P.fieldBoundedQuadraticWordProgram_run]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro entry hentry
    exact P.fieldBoundedQuadraticCyclicProgram_of_lt
      limit entry.1 entry.2 (hcyclic entry hentry)
  · congr 1
    apply List.map_congr_left
    intro entry hentry
    exact P.fieldBoundedQuadraticCrossProgram_of_lt
      limit entry.1 entry.2.1 entry.2.2
      (hcross entry hentry).1
      (hcross entry hentry).2

end SymPlGH.Statement
