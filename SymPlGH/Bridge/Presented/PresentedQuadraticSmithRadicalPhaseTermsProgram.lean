module

public import SymPlGH.Statement.FieldBoundedPowerProductProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural

/-!
# Physical terms of a quadratic generator-word phase

The fixed-field phase row, Gram square, and one numeric coefficient
word are read from physical frames. One phase and one diagonal term
are emitted per coefficient; one cross term is emitted per ordered
upper pair. Each term is then evaluated by the bounded field-power
product machine. This module preserves the complete source order and
keeps out-of-range reads total; semantic correctness uses square and
canonical-word hypotheses.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev N_presentedQuadraticSmithRadicalPhaseTermsProgram := natBitEncoding
abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.NL := listBitEncoding N_presentedQuadraticSmithRadicalPhaseTermsProgram
open PresentedQuadraticSmithRadicalPhaseTermsProgram
abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.Indexed := prodBitEncoding N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram
abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.IndexedPair := prodBitEncoding Indexed Indexed
noncomputable abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.E (P : Presentation d) := P.bitEncoding
noncomputable abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.EL (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.ELL (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev Field_presentedQuadraticSmithRadicalPhaseTermsProgram (P : Presentation d) :=
  prodBitEncoding (ELL P) (EL P)
noncomputable abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.Source (P : Presentation d) :=
  prodBitEncoding (Field_presentedQuadraticSmithRadicalPhaseTermsProgram P) NL
noncomputable abbrev Term_presentedQuadraticSmithRadicalPhaseTermsProgram (P : Presentation d) :=
  prodBitEncoding (E P) N_presentedQuadraticSmithRadicalPhaseTermsProgram
noncomputable abbrev PresentedQuadraticSmithRadicalPhaseTermsProgram.Terms (P : Presentation d) :=
  listBitEncoding (Term_presentedQuadraticSmithRadicalPhaseTermsProgram P)

/-- Read one normalized generator phase and its coefficient. -/
noncomputable def quadraticPhaseWordUnitTermProgram :
    Program (List P.K × (ℕ × ℕ)) (P.K × ℕ)
      (prodBitEncoding (EL P) Indexed) (Term_presentedQuadraticSmithRadicalPhaseTermsProgram P) := by
  let I := prodBitEncoding (EL P) Indexed
  let phases : Program _ (List P.K) I (EL P) :=
    projectFirst (EL P) Indexed
  let pair : Program _ (ℕ × ℕ) I Indexed :=
    projectSecond (EL P) Indexed
  let index : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectFirst N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp pair
  let coefficient : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectSecond N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp pair
  let phase : Program _ P.K I (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (index.fanout phases)
  exact phase.fanout coefficient

/-- The unit term program pairs the phase of an index with its coefficient. -/
@[simp] theorem quadraticPhaseWordUnitTermProgram_run
    (phases : List P.K) (index coefficient : ℕ) :
    (quadraticPhaseWordUnitTermProgram P).run
      (phases, (index, coefficient)) =
        (phases[index]?.getD 0, coefficient) := by
  simp [quadraticPhaseWordUnitTermProgram]

/-- A fixed lookup pays for the diagonal binomial exponent on every
canonical coefficient. -/
noncomputable def quadraticChooseTwoProgram
    (modulus : ℕ) : Program ℕ ℕ N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
  fixedFiniteValueTableProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram
    (List.range modulus) (fun value => value.choose 2) 0

/-- The choose-two program computes the canonical value. -/
theorem quadraticChooseTwoProgram_canonical
    (modulus coefficient : ℕ)
    (hcoefficient : coefficient < modulus) :
    (quadraticChooseTwoProgram modulus).run coefficient =
      coefficient.choose 2 := by
  exact fixedFiniteValueTableProgram_mem N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram
    (List.range modulus) (fun value => value.choose 2)
    0 coefficient (List.mem_range.mpr hcoefficient)

/-- Read one diagonal Gram entry and its binomial exponent. -/
noncomputable def quadraticPhaseWordDiagonalTermProgram
    (modulus : ℕ) :
    Program (List (List P.K) × (ℕ × ℕ)) (P.K × ℕ)
      (prodBitEncoding (ELL P) Indexed) (Term_presentedQuadraticSmithRadicalPhaseTermsProgram P) := by
  let I := prodBitEncoding (ELL P) Indexed
  let polar : Program _ (List (List P.K)) I (ELL P) :=
    projectFirst (ELL P) Indexed
  let pair : Program _ (ℕ × ℕ) I Indexed :=
    projectSecond (ELL P) Indexed
  let index : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectFirst N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp pair
  let coefficient : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectSecond N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp pair
  let row : Program _ (List P.K) I (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (index.fanout polar)
  let diagonal : Program _ P.K I (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (index.fanout row)
  let exponent : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (quadraticChooseTwoProgram modulus).comp coefficient
  exact diagonal.fanout exponent

/-- The diagonal term program pairs the diagonal polar value with the binomial exponent. -/
@[simp] theorem quadraticPhaseWordDiagonalTermProgram_run
    (modulus : ℕ) (polar : List (List P.K))
    (index coefficient : ℕ) :
    (quadraticPhaseWordDiagonalTermProgram P modulus).run
      (polar, (index, coefficient)) =
        (((polar[index]?.getD [])[index]?.getD 0),
          (quadraticChooseTwoProgram modulus).run
            coefficient) := by
  simp [quadraticPhaseWordDiagonalTermProgram]

/-- Keep only `i < j` from physically enumerated coefficient pairs. -/
noncomputable def quadraticUpperIndexedPairProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      IndexedPair boolBitEncoding := by
  let left : Program _ (ℕ × ℕ) IndexedPair Indexed :=
    projectFirst Indexed Indexed
  let right : Program _ (ℕ × ℕ) IndexedPair Indexed :=
    projectSecond Indexed Indexed
  let first : Program _ ℕ IndexedPair N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectFirst N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp left
  let second : Program _ ℕ IndexedPair N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectFirst N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp right
  exact lessThan.comp (first.fanout second)

/-- The upper pair test checks that the first index is smaller. -/
@[simp] theorem quadraticUpperIndexedPairProgram_run
    (first second : ℕ × ℕ) :
    quadraticUpperIndexedPairProgram.run (first, second) =
      decide (first.1 < second.1) := by
  simp [quadraticUpperIndexedPairProgram,
    lessThan_run]

/-- Read one upper Gram entry and multiply its two coefficients. -/
noncomputable def quadraticPhaseWordCrossTermProgram :
    Program (List (List P.K) ×
      ((ℕ × ℕ) × (ℕ × ℕ))) (P.K × ℕ)
      (prodBitEncoding (ELL P) IndexedPair) (Term_presentedQuadraticSmithRadicalPhaseTermsProgram P) := by
  let I := prodBitEncoding (ELL P) IndexedPair
  let polar : Program _ (List (List P.K)) I (ELL P) :=
    projectFirst (ELL P) IndexedPair
  let pair : Program _ ((ℕ × ℕ) × (ℕ × ℕ))
      I IndexedPair :=
    projectSecond (ELL P) IndexedPair
  let left : Program _ (ℕ × ℕ) I Indexed :=
    (projectFirst Indexed Indexed).comp pair
  let right : Program _ (ℕ × ℕ) I Indexed :=
    (projectSecond Indexed Indexed).comp pair
  let firstIndex : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectFirst N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp left
  let secondIndex : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectFirst N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp right
  let firstCoefficient : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectSecond N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp left
  let secondCoefficient : Program _ ℕ I N_presentedQuadraticSmithRadicalPhaseTermsProgram :=
    (projectSecond N_presentedQuadraticSmithRadicalPhaseTermsProgram N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp right
  let row : Program _ (List P.K) I (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (firstIndex.fanout polar)
  let entry : Program _ P.K I (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (secondIndex.fanout row)
  exact entry.fanout
    (multiplication.comp
      (firstCoefficient.fanout secondCoefficient))

/-- The cross term program pairs the polar value of two indices with the product of their
    coefficients. -/
@[simp] theorem quadraticPhaseWordCrossTermProgram_run
    (polar : List (List P.K))
    (first second : ℕ × ℕ) :
    (quadraticPhaseWordCrossTermProgram P).run
      (polar, (first, second)) =
        (((polar[first.1]?.getD [])[second.1]?.getD 0),
          first.2 * second.2) := by
  simp [quadraticPhaseWordCrossTermProgram]

/-- The complete polynomial-size physical term list for one
coefficient word. It retains source order and all field values. -/
noncomputable def quadraticPhaseWordTermsProgram
    (modulus : ℕ) :
    Program ((List (List P.K) × List P.K) × List ℕ)
      (List (P.K × ℕ)) (Source P) (Terms P) := by
  let I := Source P
  let table : Program _ (List (List P.K) × List P.K)
      I (Field_presentedQuadraticSmithRadicalPhaseTermsProgram P) :=
    projectFirst (Field_presentedQuadraticSmithRadicalPhaseTermsProgram P) NL
  let coefficients : Program _ (List ℕ) I NL :=
    projectSecond (Field_presentedQuadraticSmithRadicalPhaseTermsProgram P) NL
  let polar : Program _ (List (List P.K)) I (ELL P) :=
    (projectFirst (ELL P) (EL P)).comp table
  let phases : Program _ (List P.K) I (EL P) :=
    (projectSecond (ELL P) (EL P)).comp table
  let indexed : Program _ (List (ℕ × ℕ)) I
      (listBitEncoding Indexed) :=
    (enumerateFramedList N_presentedQuadraticSmithRadicalPhaseTermsProgram).comp coefficients
  let unitTerms : Program _ (List (P.K × ℕ))
      I (Terms P) :=
    (retainedWordRow
      (quadraticPhaseWordUnitTermProgram P)).comp
        (phases.fanout indexed)
  let diagonalTerms : Program _ (List (P.K × ℕ))
      I (Terms P) :=
    (retainedWordRow
      (quadraticPhaseWordDiagonalTermProgram
        P modulus)).comp (polar.fanout indexed)
  let pairs : Program _
      (List ((ℕ × ℕ) × (ℕ × ℕ))) I
      (listBitEncoding IndexedPair) :=
    (cartesianFramedList Indexed Indexed).comp
      (indexed.fanout indexed)
  let upper : Program _
      (List ((ℕ × ℕ) × (ℕ × ℕ))) I
      (listBitEncoding IndexedPair) :=
    (filterFramedList quadraticUpperIndexedPairProgram).comp
      pairs
  let crossTerms : Program _ (List (P.K × ℕ))
      I (Terms P) :=
    (retainedWordRow
      (quadraticPhaseWordCrossTermProgram P)).comp
        (polar.fanout upper)
  let first := (appendFramedList (Term_presentedQuadraticSmithRadicalPhaseTermsProgram P)).comp
    (unitTerms.fanout diagonalTerms)
  exact (appendFramedList (Term_presentedQuadraticSmithRadicalPhaseTermsProgram P)).comp
    (first.fanout crossTerms)

/-- Pure value printed by the physical term machine, with the fixed
choose-two lookup retained for malformed numeric coefficients. -/
noncomputable def quadraticPhaseWordTerms
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ) : List (P.K × ℕ) :=
  let indexed := coefficients.mapIdx fun index value =>
    (index, value)
  let upper :=
    (indexed.flatMap fun first =>
      indexed.map fun second => (first, second)).filter
        (fun pair => pair.1.1 < pair.2.1)
  (indexed.map fun pair =>
    (field.2[pair.1]?.getD 0, pair.2)) ++
  (indexed.map fun pair =>
    (((field.1[pair.1]?.getD [])[pair.1]?.getD 0),
      (quadraticChooseTwoProgram modulus).run pair.2)) ++
  (upper.map fun pair =>
    (((field.1[pair.1.1]?.getD [])[pair.2.1]?.getD 0),
      pair.1.2 * pair.2.2))

/-- `quadraticPhaseWordTermsProgram` computes `quadraticPhaseWordTerms`. -/
@[simp] theorem quadraticPhaseWordTermsProgram_run
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ) :
    (quadraticPhaseWordTermsProgram P modulus).run
      (field, coefficients) =
        quadraticPhaseWordTerms P modulus
          field coefficients := by
  have hunit :
      (fun pair : ℕ × ℕ =>
        (quadraticPhaseWordUnitTermProgram P).run
          (field.2, pair)) =
      (fun pair => (field.2[pair.1]?.getD 0, pair.2)) := by
    funext pair
    exact quadraticPhaseWordUnitTermProgram_run
      P field.2 pair.1 pair.2
  have hdiagonal :
      (fun pair : ℕ × ℕ =>
        (quadraticPhaseWordDiagonalTermProgram
          P modulus).run (field.1, pair)) =
      (fun pair =>
        (((field.1[pair.1]?.getD [])[pair.1]?.getD 0),
          (quadraticChooseTwoProgram modulus).run pair.2)) := by
    funext pair
    exact quadraticPhaseWordDiagonalTermProgram_run
      P modulus field.1 pair.1 pair.2
  have hcross :
      (fun pair : (ℕ × ℕ) × (ℕ × ℕ) =>
        (quadraticPhaseWordCrossTermProgram P).run
          (field.1, pair)) =
      (fun pair =>
        (((field.1[pair.1.1]?.getD
            [])[pair.2.1]?.getD 0),
          pair.1.2 * pair.2.2)) := by
    funext pair
    exact quadraticPhaseWordCrossTermProgram_run
      P field.1 pair.1 pair.2
  have hupper : quadraticUpperIndexedPairProgram.run =
      (fun pair : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (pair.1.1 < pair.2.1)) := by
    funext pair
    exact quadraticUpperIndexedPairProgram_run
      pair.1 pair.2
  simp [quadraticPhaseWordTermsProgram,
    quadraticPhaseWordTerms,
    retainedWordRow_run,
    hunit, hdiagonal, hcross, hupper]

/-- All exponents printed from a canonical fixed-modulus word fit a
single construction-time bound, even for the diagonal binomial and
upper-pair products. -/
theorem quadraticPhaseWordTerms_bounded
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ)
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus) :
    ∀ term ∈ quadraticPhaseWordTerms P modulus
        field coefficients,
      term.2 < modulus * modulus + 1 := by
  let indexed := coefficients.mapIdx fun index value =>
    (index, value)
  have hindexed : ∀ pair ∈ indexed,
      pair.2 < modulus := by
    intro pair hpair
    change pair ∈ coefficients.mapIdx
      (fun index value => (index, value)) at hpair
    rw [List.mapIdx_eq_ofFn] at hpair
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hpair
    exact hcanonical _ (List.getElem_mem index.isLt)
  have hbound (value : ℕ) (hvalue : value < modulus) :
      value < modulus * modulus + 1 := by
    nlinarith
  intro term hterm
  change term ∈
      (indexed.map fun pair =>
        (field.2[pair.1]?.getD 0, pair.2)) ++
      (indexed.map fun pair =>
        (((field.1[pair.1]?.getD [])[pair.1]?.getD 0),
          (quadraticChooseTwoProgram modulus).run pair.2)) ++
      (((indexed.flatMap fun first =>
          indexed.map fun second => (first, second)).filter
            (fun pair => pair.1.1 < pair.2.1)).map
        fun pair =>
          (((field.1[pair.1.1]?.getD
              [])[pair.2.1]?.getD 0),
            pair.1.2 * pair.2.2)) at hterm
  rcases List.mem_append.mp hterm with hfront | hcross
  · rcases List.mem_append.mp hfront with hunit | hdiagonal
    · obtain ⟨pair, hpair, rfl⟩ :=
        List.mem_map.mp hunit
      exact hbound pair.2 (hindexed pair hpair)
    · obtain ⟨pair, hpair, rfl⟩ :=
        List.mem_map.mp hdiagonal
      rw [quadraticChooseTwoProgram_canonical
        modulus pair.2 (hindexed pair hpair)]
      have hchoose : pair.2.choose 2 ≤ pair.2 ^ 2 :=
        Nat.choose_le_pow pair.2 2
      have hsquare : pair.2 ^ 2 ≤
          modulus * modulus := by
        nlinarith [hindexed pair hpair]
      omega
  · obtain ⟨pair, hpair, rfl⟩ :=
      List.mem_map.mp hcross
    have hraw := (List.mem_filter.mp hpair).1
    obtain ⟨first, hfirst, hsecond⟩ :=
      List.mem_flatMap.mp hraw
    obtain ⟨second, hsecondMem, rfl⟩ :=
      List.mem_map.mp hsecond
    have hfirstBound := hindexed first hfirst
    have hsecondBound := hindexed second hsecondMem
    nlinarith

/-- Run the checked bounded-power product on every physically
printed phase, diagonal, and upper Gram term. -/
noncomputable def quadraticPhaseWordValueProgram
    (modulus : ℕ) :
    Program ((List (List P.K) × List P.K) × List ℕ)
      P.K (Source P) P.bitEncoding :=
  (P.fieldBoundedPowerProductProgram
    (modulus * modulus + 1)).comp
      (quadraticPhaseWordTermsProgram P modulus)

/-- The phase word value program multiplies the bounded powers of all terms. -/
@[simp] theorem quadraticPhaseWordValueProgram_run
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ) :
    (quadraticPhaseWordValueProgram P modulus).run
      (field, coefficients) =
        (P.fieldBoundedPowerProductProgram
          (modulus * modulus + 1)).run
            (quadraticPhaseWordTerms P modulus
              field coefficients) := by
  simp [quadraticPhaseWordValueProgram]

/-- The complete paid arithmetic value is the exact product of all
printed field phase and Gram powers on canonical coefficient words. -/
theorem quadraticPhaseWordValueProgram_exact_powerTerms
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ)
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus) :
    (quadraticPhaseWordValueProgram P modulus).run
      (field, coefficients) =
      ((quadraticPhaseWordTerms P modulus
        field coefficients).map fun term =>
          term.1 ^ term.2).prod := by
  rw [quadraticPhaseWordValueProgram_run]
  exact P.fieldBoundedPowerProductProgram_exact
    (modulus * modulus + 1)
    (quadraticPhaseWordTerms P modulus
      field coefficients)
    (quadraticPhaseWordTerms_bounded P modulus
      field coefficients hcanonical)

end SymPlGH.Bridge
