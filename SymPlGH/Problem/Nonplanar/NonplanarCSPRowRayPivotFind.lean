module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayPivotCompare
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid nonzero pivot search for exact field rows

A fixed-presentation program marks each physical field entry as zero
or nonzero, then finds the first true flag. Its numeric result is at
most the input row length, including for a zero row. No semantic row
oracle or unbounded search is hidden in the pivot selection.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-paid exact nonzero test on one field entry. -/
noncomputable def fieldValueNonzeroProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K Bool P.bitEncoding
      boolBitEncoding := by
  let singleton := singletonFramedList
    P.bitEncoding
  let zero := (fieldRowZeroCheckProgram P).comp
    singleton
  let negate := ofFiniteDomain
    boolBitEncoding boolBitEncoding Bool.not
  exact negate.comp zero

/-- The nonzero test accepts exactly the nonzero field values. -/
theorem fieldValueNonzeroProgram_eq_true_iff
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    (fieldValueNonzeroProgram P).run value =
      true ↔ value ≠ 0 := by
  classical
  simp only [fieldValueNonzeroProgram,
    Program.comp_run,
    singletonFramedList_run,
    ofFiniteDomain_run]
  have hzero :
      (fieldRowZeroCheckProgram P).run
        [value] = true ↔ value = 0 := by
    simpa only [List.map_singleton,
      List.cons.injEq, and_true] using
      fieldRowZeroCheckProgram_eq_true_iff
        P [value]
  cases h : (fieldRowZeroCheckProgram P).run
      [value] <;> simp_all

/-- The exact nonzero flag of every physical field coordinate. -/
noncomputable def fieldRowNonzeroBitsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) (List Bool)
      (listBitEncoding P.bitEncoding)
      (listBitEncoding boolBitEncoding) :=
  mapFramedList (fieldValueNonzeroProgram P)

/-- Running `fieldRowNonzeroBitsProgram` on `row` returns `row.map (fieldValueNonzeroProgram
    P).run`. -/
@[simp] theorem fieldRowNonzeroBitsProgram_run
    {d : ℕ} (P : Presentation d)
    (row : List P.K) :
    (fieldRowNonzeroBitsProgram P).run row =
      row.map (fieldValueNonzeroProgram P).run :=
  mapFramedList_run _ row

/-- Numeric position of the first nonzero exact field coordinate;
zero rows return their physical length. -/
noncomputable def fieldRowFirstNonzeroProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) ℕ
      (listBitEncoding P.bitEncoding)
      natBitEncoding := by
  let E := listBitEncoding P.bitEncoding
  let flag := (fieldRowNonzeroBitsProgram P)
  let trueBit : Program (List P.K) Bool
      E boolBitEncoding :=
    constant E boolBitEncoding true
  exact (firstIndexFramedList
    boolBitEncoding).comp
      (trueBit.fanout flag)

/-- The program returns the index of the first nonzero entry of the row, or the length of the row
    when every entry is zero. -/
@[simp] theorem fieldRowFirstNonzeroProgram_run
    {d : ℕ} (P : Presentation d)
    (row : List P.K) :
    (fieldRowFirstNonzeroProgram P).run row =
      (row.map (fieldValueNonzeroProgram P).run).idxOf
        true := by
  simp [fieldRowFirstNonzeroProgram]

/-- The physical pivot index never exceeds the supplied row length.
For a typed original-language marginal row, this is the fixed-domain
output-height bound `≤ d`. -/
theorem fieldRowFirstNonzeroProgram_le_length
    {d : ℕ} (P : Presentation d)
    (row : List P.K) :
    (fieldRowFirstNonzeroProgram P).run row ≤
      row.length := by
  rw [fieldRowFirstNonzeroProgram_run]
  simpa only [List.length_map] using
    (List.idxOf_le_length
      (l := row.map
        (fieldValueNonzeroProgram P).run)
      (a := true))

/-- A typed `d`-coordinate row has a source-built pivot exactly when
it is nonzero. The failure sentinel is the fixed number `d`. -/
theorem fieldRowFirstNonzeroProgram_lt_iff
    {d : ℕ} (P : Presentation d)
    (row : Fin d → P.K) :
    (fieldRowFirstNonzeroProgram P).run
      (List.ofFn row) < d ↔
      ∃ i : Fin d, row i ≠ 0 := by
  rw [fieldRowFirstNonzeroProgram_run]
  have hlength :
      (List.ofFn row |>.map
        (fieldValueNonzeroProgram P).run).length = d := by
    simp
  have hmem :
      (List.ofFn row |>.map
        (fieldValueNonzeroProgram P).run).idxOf
          true < d ↔
        true ∈ (List.ofFn row).map
          (fieldValueNonzeroProgram P).run := by
    simpa only [hlength] using
      (List.idxOf_lt_length_iff
        (l := (List.ofFn row).map
          (fieldValueNonzeroProgram P).run)
        (a := true))
  rw [hmem]
  simp only [List.mem_map, List.mem_ofFn]
  constructor
  · rintro ⟨value, ⟨i, hi⟩, hflag⟩
    subst value
    exact ⟨i,
      (fieldValueNonzeroProgram_eq_true_iff
        P (row i)).mp hflag⟩
  · rintro ⟨i, hnonzero⟩
    exact ⟨row i, ⟨i, rfl⟩,
      (fieldValueNonzeroProgram_eq_true_iff
        P (row i)).mpr hnonzero⟩

/-- Whenever the physical index is in range, it points to a
nonzero original field coordinate. -/
theorem fieldRowFirstNonzeroProgram_pivot_nonzero
    {d : ℕ} (P : Presentation d)
    (row : Fin d → P.K)
    (hindex :
      (fieldRowFirstNonzeroProgram P).run
        (List.ofFn row) < d) :
    row ⟨(fieldRowFirstNonzeroProgram P).run
      (List.ofFn row), hindex⟩ ≠ 0 := by
  let bits :=
    (List.ofFn row).map
      (fieldValueNonzeroProgram P).run
  have hlength : bits.length = d := by
    simp [bits]
  have hidx : bits.idxOf true < bits.length := by
    rw [hlength]
    simpa only [fieldRowFirstNonzeroProgram_run]
      using hindex
  have hvalue :=
    List.getElem_idxOf (xs := bits)
      (x := true) hidx
  simp only [bits, List.getElem_map,
    List.getElem_ofFn] at hvalue
  simpa only [fieldRowFirstNonzeroProgram_run]
    using (fieldValueNonzeroProgram_eq_true_iff
      P _).mp hvalue

/-- The out-of-range sentinel `d` is exactly the zero-row case on
a typed original-language marginal row. -/
theorem fieldRowFirstNonzeroProgram_eq_domain_iff_zero
    {d : ℕ} (P : Presentation d)
    (row : Fin d → P.K) :
    (fieldRowFirstNonzeroProgram P).run
      (List.ofFn row) = d ↔
      ∀ i : Fin d, row i = 0 := by
  have hle :
      (fieldRowFirstNonzeroProgram P).run
        (List.ofFn row) ≤ d := by
    simpa using
      fieldRowFirstNonzeroProgram_le_length
        P (List.ofFn row)
  constructor
  · intro heq i
    by_contra hnonzero
    have hlt :=
      (fieldRowFirstNonzeroProgram_lt_iff
        P row).mpr ⟨i, hnonzero⟩
    omega
  · intro hzero
    by_contra hne
    have hlt :
        (fieldRowFirstNonzeroProgram P).run
          (List.ofFn row) < d := by omega
    obtain ⟨i, hnonzero⟩ :=
      (fieldRowFirstNonzeroProgram_lt_iff
        P row).mp hlt
    exact hnonzero (hzero i)

/-- The first-nonzero search returns an index below `d` exactly when the row is nonzero. -/
theorem fieldRowFirstNonzeroProgram_lt_iff_ne_zero
    {d : ℕ} (P : Presentation d)
    (row : Fin d → P.K) :
    (fieldRowFirstNonzeroProgram P).run
      (List.ofFn row) < d ↔ row ≠ 0 := by
  have hle :
      (fieldRowFirstNonzeroProgram P).run
        (List.ofFn row) ≤ d := by
    simpa using
      fieldRowFirstNonzeroProgram_le_length
        P (List.ofFn row)
  have hzero :=
    fieldRowFirstNonzeroProgram_eq_domain_iff_zero
      P row
  constructor
  · intro hlt hrow
    have heq := hzero.mpr
      (fun i => by simpa using congrFun hrow i)
    omega
  · intro hrow
    by_contra hnot
    have heq :
        (fieldRowFirstNonzeroProgram P).run
          (List.ofFn row) = d := by omega
    apply hrow
    funext i
    exact hzero.mp heq i

end SymPlGH.Problem.CaiChen
