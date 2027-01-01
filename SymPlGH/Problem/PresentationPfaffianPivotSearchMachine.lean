module

public import SymPlGH.Problem.PresentationPfaffianSchurMatrixMachine
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Certified pivot search in one presented-field matrix row

The fixed-field encoding is injective. A singleton first-occurrence scan
therefore gives exact field equality, and an indexed scan of zero flags
finds the first nonzero entry after the diagonal. Zero is the absent-pivot
sentinel; every genuine pivot column is positive.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Semantic equality test used by the first-occurrence machine. -/
noncomputable def presentationFieldEqual
    {d : ℕ} (P : Presentation d)
    (input : P.K × P.K) : Bool := by
  classical
  exact decide (input.1 = input.2)

/-- Exact field equality over the fixed coordinate encoding, compiled from
the generic physically framed first-occurrence scanner. -/
noncomputable def presentationFieldEqualProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) Bool
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      boolBitEncoding := by
  classical
  letI : BEq P.K := instBEqOfDecidableEq
  letI : LawfulBEq P.K := by
    constructor
    intro a b h
    simpa using h
  let inputEncoding :=
    prodBitEncoding P.bitEncoding P.bitEncoding
  let first := projectFirst P.bitEncoding P.bitEncoding
  let second := projectSecond P.bitEncoding P.bitEncoding
  let singleton :=
    (singletonFramedList P.bitEncoding).comp second
  let index :=
    (firstIndexFramedList P.bitEncoding).comp
      (first.fanout singleton)
  let zero := constant inputEncoding natBitEncoding 0
  exact (equal.comp (index.fanout zero)).transport
    (presentationFieldEqual P)
    (by
      rintro ⟨left, right⟩
      change decide (([right] : List P.K).idxOf left = 0) =
        decide (left = right)
      by_cases h : left = right
      · subst right
        simp
      · simp [h])

/-- Running `presentationFieldEqualProgram` on `(left, right)` returns `presentationFieldEqual P
    (left, right)`. -/
@[simp] theorem presentationFieldEqualProgram_run
    {d : ℕ} (P : Presentation d)
    (left right : P.K) :
    (presentationFieldEqualProgram P).run
        (left, right) =
      presentationFieldEqual P (left, right) :=
  rfl

/-- A field entry is zero exactly when the singleton equality scanner
accepts its canonical coordinate word. -/
noncomputable def presentationFieldZeroProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K Bool P.bitEncoding boolBitEncoding :=
  (presentationFieldEqualProgram P).comp
    ((Program.identity P.bitEncoding).fanout
      (constant P.bitEncoding P.bitEncoding 0))

/-- Running `presentationFieldZeroProgram` on `value` returns `presentationFieldEqual P (value,
    0)`. -/
@[simp] theorem presentationFieldZeroProgram_run
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    (presentationFieldZeroProgram P).run value =
      presentationFieldEqual P (value, 0) := by
  simp [presentationFieldZeroProgram]

/-- First nonzero column in a row after its diagonal position, using
zero as an absent-pivot sentinel. -/
noncomputable def presentationNumericFirstPivotColumn
    {d : ℕ} (P : Presentation d)
    (row : List P.K) : ℕ := by
  let flags := (row.drop 1).map
    (fun value => presentationFieldEqual P (value, 0))
  let index := flags.idxOf false
  exact if index < flags.length then index + 1 else 0

/-- Standard TM2 pivot scan. It examines the physical row, so no trusted
matrix-dimension field is needed. -/
noncomputable def presentationNumericFirstPivotColumnProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) ℕ
      (listBitEncoding P.bitEncoding)
      natBitEncoding := by
  let inputEncoding := listBitEncoding P.bitEncoding
  let flags :=
    (mapFramedList
      (presentationFieldZeroProgram P)).comp
      (dropPrefixFramedList P.bitEncoding 1)
  let firstFalse :=
    (firstIndexFramedList boolBitEncoding).comp
      ((constant inputEncoding boolBitEncoding false).fanout flags)
  let flag_count :=
    (lengthFramedList boolBitEncoding).comp flags
  let found := lessThan.comp
    (firstFalse.fanout flag_count)
  let increment := add.comp
    (firstFalse.fanout
      (constant inputEncoding natBitEncoding 1))
  exact (selectByBool natBitEncoding).comp
    (found.fanout
      (increment.fanout
        (constant inputEncoding natBitEncoding 0)))

/-- Running `presentationNumericFirstPivotColumnProgram` on `row` returns
    `presentationNumericFirstPivotColumn P row`. -/
@[simp] theorem presentationNumericFirstPivotColumnProgram_run
    {d : ℕ} (P : Presentation d)
    (row : List P.K) :
    (presentationNumericFirstPivotColumnProgram P).run row =
      presentationNumericFirstPivotColumn P row := by
  have hzero : (presentationFieldZeroProgram P).run =
      fun value => presentationFieldEqual P (value, 0) := by
    funext value
    exact presentationFieldZeroProgram_run P value
  simp [presentationNumericFirstPivotColumnProgram,
    presentationNumericFirstPivotColumn,
    hzero]

/-- The sentinel is returned precisely when every off-diagonal entry in
the physical first row is zero. -/
theorem presentationNumericFirstPivotColumn_eq_zero_iff
    {d : ℕ} (P : Presentation d)
    (row : List P.K) :
    presentationNumericFirstPivotColumn P row = 0 ↔
      ∀ value ∈ row.drop 1, value = 0 := by
  classical
  let flags := (row.drop 1).map
    (fun value => presentationFieldEqual P (value, 0))
  have hflags : false ∈ flags ↔
      ∃ value ∈ row.drop 1, value ≠ 0 := by
    constructor
    · intro h
      obtain ⟨value, hv, hfalse⟩ := List.mem_map.mp h
      refine ⟨value, hv, ?_⟩
      simpa [presentationFieldEqual] using hfalse
    · rintro ⟨value, hv, hne⟩
      apply List.mem_map.mpr
      refine ⟨value, hv, ?_⟩
      simp [presentationFieldEqual, hne]
  change (if flags.idxOf false < flags.length then
      flags.idxOf false + 1 else 0) = 0 ↔ _
  have hsentinel :
      (if flags.idxOf false < flags.length then
        flags.idxOf false + 1 else 0) = 0 ↔
        false ∉ flags := by
    by_cases h : flags.idxOf false < flags.length
    · simp [h, List.idxOf_lt_length_iff.mp h]
    · simp only [ite_eq_right h, true_iff]
      intro hmem
      exact h (List.idxOf_lt_length_iff.mpr hmem)
  rw [hsentinel]
  constructor
  · intro hnot value hv
    by_contra hne
    exact hnot (hflags.mpr ⟨value, hv, hne⟩)
  · intro hall hmem
    obtain ⟨value, hv, hne⟩ := hflags.mp hmem
    exact hne (hall value hv)

/-- A non-sentinel pivot is a genuine nonzero entry inside the physical
row. This is the exact guard needed before a matrix relabelling and a
Schur division. -/
theorem presentationNumericFirstPivotColumn_valid
    {d : ℕ} (P : Presentation d)
    (row : List P.K)
    (hp : presentationNumericFirstPivotColumn P row ≠ 0) :
    ∃ h : presentationNumericFirstPivotColumn P row < row.length,
      row[presentationNumericFirstPivotColumn P row] ≠ 0 := by
  classical
  let flags := (row.drop 1).map
    (fun value => presentationFieldEqual P (value, 0))
  let index := flags.idxOf false
  have hlt : index < flags.length := by
    by_contra hnot
    have hzero : presentationNumericFirstPivotColumn P row = 0 := by
      change (if index < flags.length then index + 1 else 0) = 0
      simp [hnot]
    exact hp hzero
  have hpindex : presentationNumericFirstPivotColumn P row =
      index + 1 := by
    change (if index < flags.length then index + 1 else 0) = _
    simp [hlt]
  have hrow : index + 1 < row.length := by
    have hlength : flags.length = row.length - 1 := by
      simp [flags]
    omega
  refine ⟨hpindex ▸ hrow, ?_⟩
  have hflag : flags[index] = false :=
    List.getElem_idxOf hlt
  have htailBound : index < (row.drop 1).length := by
    simpa [flags] using hlt
  have htail : (row.drop 1)[index] ≠ 0 := by
    simpa [flags, presentationFieldEqual] using hflag
  simpa only [hpindex, List.getElem_drop, Nat.add_comm] using htail

end SymPlGH.Problem
