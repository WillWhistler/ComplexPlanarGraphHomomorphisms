module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayPivotFind
public import SymPlGH.Statement.LagrangeCoefficientRowProgram
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid normalized packet from one exact field row

An exact `d`-coordinate physical field row determines either the zero
packet or a first nonzero pivot and its normalized vector. The field
entries must already be supplied by a costed evaluator or physical
table; this program neither computes a marginal nor assigns a class.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Normalize a supplied physical field row at its first nonzero
coordinate. The output is `none` if no coordinate is nonzero. -/
noncomputable def normalizedFieldRowPacketProgram
    {d : ℕ} (P : Presentation d)
    (default : Fin d) :
    Program (List P.K) (Option (Fin d × List P.K))
      (listBitEncoding P.bitEncoding)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))) := by
  let V := P.bitEncoding
  let R := listBitEncoding V
  let F := finBitEncoding d
  let Pair := prodBitEncoding F R
  let O := optionBitEncoding Pair
  let index := fieldRowFirstNonzeroProgram P
  let bound : Program (List P.K) ℕ R natBitEncoding :=
    constant R natBitEncoding d
  let nonzero := lessThan.comp (index.fanout bound)
  let domain : Program (List P.K) (List (Fin d))
      R (listBitEncoding F) :=
    constant R (listBitEncoding F) (List.finRange d)
  let pivot : Program (List P.K) (Fin d) R F :=
    (selectFramedListGetD F default).comp
      (index.fanout domain)
  let pivotValue : Program (List P.K) P.K R V :=
    (selectFramedListGetD V 0).comp
      (index.fanout (Program.identity R))
  let inverse := P.inverseProgram.comp pivotValue
  let normalized := P.scaleCoefficientRowProgram.comp
    (inverse.fanout (Program.identity R))
  let present : Program (List P.K)
      (Option (Fin d × List P.K)) R O :=
    (optionSome Pair).comp (pivot.fanout normalized)
  let absent : Program (List P.K)
      (Option (Fin d × List P.K)) R O :=
    constant R O none
  exact (selectByBool O).comp
    (nonzero.fanout (present.fanout absent))

/-- If the row has a nonzero entry, the normalized row packet program returns the colour of the
    first nonzero entry together with the row divided by that entry; otherwise it returns `none`. -/
@[simp] theorem normalizedFieldRowPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (default : Fin d) (row : List P.K) :
    (normalizedFieldRowPacketProgram P default).run row =
      if (fieldRowFirstNonzeroProgram P).run row < d then
        some
          ((List.finRange d)[(fieldRowFirstNonzeroProgram P).run row]?.getD
              default,
            row.map fun value =>
              (row[(fieldRowFirstNonzeroProgram P).run row]?.getD 0)⁻¹ *
                value)
      else none := by
  simp [normalizedFieldRowPacketProgram]

/-- On typed rows, the physical packet is missing exactly for the
zero vector. The explicit fallback requires an inhabited domain. -/
theorem normalizedFieldRowPacketProgram_none_iff_zero
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (row : Fin d → P.K) :
    (normalizedFieldRowPacketProgram P default).run
      (List.ofFn row) = none ↔ row = 0 := by
  rw [normalizedFieldRowPacketProgram_run]
  by_cases hindex :
      (fieldRowFirstNonzeroProgram P).run
        (List.ofFn row) < d
  · have hrow :=
      (fieldRowFirstNonzeroProgram_lt_iff_ne_zero
        P row).mp hindex
    rw [ite_eq_left hindex]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (hrow h)
  · have hrow : row = 0 := by
      by_contra hne
      exact hindex
        ((fieldRowFirstNonzeroProgram_lt_iff_ne_zero
          P row).mpr hne)
    rw [ite_eq_right hindex]
    simp [hrow]

/-- A nonzero typed input prints its first nonzero pivot and the
pointwise normalized row. The pivot entry is one, and multiplying
the printed row by the original pivot value recovers every entry. -/
theorem normalizedFieldRowPacketProgram_nonzero
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (row : Fin d → P.K) (hrow : row ≠ 0) :
    ∃ pivot : Fin d,
      (normalizedFieldRowPacketProgram P default).run
        (List.ofFn row) =
          some (pivot,
            List.ofFn fun colour =>
              (row pivot)⁻¹ * row colour) ∧
      row pivot ≠ 0 ∧
      (row pivot)⁻¹ * row pivot = 1 ∧
      (∀ colour : Fin d,
        row colour =
          row pivot * ((row pivot)⁻¹ * row colour)) := by
  have hindex :=
    (fieldRowFirstNonzeroProgram_lt_iff_ne_zero
      P row).mpr hrow
  let pivot : Fin d :=
    ⟨(fieldRowFirstNonzeroProgram P).run
      (List.ofFn row), hindex⟩
  have hpivot : row pivot ≠ 0 :=
    fieldRowFirstNonzeroProgram_pivot_nonzero
      P row hindex
  refine ⟨pivot, ?_, hpivot, ?_, ?_⟩
  · rw [normalizedFieldRowPacketProgram_run]
    rw [ite_eq_left hindex]
    have hfin :
        (List.finRange d)[(fieldRowFirstNonzeroProgram P).run
            (List.ofFn row)]?.getD default = pivot := by
      have hlt :
          (fieldRowFirstNonzeroProgram P).run
              (List.ofFn row) < (List.finRange d).length := by
        simpa using hindex
      rw [List.getElem?_eq_getElem hlt]
      simp [pivot, List.finRange]
    have hvalue :
        (List.ofFn row)[(fieldRowFirstNonzeroProgram P).run
            (List.ofFn row)]?.getD 0 = row pivot := by
      have hlt :
          (fieldRowFirstNonzeroProgram P).run
              (List.ofFn row) < (List.ofFn row).length := by
        simpa using hindex
      rw [List.getElem?_eq_getElem hlt]
      simp [pivot]
    rw [hfin, hvalue]
    simp [List.map_ofFn, Function.comp_def]
  · exact inv_mul_cancel₀ hpivot
  · intro colour
    simp [hpivot]

end SymPlGH.Problem.CaiChen
