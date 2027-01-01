module

public import SymPlGH.Bridge.MarkerLeafNumericStepProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Bit size of numbered marker-surgery maps

Both numeric rows of a map have one entry per dart, and every entry is a
dart index. Thus their complete framed binary encoding has a quadratic
bound in the current dart count, independent of the rotation cycles.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev MarkerLeafNumericSize.N := natBitEncoding
open MarkerLeafNumericSize
abbrev MarkerLeafNumericSize.NL := listBitEncoding N
abbrev MarkerLeafNumericSize.Rows := prodBitEncoding NL NL
abbrev MarkerLeafNumericSize.Control := prodBitEncoding boolBitEncoding N
abbrev MarkerLeafNumericSize.Source := prodBitEncoding Rows (listBitEncoding Control)

/-- A complete numeric map table has a quadratic encoded bit bound. -/
theorem markerMapNumericTables_framedSize_le (code : MapCode) :
    Rows.size (markerMapNumericTables code) ≤
      6 * code.dartCount * (code.dartCount + 1) + 7 := by
  let n := code.dartCount
  have hrotation (value : ℕ)
      (hmem : value ∈ (markerMapNumericTables code).1) :
      N.size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (code.rotation dart).val
    omega
  have hpairing (value : ℕ)
      (hmem : value ∈ (markerMapNumericTables code).2) :
      N.size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (code.pairing dart).val
    omega
  have hr := listBitEncoding_size_le N
    (markerMapNumericTables code).1 n hrotation
  have hp := listBitEncoding_size_le N
    (markerMapNumericTables code).2 n hpairing
  have hlenr : (markerMapNumericTables code).1.length = n := by
    simp [markerMapNumericTables, n]
  have hlenp : (markerMapNumericTables code).2.length = n := by
    simp [markerMapNumericTables, n]
  rw [hlenr] at hr
  rw [hlenp] at hp
  simp only [prodBitEncoding_size]
  nlinarith

/-- Every prefix of a counted marker schedule has a quadratic table
bound in the base dart count plus twice the prefix length. -/
theorem markerScheduleNumericTables_framedSize_le
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (count : ℕ) :
    Rows.size
        (markerMapNumericTables (schedule.build count base)) ≤
      6 * (base.dartCount + 2 * count) *
        (base.dartCount + 2 * count + 1) + 7 := by
  simpa [schedule.build_dartCount] using
    markerMapNumericTables_framedSize_le
      (schedule.build count base)

/-- A complete framed control row pays a quadratic cap for every
schedule prefix, including isolated and attached steps. -/
theorem markerScheduleNumericPrefix_size_le_source
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (controls : List (Bool × ℕ))
    (count : ℕ) (hcount : count ≤ controls.length) :
    Rows.size (markerMapNumericTables (schedule.build count base)) ≤
      60 * (Source.size
        (markerMapNumericTables base, controls) + 1) ^ 2 := by
  let s := Source.size (markerMapNumericTables base, controls)
  have hrows := length_le_listBitEncodingSize N
    (markerMapNumericTables base).1
  have hlen : (markerMapNumericTables base).1.length =
      base.dartCount := by simp [markerMapNumericTables]
  have hsource : s =
      2 * Rows.size (markerMapNumericTables base) + 1 +
        (listBitEncoding Control).size controls := by
    simp only [s, prodBitEncoding_size]
  have hrowsSize : Rows.size (markerMapNumericTables base) =
      2 * NL.size (markerMapNumericTables base).1 + 1 +
        NL.size (markerMapNumericTables base).2 := by
    simp only [prodBitEncoding_size]
  have hbase : base.dartCount ≤ s := by
    rw [hlen] at hrows
    change base.dartCount ≤
      NL.size (markerMapNumericTables base).1 at hrows
    omega
  have hcontrols := length_le_listBitEncodingSize Control controls
  have hcountS : count ≤ s := by omega
  have hdarts : base.dartCount + 2 * count ≤ 3 * s := by omega
  have hsize := markerScheduleNumericTables_framedSize_le
    schedule base count
  have hmul :
      (base.dartCount + 2 * count) *
        (base.dartCount + 2 * count + 1) ≤
          (3 * s) * (3 * s + 1) :=
    Nat.mul_le_mul hdarts (by omega)
  change Rows.size (markerMapNumericTables
    (schedule.build count base)) ≤ 60 * (s + 1) ^ 2
  nlinarith

end SymPlGH.Bridge
