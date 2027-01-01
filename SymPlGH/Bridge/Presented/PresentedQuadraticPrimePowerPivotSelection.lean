module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotSelectorCorrect
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Core.Finite.FinitePrimePowerGramUnitEntry

/-!
# Source-paid unit Gram pivot selection at a fixed prime power

The dense Smith selector scans a canonical physical matrix
and returns a least-valuation active entry. A quadratic Gram matrix
can reuse that standard-TM2 selector. If any active entry has unit
valuation, the selected entry is a unit in `ZMod (p^a)`. If no active
diagonal entry is a unit, the selected unit is off diagonal and is a
candidate for a two-generator block. This module selects only one
pivot; updating the orthogonal remainder and iterating are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core

/-- A physically present active unit-valuation Gram entry forces the
costed minimum selector to return valuation zero. -/
theorem denseGramSelect_unitValuation
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (row column : ℕ)
    (hrow : row < system.2.length)
    (hcolumn : column < system.2[row].1.length)
    (hrowActive : start ≤ row)
    (hcolumnActive : start ≤ column)
    (hunit : truncatedPVal p exponent
      system.2[row].1[column] = 0) :
    ((densePivotSelectProgram p exponent).run
      (start, system)).1 = 0 := by
  have hle := densePivotMinimum_le_active
    p exponent start system hvalid row column
      hrow hcolumn hrowActive hcolumnActive
  rw [hunit] at hle
  have hresult : ((densePivotSelectProgram p exponent).run
      (start, system)).1 =
        densePivotMinimum p exponent start system := by
    simp [densePivotSelectProgram_run, densePivotMinimum,
      densePivotTagged]
  omega

/-- A selected unit-valuation entry is an actual unit of the
prime-power residue ring. The exact numeric row/column witness is
part of the paid selector output. -/
theorem denseGramSelect_unitPivot
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (row column : ℕ)
    (hrow : row < system.2.length)
    (hcolumn : column < system.2[row].1.length)
    (hrowActive : start ≤ row)
    (hcolumnActive : start ≤ column)
    (hunit : truncatedPVal p exponent
      system.2[row].1[column] = 0) :
    ∃ (chosenRow : ℕ) (hchosenRow : chosenRow < system.2.length)
      (chosenColumn : ℕ)
      (hchosenColumn : chosenColumn <
        system.2[chosenRow].1.length),
      ((densePivotSelectProgram p exponent).run
        (start, system)).2 =
          (chosenRow,
            (chosenColumn,
              system.2[chosenRow].1[chosenColumn])) ∧
      start ≤ chosenRow ∧ start ≤ chosenColumn ∧
      IsUnit ((system.2[chosenRow].1[chosenColumn] : ℕ) :
        ZMod (p ^ exponent)) := by
  have hzero := denseGramSelect_unitValuation
    p exponent start system hvalid row column
      hrow hcolumn hrowActive hcolumnActive hunit
  have hstrict : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent := by
    rw [hzero]
    exact hexponent
  obtain ⟨chosenRow, hchosenRow, chosenColumn,
      hchosenColumn, hposition, hrowActive',
      hcolumnActive', hnonzero, hvaluation, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hstrict
  have hpadic : padicValNat p
      system.2[chosenRow].1[chosenColumn] = 0 := by
    rw [hzero] at hvaluation
    have hmin : min exponent
        (padicValNat p system.2[chosenRow].1[chosenColumn]) = 0 := by
      simpa [truncatedPVal, hnonzero] using hvaluation
    exact (Nat.min_eq_zero_iff.mp hmin).resolve_left
      (Nat.ne_of_gt hexponent)
  have hnondvd : ¬ p ∣
      system.2[chosenRow].1[chosenColumn] := by
    rcases (Nat.multiplicity_eq_zero_iff (p := p)
      (n := system.2[chosenRow].1[chosenColumn])).mp
        (by rw [← Nat.padicValNat_def]; exact hpadic) with
      hone | hzero' | hnot
    · exact False.elim (hp.ne_one hone)
    · exact False.elim (hnonzero hzero')
    · exact hnot
  have hresidue : IsUnit
      ((system.2[chosenRow].1[chosenColumn] : ℕ) :
        ZMod (p ^ exponent)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hexponent).2
      hnondvd
  exact ⟨chosenRow, hchosenRow, chosenColumn,
    hchosenColumn, hposition, hrowActive',
    hcolumnActive', hresidue⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
