module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticPivot
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerGramSourceSymmetry
public import SymPlGH.Core.Finite.FinitePrimaryMaxOrderPairing

/-!
# A paid pivot from a witnessed homogeneous unit Gram entry

The mixed-order primary source proves a unit cross pairing in the
maximal-order layer. This file turns that entry into a successful
physical minimum-valuation selector and then a cyclic-or-pair tag.
It requires no determinant premise for a full common-modulus matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core

/-- Any physically present unit entry in a canonical homogeneous
square makes the paid raw minimum-valuation selector return a unit
entry. The witness is used only in the soundness proof. -/
theorem primePowerRawGramSelectProgram_unitPivot_of_entry
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (row column : ℕ)
    (hrow : row < rows.length)
    (hcolumn : column < rows[row].length)
    (hunit : IsUnit
      ((rows[row][column] : ℕ) : ZMod (p ^ a))) :
    ∃ (first : ℕ) (hfirst : first < rows.length)
      (second : ℕ)
      (hsecond : second < rows[first].length),
      ((primePowerRawGramSelectProgram p a).run
        rows).2 =
          (first, (second, rows[first][second])) ∧
      IsUnit ((rows[first][second] : ℕ) :
        ZMod (p ^ a)) := by
  let system := rawPrimePowerGramDenseSystem rows
  have hvalid : DenseSystemValid (p ^ a) system :=
    rawPrimePowerGramDenseSystem_valid
      p a width hp ha rows hrows
  have hrowSystem : row < system.2.length := by
    simpa [system, rawPrimePowerGramDenseSystem]
      using hrow
  have hcolumnSystem :
      column < system.2[row].1.length := by
    simpa [system, rawPrimePowerGramDenseSystem]
      using hcolumn
  have hnondvd : ¬ p ∣ rows[row][column] :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).1
      hunit
  have hnonzero : rows[row][column] ≠ 0 := by
    intro hzero
    exact hnondvd (hzero ▸ dvd_zero p)
  have hpadic :
      padicValNat p rows[row][column] = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hnondvd
  have hunitValuation :
      truncatedPVal p a
        system.2[row].1[column] = 0 := by
    simp [system, rawPrimePowerGramDenseSystem,
      truncatedPVal, hnonzero, hpadic]
  obtain ⟨first, hfirst, second, hsecond,
      hposition, -, -, hchosenUnit⟩ :=
    denseGramSelect_unitPivot
      p a 0 system hp ha hvalid
      row column hrowSystem hcolumnSystem
      (Nat.zero_le _) (Nat.zero_le _)
      hunitValuation
  refine ⟨first, ?_, second, ?_, ?_, ?_⟩
  · simpa [system, rawPrimePowerGramDenseSystem]
      using hfirst
  · simpa [system, rawPrimePowerGramDenseSystem]
      using hsecond
  · simpa [system, rawPrimePowerGramDenseSystem,
      primePowerRawGramSelectProgram_run]
      using hposition
  · simpa [system, rawPrimePowerGramDenseSystem]
      using hchosenUnit

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
