module

public import SymPlGH.Problem.Actual.ActualSecondStarReadout
public import SymPlGH.Problem.SecondStarReadoutValue

/-!
# The native odd prime-power character table

The original residue language contains the unmarked second star
readout. Finite binary rays therefore force the dephased block
to be a full character table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {q p k : ℕ} [Fact p.Prime] {P : Presentation q q}

/-- At compatible degree periods, finite binary raw type of the
native palette forces the dephased odd prime-power Hadamard block
to be an odd-order abelian character table. -/
theorem exists_oddPrimePowerCharacterTable_of_native_finite_rays
    (R : ResiduePalette P) (oddPrime : Odd p)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1)) (rightPeriod : R.rightOrder ∣ p ^ (k + 1))
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (entry : ∀ i j, embed (P.block i j) = H i j) (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∃ (A : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ A) (column : Fin q ≃ (A →* ℂˣ)),
      Odd q ∧ ∀ i j, H i j = (column j (row i) : ℂ) := by
  have pTwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  have pPositive : 0 < p := (Fact.out : p.Prime).pos
  have powerOne : 1 ≤ p ^ k := pow_pos pPositive _
  have large : 2 ≤ p ^ (k + 1) := by
    rw [pow_succ]
    exact pTwo.trans (by simpa only [one_mul] using Nat.mul_le_mul_right p powerOne)
  have scaleLive : (q : ℂ) ^ 8 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr i₀.isLt.pos.ne')
  let Y := SecondStarReadout.residueGadget R (p ^ (k + 1)) large leftPeriod rightPeriod
  exact exists_oddPrimePowerCharacterTable_of_actualSecondStarReadout oddPrime leftPeriod rightPeriod
    embed hadamard entry torsion i₀ j₀ firstRow firstColumn Y (fun _ => rfl) (fun _ => rfl)
    ((q : ℂ) ^ 8) scaleLive
    (SecondStarReadout.embed_tensor_eq_secondStarReadout R embed H entry _ large leftPeriod rightPeriod torsion) finite

end SymPlGH.TwoSorted
