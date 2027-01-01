module

public import SymPlGH.Problem.Odd.OddPrimePowerCharacterTable
public import SymPlGH.Problem.SecondStarReadoutPositive
public import SymPlGH.Problem.ResidueParallelPowerRays
public import SymPlGH.Problem.Binary.BinaryLeftOpenPowers

/-!
# The second star readout in the residue language

One actual unmarked left binary with the exact second-readout
table supplies the flat-cube cover at finite binary raw type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {P : Presentation q q} {R : ResiduePalette P}

/-- A supplied physical second readout forces its own off-diagonal
entries to vanish when the binary residue rays are finite. -/
theorem secondStarReadout_diagonal_of_actual_finite_rays
    (hadamard : H.IsHadamard) (embed : P.field.K →+* ℂ)
    (G : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (leftEmpty : ∀ v, G.input.leftMarks v = []) (rightEmpty : ∀ v, G.input.rightMarks v = [])
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (read : ∀ a b, embed (G.tensor (fun i => Sum.inl ((![a, b] : Fin 2 → Fin q) i))) =
      scale * secondStarReadout H a b)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∀ c d, c ≠ d → secondStarReadout H c d = 0 := by
  let pin (a b : Fin q) (i : Fin 2) : Fin q ⊕ Fin q := .inl ((![a, b] : Fin 2 → Fin q) i)
  have live (a b : Fin q) (nonzero : secondStarReadout H a b ≠ 0) : G.tensor (pin a b) ≠ 0 := by
    intro zero
    have value := read a b
    change embed (G.tensor (pin a b)) = _ at value
    rw [zero, map_zero] at value
    exact mul_ne_zero scaleLive nonzero value.symm
  apply secondStarReadout_diagonal_of_equal_nonzero_moduli H hadamard
  intro a b c d entry₁ entry₂
  have equal := G.equal_nonzero_moduli_of_finite_power_rays embed finite
    (G.exists_tensor_power_of_unmarked_left leftEmpty rightEmpty) (live a b entry₁) (live c d entry₂)
  change ‖embed (G.tensor (pin a b))‖ = ‖embed (G.tensor (pin c d))‖ at equal
  simp only [pin, read, norm_mul] at equal
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr scaleLive) equal

/-- An actual second-readout gadget and finite binary residue rays
give the full odd prime-power character-table conclusion. -/
theorem exists_oddPrimePowerCharacterTable_of_actualSecondStarReadout {p k : ℕ} [Fact p.Prime]
    (oddPrime : Odd p)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1)) (rightPeriod : R.rightOrder ∣ p ^ (k + 1))
    (embed : P.field.K →+* ℂ) (hadamard : H.IsHadamard)
    (entry : ∀ i j, embed (P.block i j) = H i j) (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (G : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (leftEmpty : ∀ v, G.input.leftMarks v = []) (rightEmpty : ∀ v, G.input.rightMarks v = [])
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (read : ∀ a b, embed (G.tensor (fun i => Sum.inl ((![a, b] : Fin 2 → Fin q) i))) =
      scale * secondStarReadout H a b)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∃ (A : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ A) (column : Fin q ≃ (A →* ℂˣ)),
      Odd q ∧ ∀ i j, H i j = (column j (row i) : ℂ) := by
  have diagonal := secondStarReadout_diagonal_of_actual_finite_rays hadamard embed G leftEmpty rightEmpty
    scale scaleLive read finite
  have inter := starIntertwining_of_diagonal_secondStarReadout H hadamard diagonal
  have cover := StarIntertwining.covers_of_intertwining inter hadamard (p ^ (k + 1)) oddPrime.pow torsion
  exact exists_oddPrimePowerCharacterTable_of_finite_rays R oddPrime leftPeriod rightPeriod embed H hadamard
    entry torsion i₀ j₀ firstRow firstColumn cover finite

end SymPlGH.TwoSorted
