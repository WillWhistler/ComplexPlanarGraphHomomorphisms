module

public import SymPlGH.Problem.Native.NativePoweredHadamardChart
public import SymPlGH.Problem.Native.NativeOddPrimaryQuotient

/-!
# Native primary readings from powered Hadamard blow-ups

The two shore charts determine the exact quotient and its interior
weights. The native finite-ray theorem then certifies the primary
character reading of the entire powered interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {q p k : ℕ} [Fact p.Prime]

/-- The two orientations of the powered Hadamard blow-up suffice
for an exact gauged primary character reading in the physical colours. -/
theorem exists_characterReading_of_native_primaryBlowups
    (P : Presentation q q) (R : ResiduePalette P) (positive : 0 < q)
    (exponent other : ℕ) (multiple : other ∣ exponent)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1) * other)
    (rightPeriod : R.rightOrder ∣ p ^ (k + 1) * other)
    (root : ∀ i j, P.block i j ^ (p ^ (k + 1) * other) = 1)
    (oddPrime : Odd p) (embed : P.field.K →+* ℂ)
    (B : HadamardBlowup (fun i j => embed (P.block i j ^ exponent)))
    (C : HadamardBlowup (fun i j => embed (P.block j i ^ exponent)))
    (rowOnto : Function.Surjective B.rowClass) (transposeRowOnto : Function.Surjective C.rowClass)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∃ (A : Subgroup (Fin B.order → ℂˣ)) (row : Fin B.order ≃ A)
      (column : Fin B.order ≃ (A →* ℂˣ)) (left right : Fin q → ℂˣ),
      (∃ a, Nat.card A = p ^ a) ∧ ∀ i j, embed (P.block i j ^ exponent) =
        (left i : ℂ) * (column (B.columnClass j) (row (B.rowClass i)) : ℂ) * (right j : ℂ) := by
  have periodPos : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos _
  have torsion (i j : Fin q) : (P.block i j ^ exponent) ^ (p ^ (k + 1)) = 1 := by
    have div : p ^ (k + 1) * other ∣ exponent * p ^ (k + 1) := by
      rw [mul_comm exponent]
      exact Nat.mul_dvd_mul_left _ multiple
    obtain ⟨n, hn⟩ := div
    rw [← pow_mul, hn, pow_mul, root, one_pow]
  obtain ⟨D, i₀, j₀, period, rows, columns, table, hadamard, firstRow, firstColumn⟩ :=
    exists_exactPoweredChart_of_hadamardBlowup P.field (fun i j => P.block i j ^ exponent)
      positive periodPos torsion embed B rowOnto
  have leftSizes (i : Fin B.order) : Nat.card {x // D.leftClass x = i} = C.columnMultiplicity := by
    rw [rows]
    exact B.rowCard_eq_transposeColumnMultiplicity C rowOnto transposeRowOnto i
  have rightSizes (j : Fin B.order) : Nat.card {x // D.rightClass x = j} = B.columnMultiplicity := by
    rw [columns]
    exact B.columnCard j
  let H := Matrix.of (fun i j => embed (D.core i j))
  obtain ⟨A, row, column, _, size, read⟩ := exists_characterTable_of_native_primaryQuotient P R D
    exponent other multiple period (by rw [period]; exact leftPeriod) (by rw [period]; exact rightPeriod)
    table (by rw [period]; exact root)
    C.columnMultiplicity B.columnMultiplicity (C.columnMultiplicity_pos positive)
    (B.columnMultiplicity_pos positive) leftSizes rightSizes oddPrime embed H hadamard
    (fun _ _ => rfl) i₀ j₀ firstRow firstColumn finite
  have nonzero (x : P.field.K) (pow : x ^ D.period = 1) : embed x ≠ 0 := by
    rw [map_ne_zero]
    intro zero
    exact zero_ne_one (by simpa only [zero, zero_pow D.period_pos.ne'] using pow)
  let left i := Units.mk0 (embed (D.leftPhase i)) (nonzero _ (D.leftPhase_pow i))
  let right j := Units.mk0 (embed (D.rightPhase j)) (nonzero _ (D.rightPhase_pow j))
  refine ⟨A, row, column, left, right, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := size
    exact ⟨a, (Nat.card_congr row).symm.trans ((Nat.card_fin B.order).trans ha)⟩
  · intro i j
    rw [table i j]
    change embed (D.leftPhase i * D.core (D.leftClass i) (D.rightClass j) * D.rightPhase j) = _
    simp only [map_mul, rows, columns, left, right, Units.val_mk0]
    rw [← read]
    rfl

end SymPlGH.TwoSorted
