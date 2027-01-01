module

public import SymPlGH.Problem.Native.NativeTwinQuotientRays
public import SymPlGH.Problem.Native.NativeOddPrimePowerCharacterTable
public import SymPlGH.Problem.HadamardBlowupRows
public import Mathlib.GroupTheory.PGroup

/-!
# Odd primary quotients of native palettes

An exponent divisible by the complementary period removes its
contribution. The primary quotient keeps the full native degree
condition, so its finite binary rays force a character table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

private theorem primary_card_of_characterTable {p k q : ℕ} [Fact p.Prime]
    {H : Matrix (Fin q) (Fin q) ℂ} (hadamard : H.IsHadamard)
    (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (A : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ A) (column : Fin q ≃ (A →* ℂˣ))
    (read : ∀ i j, H i j = (column j (row i) : ℂ)) : ∃ a, q = p ^ a := by
  let _ : Finite A := Finite.of_equiv (Fin q) row
  have group : IsPGroup p A := by
    intro x
    refine ⟨k + 1, ?_⟩
    let i := row.symm (x ^ (p ^ (k + 1)))
    let j := row.symm 1
    have equal (t : Fin q) : H i t = H j t := by
      rw [read, read, show row i = x ^ (p ^ (k + 1)) from row.apply_symm_apply _,
        show row j = 1 from row.apply_symm_apply _, map_pow, map_one, Units.val_pow_eq_pow_val,
        Units.val_one]
      simpa only [read, row.apply_symm_apply] using torsion (row.symm x) t
    have ij : i = j := by
      by_contra distinct
      have same : complexRowPairing H i j = complexRowPairing H j j := by
        unfold complexRowPairing
        exact Finset.sum_congr rfl (fun t _ => by rw [equal t])
      rw [complexRowPairing_hadamard _ hadamard, complexRowPairing_hadamard _ hadamard,
        ite_eq_right distinct, ite_eq_left rfl] at same
      exact Nat.cast_ne_zero.mpr j.isLt.pos.ne' same.symm
    simpa only [i, j, row.symm.injective.eq_iff] using ij
  obtain ⟨a, order⟩ := IsPGroup.iff_card.mp group
  exact ⟨a, (Nat.card_fin q).symm.trans ((Nat.card_congr row).trans order)⟩

variable {l r q p k : ℕ} [Fact p.Prime]

/-- An exact field-free reading of the powered block transmits the
finite raw frame to the corresponding odd primary core. -/
theorem exists_characterTable_of_native_primaryQuotient
    (P : Presentation l r) (R : ResiduePalette P)
    (D : TwinPhaseCompletionData P.field l r q q)
    (exponent other : ℕ) (multiple : other ∣ exponent) (period : D.period = p ^ (k + 1))
    (leftPeriod : R.leftOrder ∣ D.period * other) (rightPeriod : R.rightOrder ∣ D.period * other)
    (powered : ∀ x y, P.block x y ^ exponent = D.originalPresentation.block x y)
    (root : ∀ x y, P.block x y ^ (D.period * other) = 1)
    (leftCount rightCount : ℕ) (leftPositive : 0 < leftCount) (rightPositive : 0 < rightCount)
    (leftSizes : ∀ x, Nat.card {a // D.leftClass a = x} = leftCount)
    (rightSizes : ∀ y, Nat.card {b // D.rightClass b = y} = rightCount)
    (oddPrime : Odd p) (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (entry : ∀ i j, embed (D.core i j) = H i j)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∃ (A : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ A) (column : Fin q ≃ (A →* ℂˣ)),
      Odd q ∧ (∃ a, q = p ^ a) ∧ ∀ i j, H i j = (column j (row i) : ℂ) := by
  have tables : (fun x y => P.block x y ^ exponent) = D.originalPresentation.block :=
    funext (fun x => funext (powered x))
  have finitePowered := ResidueBoundaryGadget.unmarkedPower_rays_finite R exponent D.period D.period_pos
    (leftPeriod.trans (Nat.mul_dvd_mul_left _ multiple))
    (rightPeriod.trans (Nat.mul_dvd_mul_left _ multiple)) finite
  revert finitePowered
  rw [tables]
  intro finitePowered
  let Rpowered := unmarkedResiduePalette P.field D.originalPresentation.block
    D.period D.period D.period_pos D.period_pos
  have finiteQuotient := D.unmarkedQuotient_rays_finite Rpowered (dvd_refl _) (dvd_refl _)
    leftCount rightCount leftPositive rightPositive leftSizes rightSizes finitePowered
  have torsion (i j : Fin q) : H i j ^ (p ^ (k + 1)) = 1 := by
    have LeftLive : 0 < Nat.card {a // D.leftClass a = i} := by simpa only [leftSizes] using leftPositive
    have RightLive : 0 < Nat.card {b // D.rightClass b = j} := by simpa only [rightSizes] using rightPositive
    obtain ⟨a⟩ := (Nat.card_pos_iff.mp LeftLive).1
    obtain ⟨b⟩ := (Nat.card_pos_iff.mp RightLive).1
    have eDiv : D.period * other ∣ exponent * D.period := by
      rw [mul_comm exponent]
      exact Nat.mul_dvd_mul_left _ multiple
    have corePeriod : (D.core i j) ^ D.period = 1 := by
      have value : (P.block a.val b.val ^ exponent) ^ D.period = 1 := by
        obtain ⟨n, exp⟩ := eDiv
        rw [← pow_mul, exp, pow_mul, root, one_pow]
      rw [powered] at value
      change (D.leftPhase a.val * D.core (D.leftClass a.val) (D.rightClass b.val) *
        D.rightPhase b.val) ^ D.period = 1 at value
      simpa only [mul_pow, D.leftPhase_pow, D.rightPhase_pow, one_mul, mul_one, a.property, b.property]
        using value
    rw [← period, ← entry, ← map_pow, corePeriod, map_one]
  obtain ⟨A, row, column, odd, table⟩ := exists_oddPrimePowerCharacterTable_of_native_finite_rays
    D.unmarkedQuotientPalette oddPrime (by rw [← period]; exact Nat.dvd_refl D.period)
    (by rw [← period]; exact Nat.dvd_refl D.period) embed H hadamard entry torsion
    i₀ j₀ firstRow firstColumn finiteQuotient
  exact ⟨A, row, column, odd, primary_card_of_characterTable hadamard torsion A row column table, table⟩

end SymPlGH.TwoSorted
