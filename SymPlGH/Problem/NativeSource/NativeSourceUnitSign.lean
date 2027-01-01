module

public import SymPlGH.Problem.Native.NativePoweredSourcePath

/-!
# The signed unit labels of the original source menu

Negating a unit label modulo the original period keeps it a unit.
The resulting source matrix is exactly the entrywise conjugate of
the original one, in the same left and right numbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

theorem negateVal_add_mod (a : Fin period) :
    ((period - a.val) % period + a.val) % period = 0 := by
  rw [Nat.mod_add_mod, Nat.sub_add_cancel a.isLt.le, Nat.mod_self]

/-- The original period representative of the negated source. -/
def NativeSourceUnit.negate (divides : phasePeriod ∣ period) (a : NativeSourceUnit period phasePeriod) :
    NativeSourceUnit period phasePeriod := by
  let n := (period - a.val.val) % period
  have periodPositive : 0 < period := Nat.zero_le a.val.val |>.trans_lt a.val.isLt
  have sum : n + a.val.val ≡ 0 [MOD period] := (negateVal_add_mod a.val).trans (Nat.zero_mod _).symm
  have phase : ((n + a.val.val : ℕ) : ZMod phasePeriod) = (0 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (sum.of_dvd divides)
  rw [Nat.cast_add, Nat.cast_zero] at phase
  refine ⟨⟨n,Nat.mod_lt _ periodPositive⟩,(ZMod.isUnit_iff_coprime n phasePeriod).1 ?_⟩
  rw [eq_neg_of_add_eq_zero_left phase]
  exact ((ZMod.isUnit_iff_coprime _ _).2 a.property).neg

/-- The marked negated exponent uses the genuine elementwise
conjugate source matrix. -/
theorem NativeSourceUnit.negate_matrix (divides : phasePeriod ∣ period)
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (hadamard : (Matrix.of fun i j => embed (P.block i j)).IsHadamard)
    (a : NativeSourceUnit period phasePeriod) :
    leftPowerSourceMatrix embed (a.negate divides).val.val =
      (leftPowerSourceMatrix embed a.val.val).map (starRingEnd ℂ) := by
  ext i j
  let z := embed (P.block i j)
  have roots : z ^ period = 1 := by
    change embed (P.block i j) ^ period = 1
    rw [← map_pow, torsion, map_one]
  have unit : star z * z = 1 := Unitary.star_mul_self_of_mem (hadamard.apply_mem i j)
  have live : z ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at unit
    exact zero_ne_one unit
  change embed (P.block i j ^ (a.negate divides).val.val) = star (embed (P.block i j ^ a.val.val))
  simp only [map_pow]
  change z ^ (a.negate divides).val.val = star (z ^ a.val.val)
  apply mul_right_cancel₀ (pow_ne_zero a.val.val live)
  rw [← pow_add, pow_eq_pow_mod _ roots,
    show ((a.negate divides).val.val + a.val.val) % period = 0 from negateVal_add_mod a.val,
    pow_zero,star_pow,← mul_pow,unit,one_pow]

end SymPlGH.TwoSorted.FieldReaderCycle
