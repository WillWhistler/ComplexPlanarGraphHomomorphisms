module

public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Problem.NativeSource.NativeSourceUnitSign
public import SymPlGH.Problem.Native.NativeBankCarrier

/-!
# The original source path of a mirrored field

The swapped powered table is the transpose of the same original
power. Its crossing is the adjoint of the original crossing at
the opposite unit, so mirror minus one is original one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

variable {period phasePeriod : ℕ} (divides : phasePeriod ∣ period)

/-- A source unit and its negation sum to zero modulo the period. -/
theorem NativeSourceUnit.negate_modEq (a : NativeSourceUnit period phasePeriod) :
    (a.negate divides).val.val + a.val.val ≡ 0 [MOD period] := by
  unfold Nat.ModEq
  change (((period-a.val.val) % period + a.val.val) % period) = 0 % period
  rw [Nat.mod_add_mod,Nat.sub_add_cancel a.val.isLt.le,Nat.mod_self,Nat.zero_mod]

/-- Negating a source unit twice gives it back. -/
@[simp] theorem NativeSourceUnit.negate_negate (a : NativeSourceUnit period phasePeriod) :
    (a.negate divides).negate divides = a := by
  have left := (a.negate divides).negate_modEq divides
  have right := a.negate_modEq divides
  have both := left.trans (right.symm)
  have same : ((a.negate divides).negate divides).val.val ≡ a.val.val [MOD period] := by
    refine Nat.ModEq.add_right_cancel' (a.negate divides).val.val ?_
    rwa [Nat.add_comm a.val.val]
  change ((a.negate divides).negate divides).val.val % period = a.val.val % period at same
  rw [Nat.mod_eq_of_lt ((a.negate divides).negate divides).val.isLt,Nat.mod_eq_of_lt a.val.isLt] at same
  exact Subtype.ext (Fin.ext same)

end SymPlGH.TwoSorted.FieldReaderCycle

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "read" => D.presentation.field.complexEmbedding

/-- Exchanging the frame keeps every powered coefficient on its original pair. -/
theorem leftPowerSourceMatrix_transposed (a : ℕ) :
    leftPowerSourceMatrix (P := D.transpose.presentation) read a =
      (leftPowerSourceMatrix (P := D.presentation) read a)ᵀ := by
  ext i j
  change read (D.transpose.presentation.block i j ^ a) = read (D.presentation.block j i ^ a)
  exact congrArg (fun z : D.presentation.field.K => read (z^a)) (D.transpose_block i j)

/-- The mirrored right packet sees the genuine adjoint of the
original global source crossing at the opposite exponent. -/
theorem originalSourceCrossing_of_mirror
    (divides : phasePeriod ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (a : NativeSourceUnit period phasePeriod) :
    (checkerboardSourceCrossing (leftPowerSourceMatrix (P := D.transpose.presentation) read a.val.val))ᴴ =
      checkerboardSourceCrossing (leftPowerSourceMatrix (P := D.presentation) read (a.negate divides).val.val) := by
  have adjoint :
      (leftPowerSourceMatrix (P := D.transpose.presentation) read a.val.val)ᴴ =
      leftPowerSourceMatrix (P := D.presentation) read (a.negate divides).val.val := by
    rw [D.leftPowerSourceMatrix_transposed,
      NativeSourceUnit.negate_matrix (P := D.presentation) (embed := read) divides torsion hadamard]
    ext i j
    rfl
  rw [← checkerboardSourceCrossing_conjTranspose,adjoint]

end SymPlGH.TwoSorted.FramedProductData
