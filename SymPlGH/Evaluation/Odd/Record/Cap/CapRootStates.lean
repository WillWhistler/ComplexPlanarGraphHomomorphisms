module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSupportFamily
public import SymPlGH.Evaluation.Odd.Overlap.Programs.BlockGram

/-!
# The reduced operators of the cap order at the root

See Section 15. The states of the cap
order start at the root `h` (Lemma 15.23), and the reduced
operator of Lemma 15.23 is the closing of `t L_h t*` on the two sides, `t` the state as a bimodule map
from the unit. Since `L_h = Σ_s |h e_s⟩⟨h e_s|` for the self-adjoint central idempotent `h` and the
orthonormal coordinates `e_s` of `R`, this closing is the sum over `s` of the reduced operators of the
passed states of the spine started at `h e_s` (`rootStart s`, the column `s` of `L_h`):

* `capTreeSupportH`: `Σ_0`, some state of the read tree started at a column of `L_h` is nonzero;
* `capPassH`: the `j`-th cap test, some state after the `j`-th cap is nonzero;
* `capMH`: the sum of the reduced operators of the states before the `j`-th cap;
* `capK0H`: the kernel of the passed states on doubled tuples, summed over pairs of columns.

The fields (a) of `supportWitness_of_capOrder` hold for them (`isGram_capMH`, `capMH_ne_zero_iff`,
`capPassH_iff_trace`, `capPassH_congr`), and the kernel `Tr(M_a M_b)` is `capK0H` on the window of the
cap node (`trace_capMH_mul`), each from the facts of a single start vector summed over the columns: a sum
of Gram matrices vanishes only when every summand does, and the traces against the positive matrix of the
cap test are nonnegative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

/-! ### Sums of positive matrices -/

/-- The trace of a Gram matrix is nonnegative. -/
theorem trace_nonneg_of_isGram {n : Type} [Fintype n] {M : Matrix n n ℂ} (h : IsGram M) : 0 ≤ M.trace := by
  obtain ⟨k, X, rfl⟩ := h
  exact trace_conjTranspose_mul_self_nonneg' X

/-- A sum of Gram matrices vanishes iff each summand does. -/
theorem sum_isGram_eq_zero_iff {ι n : Type} [Fintype ι] [Fintype n] (M : ι → Matrix n n ℂ)
    (h : ∀ i, IsGram (M i)) : ∑ i, M i = 0 ↔ ∀ i, M i = 0 := by
  constructor
  · intro hs i
    have htr : ∑ i, (M i).trace = 0 := by rw [← Matrix.trace_sum, hs, Matrix.trace_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => trace_nonneg_of_isGram (h i)).mp htr i
      (Finset.mem_univ i)
    exact (trace_eq_zero_iff_of_isGram (h i)).mp this
  · intro hs
    simp [hs]

/-- A sum of Gram matrices is nonzero iff some summand is. -/
theorem sum_isGram_ne_zero_iff {ι n : Type} [Fintype ι] [Fintype n] (M : ι → Matrix n n ℂ)
    (h : ∀ i, IsGram (M i)) : ∑ i, M i ≠ 0 ↔ ∃ i, M i ≠ 0 := by
  rw [Ne, sum_isGram_eq_zero_iff M h, not_forall]

/-- A sum of nonnegative numbers is nonzero iff some summand is. -/
theorem sum_nonneg_ne_zero_iff {ι : Type} [Fintype ι] (c : ι → ℂ) (h : ∀ i, 0 ≤ c i) :
    ∑ i, c i ≠ 0 ↔ ∃ i, c i ≠ 0 := by
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i]
  simp

/-- The trace of a Gram matrix against a matrix of the form `Yᴴ Y` is nonnegative. -/
theorem trace_mul_nonneg_of_conjTranspose {n m : Type} [Fintype n] [Fintype m] {A : Matrix n n ℂ}
    (hA : IsGram A) (Y : Matrix m n ℂ) : 0 ≤ (A * (Yᴴ * Y)).trace := by
  obtain ⟨k, X, rfl⟩ := hA
  have e : (Xᴴ * X * (Yᴴ * Y)).trace = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc (Xᴴ * X * (Yᴴ * Y)).trace = (Y * (Xᴴ * X * Yᴴ)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (Y * Xᴴ * (X * Yᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [e]
  exact trace_conjTranspose_mul_self_nonneg' _

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- A cap test that passes starts from a nonzero state. -/
theorem spineNZ_of_spinePass : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    R.spinePass laws c ℓ x j → R.spineNZ laws c ℓ x j
  | _, _, .comp m rest, ℓ, x, 0, h => R.spineNext_ne_zero laws m rest ℓ x h
  | _, _, .comp _ rest, ℓ, x, j + 1, h => spineNZ_of_spinePass rest ℓ.2.2 _ j h
  | _, _, .coupon _, _, _, _, h => by simp [spinePass] at h
  | _, _, .id _, _, _, _, h => by simp [spinePass] at h
  | _, _, .read _, _, _, _, h => by simp [spinePass] at h
  | _, _, .tensor _ _, _, _, _, h => by simp [spinePass] at h

/-- **The column `s` of `L_h`**: the start vector `h e_s` of the spine. -/
def rootStart (s : R.Reg) : R.Reg × WordIdx R.letterDim [] → L.K := fun q => R.leftMul R.root q.1 s

section Tuples

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

end Tuples

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
