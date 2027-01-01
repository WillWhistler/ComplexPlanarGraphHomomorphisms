module

public import SymPlGH.Core.SquareTraceContraction
public import SymPlGH.Core.MixedProbeCopyNaturality
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The support array of a passage and its diagonal square

The original column sums make each block a contraction. The
column sums of the squared blocks force equality in the norm bound
for every block. The Gram projections resolve both cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix ComplexOrder

variable {X D : Type} [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]

/-- Assemble the original carrier blocks with the Gram projection
at each entry, keeping the input and output indices in order. -/
def carrierSupportPassage (B : X → X → Matrix D D ℂ) : Matrix (D × X) (X × D) ℂ :=
  Matrix.of fun y x => ((B y.2 x.1)ᴴ * B y.2 x.1) y.1 x.2

omit [Fintype X] [DecidableEq X] [DecidableEq D] in
/-- The block of the support passage at `(a, b)` is `B(a, b)* B(a, b)`. -/
@[simp] theorem carrierSupportPassage_block (B : X → X → Matrix D D ℂ) (a b : X) :
    passageBlock (carrierSupportPassage B) a b = (B a b)ᴴ * B a b := rfl

/-- The column sums of a unitary passage and its diagonal square,
with the original row sums, give a magic array of support
projections on the carrier blocks. -/
theorem carrierSupportPassage_of_square (B : X → X → Matrix D D ℂ)
    (column : ∀ b, ∑ a, (B a b)ᴴ * B a b = 1)
    (row : ∀ a, ∑ b, B a b * (B a b)ᴴ = 1)
    (squareColumn : ∀ b, ∑ a, (B a b * B a b)ᴴ * (B a b * B a b) = 1) :
    (∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage B) := by
  let P (a b : X) := (B a b)ᴴ * B a b
  let Q (a b : X) := (B a b * B a b)ᴴ * (B a b * B a b)
  have contraction (a b : X) : (1 - P a b).PosSemidef := by
    have separate := Finset.sum_erase_add Finset.univ (fun x => P x b) (Finset.mem_univ a)
    have full : ∑ x, P x b = 1 := column b
    rw [full] at separate
    rw [← separate,add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ (fun x _ => Matrix.posSemidef_conjTranspose_mul_self (B x b))
  have lostNonnegative (a b : X) : 0 ≤ (P a b).trace - (Q a b).trace :=
    sub_nonneg.mpr (squareGram_trace_le (B a b) (contraction a b))
  have totalLoss (b : X) : (∑ a, ((P a b).trace - (Q a b).trace)) = 0 := by
    have pTotal : ∑ a, P a b = 1 := column b
    have qTotal : ∑ a, Q a b = 1 := squareColumn b
    rw [Finset.sum_sub_distrib,← Matrix.trace_sum,← Matrix.trace_sum,pTotal,qTotal,sub_self]
  have blockLaws (a b : X) : P a b = B a b * (B a b)ᴴ ∧ IsIdempotentElem (P a b) := by
    have lost := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => lostNonnegative i b)).mp
      (totalLoss b) a (Finset.mem_univ a)
    exact sameGram_projection_of_squareTrace (B a b) (contraction a b) (sub_eq_zero.mp lost).symm
  have rowSupport (a : X) : (∑ b, P a b) = 1 := by
    calc
      _ = ∑ b, B a b * (B a b)ᴴ := Finset.sum_congr rfl (fun b _ => (blockLaws a b).1)
      _ = _ := row a
  have hermitian (a b : X) : (P a b).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self (B a b)).isHermitian
  refine ⟨fun a b => (blockLaws a b).1,⟨?_,?_,?_,?_,?_⟩⟩
  · intro a b
    exact hermitian a b
  · intro a b c
    exact product_eq_of_projection_sum (P a) (hermitian a) (fun x => (blockLaws a x).2) (rowSupport a) b c
  · intro b a c
    exact product_eq_of_projection_sum (fun x => P x b) (fun x => hermitian x b)
      (fun x => (blockLaws x b).2) (column b) a c
  · exact rowSupport
  · exact column

end SymPlGH.CopyPartition
