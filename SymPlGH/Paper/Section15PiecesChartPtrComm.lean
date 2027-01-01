module

public import SymPlGH.Paper.Section15PiecesChartGramCore
public import SymPlGH.Paper.Section15PiecesChartActHom
public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# Taking a partial trace through successive passages

Multiplying by the adjoint block of the second passage isolates the
corresponding block of the first passage. Cyclicity on the traced wire
uses the two orders of the orthogonality identities on opposite sides.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

private theorem chart_ptr_cycle {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (A : Matrix Y Y ℂ) (W : Matrix (X × Y) (X × Y) ℂ) :
    ptrR (((1 : Matrix X X ℂ) ⊗ₖ A) * W) = ptrR (W * ((1 : Matrix X X ℂ) ⊗ₖ A)) := by
  ext i j
  simp only [ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem chart_ptr_contract {X Y Z : Type} [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (A : Z → Matrix X X ℂ) (W : Z → Z → Matrix Y Y ℂ) (a : Z)
    (h : ∀ r, ∑ p, W p r = if a = r then 1 else 0) :
    ∑ p, ∑ r, A r ⊗ₖ W p r = A a ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [Finset.sum_comm]
  simp only [← Codes.kronecker_sum_place, h]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr), Matrix.kronecker_zero]
  · simp

/-- If an operator commutes with all the blocks of the successive
passage, tracing out the second wire leaves an operator commuting with
all the blocks of the first passage. -/
theorem chart_ptr_comm {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]
    (K : Matrix (X × Z) (Z × X) ℂ) (V : Matrix (Y × Z) (Z × Y) ℂ)
    (T : Matrix (X × Y) (X × Y) ℂ)
    (hu : ∀ a r, ∑ p, (passageBlock V p a)ᴴ * passageBlock V p r = if a = r then 1 else 0)
    (hb : ∀ a r, ∑ p, passageBlock V p r * (passageBlock V p a)ᴴ = if a = r then 1 else 0)
    (hm : ∀ p q, passageBlock (successiveCarrierPassage K V) p q * T =
      T * passageBlock (successiveCarrierPassage K V) p q) (a q : Z) :
    passageBlock K a q * Codes.ptrR T = Codes.ptrR T * passageBlock K a q := by
  let A := fun p => (1 : Matrix X X ℂ) ⊗ₖ (passageBlock V p a)ᴴ
  let B := fun p => passageBlock (successiveCarrierPassage K V) p q
  have hl : ∑ p, A p * B p = passageBlock K a q ⊗ₖ (1 : Matrix Y Y ℂ) := by
    simp only [A, B, passageBlock_successiveCarrierPassage, Matrix.mul_sum,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact chart_ptr_contract (fun r => passageBlock K r q)
      (fun p r => (passageBlock V p a)ᴴ * passageBlock V p r) a (hu a)
  have hr : ∑ p, B p * A p = passageBlock K a q ⊗ₖ (1 : Matrix Y Y ℂ) := by
    simp only [A, B, passageBlock_successiveCarrierPassage, Matrix.sum_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact chart_ptr_contract (fun r => passageBlock K r q)
      (fun p r => passageBlock V p r * (passageBlock V p a)ᴴ) a (hb a)
  change passageBlock K a q * ptrR T = ptrR T * passageBlock K a q
  rw [← ptrR_kron_one_mul, ← ptrR_mul_kron_one]
  conv_lhs => rw [← hl, Matrix.sum_mul, ptrR_sum]
  conv_rhs => rw [← hr, Matrix.mul_sum, ptrR_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_assoc, show B p * T = T * B p from hm p q,
    ← Matrix.mul_assoc T, chart_ptr_cycle]

end SymPlGH.Paper.Section15Steps
