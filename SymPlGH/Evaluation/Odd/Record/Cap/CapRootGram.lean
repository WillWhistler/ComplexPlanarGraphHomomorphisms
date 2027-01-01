module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootNorms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The squared norm at the root as the trace of a Gram operator

See Section 15. The state of the spine before its `j`-th layer is linear in the start
vector: it is a fixed matrix, the product of the values at the unit of the layers passed, each gated by the
label condition of its node (`spineMat`, `spineState_eq_mulVec`). So the sum over the columns `h e_s` of
`L_h` of the squared norms of the states is the trace of the Gram operator `(T L_h)† (T L_h)`
(`sum_normSqL_rootStart`), `T` the matrix of the spine and `L_h` the left multiplication by the root
(`rootMat`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

open Classical in
/-- **The matrix of the spine before its `j`-th layer**: the product of the values at the unit of the
layers passed, each gated by the label condition of its node. -/
def spineMat : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → ℕ →
      Σ w : List (Fin R.letters), Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim u) L.K
  | u, _, _, _, 0 => ⟨u, 1⟩
  | _, _, .comp m rest, ℓ, j + 1 =>
      ⟨(spineMat rest ℓ.2.2 j).1,
        (spineMat rest ℓ.2.2 j).2 * (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0)⟩
  | u, _, _, _, _ + 1 => ⟨u, 1⟩

/-- **The state of the spine is the matrix of the spine applied to the start vector.** -/
theorem spineState_eq_mulVec : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    (R.spineState laws c ℓ x j).1 = (R.spineMat laws c ℓ j).1 ∧
      HEq (R.spineState laws c ℓ x j).2 ((R.spineMat laws c ℓ j).2 *ᵥ x)
  | _, _, c, _, x, 0 => by
    cases c <;> exact ⟨rfl, heq_of_eq (Matrix.one_mulVec x).symm⟩
  | _, _, .comp m rest, ℓ, x, j + 1 => by
    obtain ⟨h1, h2⟩ := spineState_eq_mulVec rest ℓ.2.2 (R.spineNext laws m rest ℓ x) j
    refine ⟨?_, ?_⟩
    · simp only [spineState, spineMat]; exact h1
    · simp only [spineState, spineMat]
      refine h2.trans (heq_of_eq ?_)
      rw [← Matrix.mulVec_mulVec]
      congr 1
      unfold spineNext
      split_ifs <;> simp
  | _, _, .coupon _, _, x, _ + 1 => ⟨rfl, by simp [spineState, spineMat]⟩
  | _, _, .id _, _, x, _ + 1 => ⟨rfl, by simp [spineState, spineMat]⟩
  | _, _, .read _, _, x, _ + 1 => ⟨rfl, by simp [spineState, spineMat]⟩
  | _, _, .tensor _ _, _, x, _ + 1 => ⟨rfl, by simp [spineState, spineMat]⟩

/-- **`L_h`**: left multiplication by the root on the unit word. -/
def rootMat : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K :=
  Matrix.of fun p q => R.leftMul R.root p.1 q.1

variable {R}

/-- The root start vector at `s` is the column of the root matrix at `s`. -/
theorem rootStart_eq_col (s : R.Reg) : R.rootStart s = fun p => R.rootMat p (s, ()) := rfl

/-- **The sum over the columns of `L_h` of the squared norms is the trace of a Gram operator.** -/
theorem sum_normSqL_rootStart {V : Type} [Fintype V]
    (T : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) :
    ∑ s, R.normSqL (T *ᵥ R.rootStart s) = (R.adj (T * R.rootMat) * (T * R.rootMat)).trace := by
  simp only [normSqL, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mulVec, dotProduct, rootStart, rootMat, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
