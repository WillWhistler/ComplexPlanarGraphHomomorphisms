module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCupForward

/-!
# The dual reading of a passing matrix passes the codes (Lemma 15.17)

Lemma 15.17.

Adjoining the passage blocks without swapping the code indices keeps passing matrices (`ba_nat`); with the cups this
makes the dual reading of a passing matrix passing in both directions (`dualRead_nat`, `dualRead_adj_nat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition
namespace SymPlGH.Evaluation.Odd.Record.BentCup
variable {Y H I : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [Fintype I]

/-- The block adjoint of a passage: each block is replaced by its conjugate transpose. -/
def ba (T : Matrix (Y × H) (H × Y) ℂ) : Matrix (Y × H) (H × Y) ℂ :=
  Matrix.of fun p q => star (T (q.2, p.2) (q.1, p.1))

/-- The blocks of the block adjoint are the adjoints of the blocks. -/
theorem ba_block (T : Matrix (Y × H) (H × Y) ℂ) (a b : H) :
    passageBlock (ba T) a b = (passageBlock T a b)ᴴ := rfl

/-- The block adjoint is an involution. -/
theorem ba_ba (T : Matrix (Y × H) (H × Y) ℂ) : ba (ba T) = T := by
  ext i j
  simp [ba]

/-- The block adjoint of a natural passage is natural for the adjoint map. -/
theorem ba_nat {T : Matrix (Y × H) (H × Y) ℂ} {S : Matrix (Y × I) (I × Y) ℂ}
    {f : Matrix I H ℂ} (h : MatrixPassNatural T S f) :
    MatrixPassNatural (ba T) (ba S) (f.map star) := by
  refine (matrixPassNatural_iff_block _ _ _).2 fun i j => ?_
  have e := congrArg Matrix.conjTranspose ((matrixPassNatural_iff_block _ _ _).1 h i j)
  simpa only [ba_block, Matrix.map_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using e

/-- For a code with passing laws, the block adjoint of the passage is natural for the cup comparison `ct K`. -/
theorem cup_nat {K : FrobCode} {T : Matrix (Y × K.H) (K.H × Y) ℂ} (h : FrobPassLaws K T) :
    MatrixPassNatural (ba T) T (ct K) := by
  refine (matrixPassNatural_iff_block _ _ _).2 fun b l => ?_
  exact (h.cup_adj_blocks l b).symm

/-- Given passing laws for both codes, the dual reading of a map natural for the passages `T` and
    `S` is again natural for `T` and `S`. -/
theorem dualRead_nat {J Z : FrobCode} {T : Matrix (Y × Z.H) (Z.H × Y) ℂ}
    {S : Matrix (Y × J.H) (J.H × Y) ℂ} {f : Matrix J.H Z.H ℂ}
    (hT : FrobPassLaws Z T) (hS : FrobPassLaws J S) (h : MatrixPassNatural T S f) :
    MatrixPassNatural T S (dualRead J Z f) := by
  have e := ba_nat (cup_nat hT)
  rw [ba_ba] at e
  exact ((cup_nat hS).mul (ba_nat h)).mul e

/-- Given passing laws for both codes, the adjoint of the dual reading of a map natural for `T` and
    `S` is natural for `S` and `T`. -/
theorem dualRead_adj_nat {J Z : FrobCode} {T : Matrix (Y × Z.H) (Z.H × Y) ℂ}
    {S : Matrix (Y × J.H) (J.H × Y) ℂ} {f : Matrix J.H Z.H ℂ}
    (hT : FrobPassLaws Z T) (hS : FrobPassLaws J S) (h : MatrixPassNatural T S f) :
    MatrixPassNatural S T (dualRead J Z f)ᴴ :=
  (dualRead_nat hT hS h).adjoint hT.coiso hS.iso

end SymPlGH.Evaluation.Odd.Record.BentCup
