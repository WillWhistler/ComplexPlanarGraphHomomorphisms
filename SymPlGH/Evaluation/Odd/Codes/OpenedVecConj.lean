module

public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.ConjAct

/-!
# The trace moment of an opened action is unchanged by a unitary conjugation (Lemma 15.17)

Lemma 15.17 (the centre acts on the head letter of the second pair along the unitary of its
grade).

For a unitary `U`, the action of a vector through the conjugated coordinates is the conjugated action
(`openedVec_conjAct`), so the total trace moment `Σ_z |tr A_z|²` is the same for `A` and for `Uᴴ A U`
(`moment_conjAct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {K : FrobCode} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **The action through the conjugated coordinates is the conjugated action.** -/
theorem openedVec_conjAct (emb : Matrix X K.H ℂ) (U : Matrix Y Y ℂ) (A : X → Matrix Y Y ℂ) (h : K.H) :
    openedVec (K := K) emb (conjAct U A) h = Uᴴ * openedVec (K := K) emb A h * U := by
  unfold openedVec conjAct
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The total trace moment is unchanged by a unitary conjugation of the coordinates.** -/
theorem moment_conjAct (emb : Matrix X K.H ℂ) (U : Matrix Y Y ℂ) (hU : U * Uᴴ = 1) (A : X → Matrix Y Y ℂ) :
    ∑ z, star (openedVec (K := K) emb (conjAct U A) z).trace * (openedVec (K := K) emb (conjAct U A) z).trace =
      ∑ z, star (openedVec (K := K) emb A z).trace * (openedVec (K := K) emb A z).trace := by
  have ht : ∀ z, (openedVec (K := K) emb (conjAct U A) z).trace = (openedVec (K := K) emb A z).trace := fun z => by
    rw [openedVec_conjAct, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [ht]

end SymPlGH.Evaluation.Odd.Codes
