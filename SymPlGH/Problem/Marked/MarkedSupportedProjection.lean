module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization
public import SymPlGH.Core.OnePortGramProjection

/-!
# Recovering the exact scalar of a supported positive projection

Serial powers on the original cut give the spectral projection.
The trace divided by its nonzero integer rank supplies the
normalizing payment in the original number field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix ComplexOrder

variable {l r n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
  {current : Fin n → R.PortCurrent}

local notation "embed" => P.field.complexEmbedding

/-- Normalize a positive full-bank member at any occupied marked
cut, keeping the original gadget and exact coefficient field. -/
theorem exists_supportedPsdProjection
    (J : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ) (iso : Jᴴ * J = 1)
    (A : Matrix I I ℂ) (positive : A.PosSemidef) (live : A ≠ 0)
    (actual : A ∈ R.currentCodeMapBank word word current current J J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    ∃ t : ℝ, 0 < t ∧ ∃ Q : Matrix I I ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ A = (t : ℂ) • Q ∧
        Q ∈ R.currentCodeMapBank word word current current J J := by
  obtain ⟨G,k,kLive,read⟩ := actual
  have rays := G.finite_serialPowerRays_of_supportedRead embed J iso A (embed k) ((map_ne_zero _).mpr kLive)
    read finite
  obtain ⟨t,tPos,Q,herm,idem,qLive,norm⟩ := exists_projector_of_finite_psd_powerRays A positive live rays
  have paid : G.table.map embed = (embed k * (t : ℂ)) • (J * Q * Jᴴ) := by
    rw [read,norm,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have rankLive : (Q.rank : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro zero
    obtain ⟨X,Y,factors,_⟩ := Core.matrixIdempotent_rank_factorization Q idem.eq
    apply qLive
    rw [← factors]
    let _ : IsEmpty (Fin Q.rank) := ⟨fun j => by have := j.isLt; omega⟩
    ext i j
    simp [Matrix.mul_apply]
  have round : (J * Q * Jᴴ).trace = Q.trace := by
    rw [Matrix.trace_mul_comm (J * Q) Jᴴ, ← Matrix.mul_assoc Jᴴ, iso, Matrix.one_mul]
  have traceRead : embed G.table.trace = (embed k * (t : ℂ)) * (Q.rank : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    change (G.table.map embed).trace = _
    rw [paid, Matrix.trace_smul, smul_eq_mul, round, Core.matrixIdempotent_trace_eq_rank Q idem.eq]
  let fee := G.table.trace / (Q.rank : P.field.K)
  have feeRead : embed fee = embed k * (t : ℂ) := by
    change embed (G.table.trace / (Q.rank : P.field.K)) = _
    rw [map_div₀,map_natCast,traceRead,mul_div_cancel_right₀ _ rankLive]
  have feeLive : fee ≠ 0 := (map_ne_zero embed).mp
    (feeRead.symm ▸ mul_ne_zero ((map_ne_zero embed).mpr kLive) (Complex.ofReal_ne_zero.mpr tPos.ne'))
  exact ⟨t,tPos,Q,herm,idem,qLive,norm,G,fee,feeLive,by rw [feeRead]; exact paid⟩

end SymPlGH.TwoSorted.ResiduePalette
