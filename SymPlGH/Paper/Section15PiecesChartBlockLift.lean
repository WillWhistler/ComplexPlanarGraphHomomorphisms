module

public import SymPlGH.Paper.Section15PiecesChartBlockClose
public import SymPlGH.Paper.Section15PiecesChartBlockPass
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Passage across the closed chart of a lift
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

variable {k : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- The passage of an object past the closed chart, in the lift convention. -/
theorem chart_gram_after (P : Matrix (Z × Fin k) (Fin k × Z) ℂ)
    (K : Matrix (X × Z) (Z × X) ℂ) (V : Matrix (Y × Z) (Z × Y) ℂ)
    (B : Matrix Y (X × Y) ℂ) (G : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hp : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hk : K * Kᴴ = 1 ∧ Kᴴ * K = 1)
    (hv : V * Vᴴ = 1 ∧ Vᴴ * V = 1)
    (hn : SymPlGH.Even.Record.PassReaderNatural V K (Codes.placeSlice B))
    (hu : ∀ a r, ∑ p, (passageBlock V p a)ᴴ * passageBlock V p r = if a = r then 1 else 0)
    (hb : ∀ a r, ∑ p, passageBlock V p r * (passageBlock V p a)ᴴ = if a = r then 1 else 0)
    (hg : liftStrandPass (k := k) V * afterCarrier P G =
      (G ⊗ₖ (1 : Matrix Z Z ℂ)) * liftStrandPass (k := k) V) :
    liftStrandPass (k := k) Kᴴ * (chartClosedGram B G ⊗ₖ (1 : Matrix Z Z ℂ)) =
      afterCarrier P (chartClosedGram B G) * liftStrandPass (k := k) Kᴴ := by
  have hm := (chart_after_iff P V G hp.1 hp.2).mp hg
  have hd : Pᴴ * Pᴴᴴ = 1 ∧ Pᴴᴴ * Pᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hp
  have hc := (chart_after_iff P K (chartClosedGram B G) hp.1 hp.2).mpr
    (chart_gram_block Pᴴ K V B G hd hk hv hn hu hb hm)
  have ht : liftStrandPass (k := k) Kᴴ = (liftStrandPass (k := k) K)ᴴ := by
    unfold liftStrandPass
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [ht]
  exact conjTranspose_intertwine_of_unitary _ (liftStrandPass_unitary (k := k) K hk.2 hk.1) _ _ hc
end SymPlGH.Paper.Section15Steps

