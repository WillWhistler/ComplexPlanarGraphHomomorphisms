module

public import SymPlGH.Paper.Section15PiecesChartBlockAction
public import SymPlGH.Paper.Section15PiecesChartBlockAdjoint
public import SymPlGH.Paper.Section15PiecesChartPtrComm

/-!
# The closed Gram commutes with the blocks of a passage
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

variable {U X Y Z : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Closing the doubled action takes a block intertwiner to a block intertwiner. -/
theorem chart_gram_block (D : Matrix (U × Z) (Z × U) ℂ) (K : Matrix (X × Z) (Z × X) ℂ)
    (V : Matrix (Y × Z) (Z × Y) ℂ) (B : Matrix Y (X × Y) ℂ) (G : Matrix (U × Y) (U × Y) ℂ)
    (hd : D * Dᴴ = 1 ∧ Dᴴ * D = 1) (hk : K * Kᴴ = 1 ∧ Kᴴ * K = 1)
    (hv : V * Vᴴ = 1 ∧ Vᴴ * V = 1)
    (hn : SymPlGH.Even.Record.PassReaderNatural V K (Codes.placeSlice B))
    (hu : ∀ a r, ∑ p, (passageBlock V p a)ᴴ * passageBlock V p r = if a = r then 1 else 0)
    (hb : ∀ a r, ∑ p, passageBlock V p r * (passageBlock V p a)ᴴ = if a = r then 1 else 0)
    (hg : ∀ a b, passageBlock (successiveCarrierPassage D V) a b * G =
      G * passageBlock (successiveCarrierPassage D V) a b) (a b : Z) :
    passageBlock (successiveCarrierPassage D K) a b * chartClosedGram B G =
      chartClosedGram B G * passageBlock (successiveCarrierPassage D K) a b := by
  let L := chartActBeside U B
  have hh := chart_block_action D K V B hn
  have p := successiveCarrierPassage_unitary' D V hd hv
  have q := successiveCarrierPassage_unitary' (successiveCarrierPassage D K) V
    (successiveCarrierPassage_unitary' D K hd hk) hv
  have ha := chart_block_adjoint _ _ L q.1 p.2 hh
  refine chart_ptr_comm (successiveCarrierPassage D K) V (Lᴴ * G * L) hu hb ?_ a b
  intro i j
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha i j, Matrix.mul_assoc Lᴴ _ G, hg i j,
    ← Matrix.mul_assoc Lᴴ G _, Matrix.mul_assoc (Lᴴ * G) _ L]
  unfold L
  rw [hh i j]
  simp only [Matrix.mul_assoc]
end SymPlGH.Paper.Section15Steps

