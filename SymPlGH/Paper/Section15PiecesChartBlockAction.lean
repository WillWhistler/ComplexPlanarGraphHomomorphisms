module

public import SymPlGH.Paper.Section15PiecesChartGramCore

/-!
# The chart action beside a fixed wire

The naturality of the slices gives the block equation for the action.
Tensoring on the left with an identity and reassociating the inputs gives
the corresponding equation in the presence of a second carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

variable {U X Y Z : Type} [Fintype U] [DecidableEq U] [Fintype X] [Fintype Y] [Fintype Z]

/-- The natural slices assemble to an action intertwining the passage blocks. -/
theorem chart_block_action_raw (K : Matrix (X × Z) (Z × X) ℂ)
    (V : Matrix (Y × Z) (Z × Y) ℂ) (B : Matrix Y (X × Y) ℂ)
    (hn : SymPlGH.Even.Record.PassReaderNatural V K (Codes.placeSlice B)) (a b : Z) :
    passageBlock V a b * B = B * passageBlock (successiveCarrierPassage K V) a b := by
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum]
  ext y ⟨x, w⟩
  change (passageBlock V a b * Codes.placeSlice B x) y w = _
  rw [hn a b x]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Codes.placeSlice,
    Matrix.submatrix_apply, id]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- The same equation with an extra carrier on the left. -/
theorem chart_block_action (D : Matrix (U × Z) (Z × U) ℂ) (K : Matrix (X × Z) (Z × X) ℂ)
    (V : Matrix (Y × Z) (Z × Y) ℂ) (B : Matrix Y (X × Y) ℂ)
    (hn : SymPlGH.Even.Record.PassReaderNatural V K (Codes.placeSlice B)) (a b : Z) :
    passageBlock (successiveCarrierPassage D V) a b * chartActBeside U B =
      chartActBeside U B * passageBlock (successiveCarrierPassage (successiveCarrierPassage D K) V) a b := by
  have h := successiveCarrierPassage_hostChart_slide D V D (successiveCarrierPassage K V)
    (1 : Matrix U U ℂ) B (fun _ _ => by rw [Matrix.mul_one, Matrix.one_mul])
    (chart_block_action_raw K V B hn) a b
  have he : passageBlock (successiveCarrierPassage (successiveCarrierPassage D K) V) a b =
      (passageBlock (successiveCarrierPassage D (successiveCarrierPassage K V)) a b).submatrix
        (Equiv.prodAssoc U X Y) (Equiv.prodAssoc U X Y) := by
    rw [Record.successiveCarrierPassage_assocReindex]
    rfl
  rw [he, chartActBeside, Matrix.submatrix_mul_equiv, ← h]
  rfl

end SymPlGH.Paper.Section15Steps
