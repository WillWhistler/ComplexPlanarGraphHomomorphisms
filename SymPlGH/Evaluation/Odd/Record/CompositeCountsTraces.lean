module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsOf
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeRight
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The composite head pieces at a cell have the counts `d_B` from their traces (Lemma 15.17)

Lemma 15.17 (the composite cuts `E_c D^Z_x` and the pieces `E_c D^Z_x Θ_i`, products of
opened readers in the frame), Lemma 15.17 (the counts of a selected piece against the block units, on the left and
through the passage on the right), Lemma 13.19.

A composite head piece `D^L_(i_L) D^R_(i_R) D^Z_x Θ_i` at a cell is a product of four opened readers in the frame, of
the two old codes at their copied points, of the centre and of the comparison code. Its trace against
`(Σ c_α E_α) ⊗ 1` is `Σ_t tr(ρ_J ρ_Z ρ_R ρ_L)(t)^* tr((Σ c_α E_α) R(g_L) R(g_R) R(g_Z) R(g_J))(t)` over the joint
indices `t` (`trace_kron_mul_openedReaders₄`), and through the passage of the pair its trace against
`1 ⊗ (Σ c_α E_α)` is the same with the carried fibres and the left multiplications
(`trace_carried_openedReaders₄`). So when the joint slices have the traces `d_B conj(w_t)` for joint weights `w`
(and the carried fibres `d_B w^C_t`), and the supports of the piece in the frame with these weights are 0/1 sums of
block units, every piece has the traces of `headPieces_countsAt_of_traces`, and the composite head cuts
have the counts `d_B` with the heads of the frame (`RNatCell.composite_countsAt_heads_of_traces`). No independence of
the pieces, no power rays of their Grams and no central idempotents of the fused datum are used, and the pair
passages enter only through the passage of the frame through the pair carrier. The supports lie in the record field
at every charged datum: the partial trace of a piece over the pair word is `d_B` times its support
(`ptrR_openedReaders₄`, `ptrL_carried_openedReaders₄`), with entries in the field, so for `d_B ≠ 0` the block-unit
combinations `z = L_z 1` have entries in the field (`ResolvedChargedData.blockSum_mem_of_ptrR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open ComplexRecordData (carriedFibre)
open scoped Kronecker

namespace ResolvedChargedData

section Field

variable {qP : ℕ} {Pq : Presentation qP qP} {Rq : ResiduePalette Pq} {Dq : FramedProductData Pq Rq} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData Dq period Fr Lt letterSort lrd)

variable (E : X.ExtendedReaders)

include E in
/-- **The entries of the pair passage lie in the record field.** -/
theorem pairPassB_mem (a : Fin 2) (u v) : X.pairPassB a u v ∈ X.L.complexEmbedding.range := by
  have e := congrFun (congrFun (X.letterRefPassC_fused E a) ((X.fusedFreeCoord E a).symm u))
    ((X.fusedPairCoord E a).symm v)
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact ⟨_, e⟩

end Field

end ResolvedChargedData

section Assembly

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp Notation.cw Notation.EX_ZS_etc Notation.FamN Notation.HAct Notation.PassN Notation.JI_2

end Assembly

end SymPlGH.Evaluation.Odd.Record
