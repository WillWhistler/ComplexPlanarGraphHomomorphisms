module

public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsOf
public import SymPlGH.Evaluation.Odd.Record.FrameCompositeCounts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockUnitsRange
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The dimension counts of the head pieces from their traces at the blocks they meet (Lemma 15.17)

Lemma 15.17 (a selected piece is an equivalence between paired equal-size matrix blocks, so
its left and right traces against a central test are `d_B` on its supports), Lemma 15.17.

The supports of a head piece are the block units it meets: on the left the `E_α` with `(E_α ⊗ 1) Π ≠ 0`, on the right
the `E_α` with `(1 ⊗ E_α) (c Π c^*) ≠ 0` through the passage `c` of the pair word (`leftMask`, `rightMask`). They
are `0/1` combinations of block units, in the record field when its central idempotents are (`hCI`). When every
piece has the trace `d_B tr E_α` at every block it meets, on each side, its traces against every combination of block
units are the supported values, and the head pieces have the dimension counts `d_B`
(`ExtendedReaders.HeadCuts.headPieces_countsAt_of_blockTraces`, through `headPieces_countsAt_of_traces`). No powers
argument is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

open scoped Notation.I Notation.WY

/-- **The left support mask of a matrix on the opened pair word**: the block units it meets on the left. -/
def leftMask (a : Fin 2) (M : Matrix (Fin X.base.rdim × WY a) (Fin X.base.rdim × WY a) ℂ) :
    Fin X.refUnits.blocks → ℂ :=
  fun α => if (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ))* M = 0 then 0 else 1

/-- **The right support mask of a matrix on the opened pair word**: the block units it meets on the right. -/
def rightMask (a : Fin 2) (M : Matrix (WY a × Fin X.base.rdim) (WY a × Fin X.base.rdim) ℂ) :
    Fin X.refUnits.blocks → ℂ :=
  fun α => if ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α)* M = 0 then 0 else 1

/-- **Left traces against block combinations from the traces at the blocks met**: if `tr((E_α ⊗ 1) M) = d tr E_α`
whenever `(E_α ⊗ 1) M ≠ 0`, then `tr((Σ c_α E_α ⊗ 1) M) = d tr((Σ m_α E_α)(Σ c_α E_α))`, `m` the left mask. -/
theorem trace_leftBlocks_of_met (a : Fin 2) (M : Matrix (Fin X.base.rdim × WY a) (Fin X.base.rdim × WY a) ℂ)
    (d : ℂ) (h : ∀ α, (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ))* M ≠ 0 →
      ((X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ))* M).trace = d * (X.blockE α).trace)
    (c : Fin X.refUnits.blocks → ℂ) :
    ((∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)))* M).trace =
      d * ((∑ α, leftMask a M α • X.blockE α) * ∑ α, c α • X.blockE α).trace := by
  rw [trace_blockE_sum_mul (X := X), Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  by_cases h0 : (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ))* M = 0
  · simp only [leftMask, h0, ↓reduceIte, Matrix.trace_zero, mul_zero, zero_mul]
  · simp only [leftMask, h0, ↓reduceIte, h α h0, one_mul]
    ring

/-- **Right traces against block combinations from the traces at the blocks met**: if
`tr((1 ⊗ E_α) M) = d tr E_α` whenever `(1 ⊗ E_α) M ≠ 0`, then `tr(M (Σ c_α 1 ⊗ E_α)) = d tr((Σ m_α E_α)(Σ c_α E_α))`,
`m` the right mask. -/
theorem trace_rightBlocks_of_met (a : Fin 2) (M : Matrix (WY a × Fin X.base.rdim) (WY a × Fin X.base.rdim) ℂ)
    (d : ℂ) (h : ∀ α, ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α)* M ≠ 0 →
      (((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α)* M).trace = d * (X.blockE α).trace)
    (c : Fin X.refUnits.blocks → ℂ) :
    (M * ∑ α, c α • ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α)).trace =
      d * ((∑ α, rightMask a M α • X.blockE α) * ∑ α, c α • X.blockE α).trace := by
  rw [Matrix.trace_mul_comm, trace_blockE_sum_mul (X := X), Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  by_cases h0 : ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α)* M = 0
  · simp only [rightMask, h0, ↓reduceIte, Matrix.trace_zero, mul_zero, zero_mul]
  · simp only [rightMask, h0, ↓reduceIte, h α h0, one_mul]
    ring

namespace ExtendedReaders.HeadCuts

variable (H : E.HeadCuts)

/-- **The head pieces have the dimension counts `d_B` from their traces at the blocks they meet**
(Lemma 15.17): with the central idempotents of the fused datum from the record field, if every piece
`Π = E_c Θ_i` has `tr((E_α ⊗ 1) Π) = d_B tr E_α` at every block it meets on the left and
`tr((1 ⊗ E_α) (c Π c^*)) = d_B tr E_α` at every block it meets on the right through the passage of the pair word,
the head pieces have the dimension counts `d_B`. -/
theorem headPieces_countsAt_of_blockTraces (dB : ℕ) (hCI : (I).datum.CentralIdemsFromField (I).laws)
    (hL : ∀ (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) α,
      (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)) *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) ≠ 0 →
        ((X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)) *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)).trace = (dB : ℂ) * (X.blockE α).trace)
    (hR : ∀ (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) α,
      ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α) * (X.pairPassB a *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) * (X.pairPassB a)ᴴ) ≠ 0 →
        (((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α) * (X.pairPassB a *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) * (X.pairPassB a)ᴴ)).trace =
            (dB : ℂ) * (X.blockE α).trace) :
    (E.headPieces H).CountsAt (dB : (I).L.K) := by
  refine H.headPieces_countsAt_of_traces dB fun a p => ⟨leftMask a (H.cut a p.2 *
      X.legPairReader E.srt E.rs E.img E.act a p.1), rightMask a (X.pairPassB a *
      (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) * (X.pairPassB a)ᴴ),
    fun α => by unfold leftMask; split_ifs <;> simp, fun α => by unfold rightMask; split_ifs <;> simp,
    X.blockSum_mem_range E hCI _ (fun α => by unfold leftMask; split_ifs <;> simp),
    X.blockSum_mem_range E hCI _ (fun α => by unfold rightMask; split_ifs <;> simp), fun c => ⟨?_, ?_⟩⟩
  · exact trace_leftBlocks_of_met a _ (dB : ℂ) (hL a p) c
  · exact trace_rightBlocks_of_met a _ (dB : ℂ) (hR a p) c

end ExtendedReaders.HeadCuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
