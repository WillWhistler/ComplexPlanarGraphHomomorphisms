module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFusedScaleReal

/-!
# The scale of the turned actions of the host is real (Lemma 15.17)

Lemma 15.17: the scale `ξ = hostScaleA n m / q` of the turned actions through the chart is a
real number (`cellTurnedScale_star`), the premise `hξ` of the mirror laws of the turned fused actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **The scale of the turned actions of the host is real** (Lemma 15.17). -/
theorem cellTurnedScale_star :
    star (X.L.complexEmbedding (cellTurnedScale Y X)) = X.L.complexEmbedding (cellTurnedScale Y X) := by
  rw [cellTurnedScale_emb, star_div₀, star_mul', star_hostScaleA, star_natCast, star_natCast]

end SymPlGH.Evaluation.Odd.Record.RNatCell
