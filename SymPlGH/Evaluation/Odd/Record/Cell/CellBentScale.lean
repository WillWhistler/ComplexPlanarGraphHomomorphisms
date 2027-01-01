module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFusedScale
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# The scale of the fused pair actions of the host of the cell in the field of the record (Section 15)

Lemma 15.16 (the realized unit of a probe is `q^(-1/2)` times the nested cup of the wire),
Theorem 15.20 (the entries lie in a number field), Lemma 15.17.

At a record of the charged datum, the contractions of the fused pair actions of the host of the cell act at the
scale `ξ = q hostScaleA` (`RNatCell.exists_fusedScale`), an element of the field of the record
(`RNatCell.cellBentScale`), nonzero (`RNatCell.cellBentScale_ne`) with complex value `q hostScaleA`
(`RNatCell.cellBentScale_emb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **The scale of the contractions of the fused pair actions of the host of the cell in the field of the record**
(Section 15): `ξ = q hostScaleA`. -/
def cellBentScale : X.L.K :=
  Classical.choose (exists_fusedScale Y Y.positive.ne' X.ι X.hι)

/-- **The scale of the fused pair actions is nonzero.** -/
theorem cellBentScale_ne : cellBentScale Y X ≠ 0 :=
  (Classical.choose_spec (exists_fusedScale Y Y.positive.ne' X.ι X.hι)).choose_spec.1

/-- **The complex value of the scale of the fused pair actions is `q hostScaleA`.** -/
theorem cellBentScale_emb : X.L.complexEmbedding (cellBentScale Y X) = (q : ℂ) * hostScaleA Y :=
  (Classical.choose_spec (exists_fusedScale Y Y.positive.ne' X.ι X.hι)).choose_spec.2.2.1

end SymPlGH.Evaluation.Odd.Record.RNatCell
