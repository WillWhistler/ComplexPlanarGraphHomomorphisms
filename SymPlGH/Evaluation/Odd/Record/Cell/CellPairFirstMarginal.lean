module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairFirstGram
public import SymPlGH.Evaluation.Odd.Record.PassRowBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The Gram of a natural marginal commutes with the passage through the first letter of the pair
(Lemma 15.17)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`, with the source identification),
Lemma 15.17.

For a map `f` from a code with passage `S_Z` to a comparison sort of the sub-codes of a cell, natural from `S_Z` to the
half-passage of the sub-code through the left carrier of the last kept grade, with `fᴴ` natural back, the Gram
`U = f fᴴ` commutes with the blocks of that half-passage (`gram_codeBlock_whole`), hence with the blocks of the passage
through the first letter of either pair (`sortsLeftD_pairFirst_comm`): `sortsLeftD_pairFirst_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open ComplexRecordData (codeBlock)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NYD

/-- **The Gram of a natural marginal commutes with the blocks of the passage through the first letter of either pair**
(Lemma 15.17): for `f` natural from `S_Z` to the half-passage of the sub-code through the left carrier
of the last kept grade and `fᴴ` natural back, `Σ_l U_lh B_il = Σ_l U_il B_lh` with `U = f fᴴ`. -/
theorem sortsLeftD_pairFirst_gram (j : Fin 2) {Z : Type} [Fintype Z] [DecidableEq Z]
    (SZ : Matrix (Fin q × Z) (Z × Fin q) ℂ)
    (f : Matrix ((NYD).family.code (Sum.inr (RNatSort.comp j))).H Z ℂ)
    (hf : MatrixPassNatural SZ (((NYD).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp j)) f)
    (hfa : MatrixPassNatural (((NYD).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp j)) SZ fᴴ)
    (i h : ((NYD).family.code (Sum.inr (RNatSort.comp j))).H) :
    ∑ l, (f * fᴴ) l h •
        passageBlock ((pairFirstCarrier period (NYD).V' (NYD).W' j).pass (Sum.inr (RNatSort.comp j))) i l =
      ∑ l, (f * fᴴ) i l •
        passageBlock ((pairFirstCarrier period (NYD).V' (NYD).W' j).pass (Sum.inr (RNatSort.comp j))) l h :=
  Y.sortsLeftD_pairFirst_comm hper sc kc Dd L j (f * fᴴ)
    (fun i h => gram_codeBlock_whole SZ _ f hf hfa i h) i h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
