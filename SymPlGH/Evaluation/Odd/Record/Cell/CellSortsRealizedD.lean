module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The codes of a cell at the sorts realized, with the comparison codes on whole sub-codes (Lemma 15.17)

Lemma 15.17 (the codes realized on the words of their realization lists), Lemma 15.17.

A sub-code of a new code given at its left letters keeps the word and the half-passages at the opened word of the
code. When its range is the whole space of the code (`Q = 1`), its opened range and its opened projection are the
opened range of the code, so a realization of the code realizes the sub-code with the same letters, range and
passages (`realizedSubCode`), and the bridge of the realization is the bridge of the sub-code
(`realizedSubCode_bridge`). For the codes of the cell at the sorts with the comparison codes on sub-codes whose
isometries are onto the whole range (`sortsLeftD`, `v vᴴ = 1`), the realizations of the full codes give realizations
of all the codes (`sortsRealizedD`), bridged when the full ones are (`sortsRealizedD_bridge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Kronecker

section SubCode

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
  (M : pair.ShoreMatrices C finite S.charts) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ X.palette.leftOrder} {hr : (Lp).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

/-- The opened range of a sub-code on the whole space of the code is the opened range of the code. -/
theorem subCode_embEE_whole {L : LeftOpenedCode S} {k : ℕ} (Dg : SubCodeData L k) (hQ : Dg.Q = 1) :
    (L.emb * Dg.v) * (L.emb * Dg.v)ᴴ = L.emb * L.embᴴ := by
  rw [Dg.emb_ee, hQ, Matrix.mul_one]

/-- The opened projection of a sub-code on the whole space of the code is the opened range of the code. -/
theorem subCode_embEE1_whole {L : LeftOpenedCode S} {k : ℕ} (Dg : SubCodeData L k) (hQ : Dg.Q = 1) :
    (L.emb * Dg.v) * (1 : Matrix (Fin k) (Fin k) ℂ) * (L.emb * Dg.v)ᴴ = L.emb * L.embᴴ := by
  rw [Dg.emb_ee1, hQ, Matrix.mul_one]

/-- **A realization of a new code realizes its sub-code on the whole space of the code** (Lemma 15.17): the same
letters, range and passages; the projection of the sub-code is realized by the range of the code. -/
def realizedSubCode {R : OnePairRead S} (L : LeftOpenedCode S) {k : ℕ} (Dg : SubCodeData L k) (hQ : Dg.Q = 1)
    (Xc : RealizedCode R (L.toOpenedCode M conj keep xfer)) :
    RealizedCode R ((L.subCode Dg).toOpenedCode M conj keep xfer) where
  l := Xc.l
  word := Xc.word
  range := Xc.range
  proj := Xc.range
  pass := Xc.pass
  range_act := Xc.range_act
  proj_act := Xc.range_act
  pass_act := Xc.pass_act
  range_read := (subCode_embEE_whole Dg hQ).trans Xc.range_read
  proj_read := (subCode_embEE1_whole Dg hQ).trans Xc.range_read
  pass_read a ha b h := Xc.pass_read a ha b h

end SubCode

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The bridge of a realized code is the bridge of its realized sub-code on the whole space** (Lemma 15.17): the
letters, the range and the passages, hence the cut crossings, are the same. -/
theorem realizedSubCode_bridge (L : LeftOpenedCode S) {k : ℕ} (Dg : SubCodeData L k) (hQ : Dg.Q = 1)
    (Xc : RealizedCode (onePairRead Y) (L.toOpenedCode Y.M Y.conj Y.keep Y.xfer)) (hb : RealizedBridge Y Xc) :
    RealizedBridge Y (realizedSubCode Y.M Y.conj Y.keep Y.xfer L Dg hQ Xc) :=
  fun T T' ψ h => hb T T' ψ h

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

/-- **The codes of the cell at the sorts realized, with the comparison codes on sub-codes onto the whole range**
(Section 15), at a period above `2`: the realizations of the grade code and of the code of the centre,
and at a comparison sort the realization of the full code (`realizedSubCode`). -/
noncomputable def sortsRealizedD (hv : ∀ j, (Dd j).v * (Dd j).vᴴ = 1) :
    ∀ t, RealizedCode (onePairRead Y) (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t)
  | .grade => Y.sortsRealized hper sc .grade
  | .centre => Y.sortsRealized hper sc .centre
  | .comp j => realizedSubCode Y.M Y.conj Y.keep Y.xfer ((sc (.comp j)).leftCode hper) _ (by exact hv j)
      (Y.sortsRealized hper sc (.comp j))

/-- **The realized codes of the cell at the sorts with whole sub-codes are bridged** (Lemma 15.17) when the realized
full codes are. -/
theorem sortsRealizedD_bridge (hv : ∀ j, (Dd j).v * (Dd j).vᴴ = 1)
    (hB : ∀ t, RealizedBridge Y (Y.sortsRealized hper sc t)) :
    ∀ t, RealizedBridge Y (Y.sortsRealizedD hper sc kc Dd hv t)
  | .grade => hB .grade
  | .centre => hB .centre
  | .comp j => Y.realizedSubCode_bridge ((sc (.comp j)).leftCode hper) _ (by exact hv j)
      (Y.sortsRealized hper sc (.comp j)) (hB (.comp j))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
