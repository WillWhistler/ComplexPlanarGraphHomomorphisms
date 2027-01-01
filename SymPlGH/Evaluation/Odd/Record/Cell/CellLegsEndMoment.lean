module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidWhole
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramEndMoment
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCount
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointGramScalar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPinTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# One isolated passed column from the end-cut trace moment, for any family of opened codes over the legs
Lemma 15.17

See Section 15.

For a family of opened codes whose comparison words are the kept word of the two fused letters, with the place
action of `a` times the legs:

* `cellLegs_mid_iso`: the middle identity for `U = f fᴴ` with the identity of the physical pair as the head, at
  both fused letters (`cellMid_shoreZero_iso`, `cellMid_shoreOne_iso` at the head `1`);
* `oneColumn_of_endMoment`: the passed form of the slices, the naturality of `f fᴴ` on the passage blocks of the
  first carrier, the marginal `A_z ⊗ 1 = Σ_h f_hz Q_h` and the total trace moment `Σ_z |tr A_z|² = d_B k` give the
  Gram `d_B P` (`EndMoment.gram_of_end_trace`), and with the head `F = Σ_h e_h Q_h` one isolated column
  (`witness_of_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option quotPrecheck false

open scoped Notation.LObjY Notation.YB Notation.CBaseY Notation.XW Notation.Lp

set_option hygiene false in
local notation "cwProgram" => chargeWord (Lp) period (localPalette_leftOrder_dvd D period)
  (localPalette_rightOrder_dvd D period)

set_option hygiene false in
local notation "ActA" => (fun (j : Fin 2) x => a • Y.cellLegsAct Dt Y.jHostChartW hw j x)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.KJ

set_option hygiene false in
local notation "QJ" j:max h:max => placeSlice (openedPointAction Dt L ActA j) h

set_option hygiene false in
local notation "MidA" j:max => Record.middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (ActA j)

set_option hygiene false in
local notation "FH" j:max => (cellHeadPin Y j (cellPairPt S) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))

set_option hygiene false in
local notation "RangeIso" j:max f:max k:max => ∀ v : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ, ∃ z, fᴴ *ᵥ (f *ᵥ z) = k • z ∧
  f *ᵥ z = (cellRowE Y (openedCodeOpening Dt L (RNatSort.comp j)).emb (hw j))ᴴ *ᵥ
    fun p => v p.1 * pairStateBlock Y (hostWireUnit Y) p.2

/-- **The middle identity for the whole marginal with the identity as the head, at both fused letters**. -/
theorem cellLegs_mid_iso (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (a : ℂ) :
    ∀ (j : Fin 2) {Zc : FrobCode} (f : Matrix (KJ j).H Zc.H ℂ) (k : ℂ), star k = k → RangeIso j f k →
      ∀ l (B : Matrix (Fin q) (Fin q) ℂ), ∑ i, (f * fᴴ) i l *
        ((MidA j) i * (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace =
      k * ((MidA j) l * (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace
  | 0, Zc, f, k, hkr, hrng => by
    have hA : (fun x => a • Y.cellLegsAct Dt Y.jHostChartW hw 0 x) = fun x => a •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 0)) x) :=
      funext fun x => congrArg (fun M => a • M) (cellLegsAct_zero_eq Y Dt hw x)
    have h0 := cellMid_shoreZero_iso Y (openedCodeOpening Dt L (RNatSort.comp 0)).emb (hw 0) a 1 f hkr hrng
    intro l B
    have e := h0 l B
    simp only [Matrix.one_kronecker_one, Matrix.one_mul] at e
    show ∑ i, (f * fᴴ) i l * (Record.middleAction (openedCodeOpening Dt L (RNatSort.comp 0)).emb
        (fun x => a • Y.cellLegsAct Dt Y.jHostChartW hw 0 x) i *
          (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace =
      k * (Record.middleAction (openedCodeOpening Dt L (RNatSort.comp 0)).emb
        (fun x => a • Y.cellLegsAct Dt Y.jHostChartW hw 0 x) l *
          (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace
    rw [hA]
    exact e
  | 1, Zc, f, k, hkr, hrng => by
    have hA : (fun x => a • Y.cellLegsAct Dt Y.jHostChartW hw 1 x) = fun x => (pairOneSrc (period := period) D)ᴴ *
        (a • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (cast (congrArg (openedIdx S) (hw 1)) x)) * pairOneSrc (period := period) D :=
      funext fun x => cellLegsAct_one_eq Y Dt hw a x
    have h1 := cellMid_shoreOne_iso Y Y.M (openedCodeOpening Dt L (RNatSort.comp 1)).emb (hw 1) a 1 f hkr hrng
    intro l B
    have e := h1 l B
    simp only [Matrix.one_kronecker_one, Matrix.one_mul] at e
    show ∑ i, (f * fᴴ) i l * (Record.middleAction (openedCodeOpening Dt L (RNatSort.comp 1)).emb
        (fun x => a • Y.cellLegsAct Dt Y.jHostChartW hw 1 x) i *
          (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace =
      k * (Record.middleAction (openedCodeOpening Dt L (RNatSort.comp 1)).emb
        (fun x => a • Y.cellLegsAct Dt Y.jHostChartW hw 1 x) l *
          (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace
    rw [hA]
    exact e

/-- **One isolated passed column from the end-cut trace moment**: for the place action of `a` times the
legs, the marginal `A_z ⊗ 1 = Σ_h f_hz Q_h`, a real nonzero `k`, the naturality of `f fᴴ` on the passage blocks of
the first carrier, the first unit insertions in the scaled-isometric range of `f`, the total trace moment
`Σ_z |tr A_z|² = d_B k` and the head `F = Σ_h e_h Q_h` give one isolated column with scalar `d_B`. -/
theorem oneColumn_of_endMoment (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (a : ℂ) (j : Fin 2)
    (hadj : (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) y => (placeSlice (openedPointAction Dt L ActA j) cy.1)ᴴ cy.2 y) ∈
      (Lp).currentCodeMapBank (shores (cwProgram (chargedPair period j)))
        (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word))
          (shores (cwProgram (chargedPair period j))))
        (currents (cwProgram (chargedPair period j)))
        (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word))
          (currents (cwProgram (chargedPair period j))))
        (pairPinChart D period j)
        (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
          (pairPinChart D period j)))
    (hρ : (KJ j).PlaceAction (openedPointAction Dt L ActA j))
    (e : (KJ j).H → ℂ) (hF : FH j = ∑ x, e x • QJ j x)
    {Zc : FrobCode} (f : Matrix (KJ j).H Zc.H ℂ) (k : ℂ) (A : Zc.H → Matrix (Fin q) (Fin q) ℂ)
    (hmarg : ∀ z, A z ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) = colAct (fun h => QJ j h) f z)
    (hk : k ≠ 0) (hkr : star k = k)
    (hS : ∀ i h, ∑ l, (f * fᴴ) l h • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
        (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) i l =
      ∑ l, (f * fᴴ) i l • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
        (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) l h)
    (hrng : RangeIso j f k)
    (hcut : ∑ z, star (A z).trace * (A z).trace = (Y.hostDB : ℂ) * k) :
    Nonempty (OneColumnWitness (placeSlice (openedPointAction Dt L ActA j)) (FH j) (Y.hostDB : ℂ)) := by
  obtain ⟨c, hG⟩ := openedPointAction_gram_eq_smul C finite Y.conj Y.keep ActA j hadj
  have hmid := cellLegs_mid_iso Y Dt L hw a j f k hkr hrng
  have hq : (q : ℂ) ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact Nat.cast_ne_zero.mpr (Fin.pos x.1).ne'
  have hgram := EndMoment.gram_of_end_trace (fun h => QJ j h) (fun h => (KJ j).η h ()) hG hρ.unit.symm
    (by simp) (by simpa using hq) A f hmarg _ _
    (fun h => CodeOpening.pointAction_slice (openedCodeOpening Dt L (RNatSort.comp j)) j (ActA j) h) hk hkr hS hmid
    hcut
  exact witness_of_gram _ _ _ hgram hF (cellHeadPin_kron_ne_zero Y j (cellPairPt S))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
