module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSorted
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The rule of a partial merge of the copies at the bundle pairs through a word realization (Lemma 15.17)

Lemma 15.17 (after forgetting to K′, A is an actual supported object in a word of `F_(K′)(V)`
and its dual; an A-bimodule projection on F_A(T) is a K′-bimodule projection of this realisation, extended by zero on
its ambient word through the isometric inclusion; Lemma 15.16 applies), Section 15.

* `cellPinCopy_sortedRule`: **the partial merge over the points of rank `> 0` of the copies of the single-lift cable
  at the bundle pairs `cB` is natural for the summand at `cB` of the lift**, when it is the old cable through a word
  `U` of all the shores compressed by `1 ⊗ (V ⊗ 1)` (`hId`), `V` an isometry from the points of rank `> 0` and the cell
  word into the word `a` natural for a carrier `Q′` (`hQ`): `copyPairsSummand_rule_carrierHom` at the lift read with
  the points of rank `> 0` in the word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Np : N.Placement) {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2 Notation.cwe_cwd
  Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY_2 Notation.Xc Notation.Wv

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY
  Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY Notation.FJCY Notation.FWAY
  Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY Notation.jFY_FDagY_etc


set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB Notation.XL Notation.AD_XS

set_option hygiene false in
local notation "PaV" => (Fine.wordCar (PcY) a).tensor (Fine.wordCar (PcY) ((CBaseY) V))

set_option hygiene false in
local notation "PiW" => ((Vw ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))ᴴ ⊗ₖ
  (1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ)) *
  S.outer.framePassage (PaV) (KB) * ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
    (Vw ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)))

end General

end RNatCell

end SymPlGH.Evaluation.Odd.Record
