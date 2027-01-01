module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutConsL
public import SymPlGH.Evaluation.Odd.Record.CodeRelHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation


/-!
# The side of the mirror cut at one more code, the code part being natural (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `codePartCell_natural`: **the code part of `t` is its relative passage after the later pairs cross `t`**, given the
  passage of `t` through the lift (half-braided with the old codes, carried by the opened passage) and the opened
  coordinates of `t` natural (`codePart_natural_of_hom`);
* `cutSide_cons_of_hom`: the side of the mirror cut at `t :: ts` from the side at `ts` (`cutSide_cons`) under these
  inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

open scoped Notation.XC Notation.WT_WR_etc Notation.PP Notation.ZR_ZT Notation.ONEX Notation.ONEW Notation.ONEWT

variable (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.LObjY

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

/-- **The code part of `t` is its relative passage after the later pairs cross `t`** (Lemmas 15.17 and 13.19), given
the passage `Gt` of the code `t` through the strand, half-braided with the old codes (`hG`) and carried by the opened
passage (`hT`), and the opened coordinates of `t` natural (`hΛ`): the premise `hNt` of `cutSide_cons`. -/
theorem strandCodePartCell_natural (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) (ts : List N.τ)
    (Gt : Matrix (Fine.wordTy (YB) ((CBaseY) A) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) A)) ℂ)
    (hT : MatrixPassNatural Gt (Q t) (emb t))
    (hG : ∀ s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) A)).pass s) Gt)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (G : ZR) (U : PP) (r : XCA × (WT × WR)) (h : (N.G.code t).H) (g : ZR) (y : XCA × WR) :
    ∑ f : ZT, star (slotPairsPass (FrameChain.pairCarrier S.outer) ts.length (f 0, Fin.tail f) (G, U)) *
        strandCodePartCell Y N Sw eI emb A Q t ts ((f, r.1), r.2) (h, (g, y.1), y.2) =
      ∑ h' : (N.G.code t).H, (if r.2.2 = y.2 then strandCodeRelCoords Y N Sw eI emb A Q t ((U, r.1), r.2.1) (h', y.1)
        else 0) * star (slotPairsPass (N.newCodeCarrier t) ts.length (h, g) (G, h')) := by
  have a := codePart_natural_of_hom (N.newCodeCarrier t) (Fine.wordCar (PcY) ((CBaseY) A))
    (Fine.wordCar (PcY) ((CBaseY) (Sw t))) (eI t) (emb t) (Q t) Gt hT hG hΛ ts.length
    (Wr := Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) G U r h g y
  exact a

/-- **The code part of `t` is its relative passage after the later pairs cross `t`** (Lemmas 15.17 and 13.19), given
the passage `Gt` of the code `t` through the lift, half-braided with the old codes (`hG`) and carried by the opened
passage (`hT`), and the opened coordinates of `t` natural (`hΛ`): the premise `hNt` of `cutSide_cons`. -/
theorem codePartCell_natural (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ)
    (Gt : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)
    (hT : MatrixPassNatural Gt (Q t) (emb t))
    (hG : ∀ s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))).pass s) Gt)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (G : ZR) (U : PP) (r : XC × (WT × WR)) (h : (N.G.code t).H) (g : ZR) (y : XC × WR) :
    ∑ f : ZT, star (slotPairsPass (FrameChain.pairCarrier S.outer) ts.length (f 0, Fin.tail f) (G, U)) *
        codePartCell Y N Sw eI emb x Q t ts ((f, r.1), r.2) (h, (g, y.1), y.2) =
      ∑ h' : (N.G.code t).H, (if r.2.2 = y.2 then codeRelCoords Y N Sw eI emb x Q t ((U, r.1), r.2.1) (h', y.1)
        else 0) * star (slotPairsPass (N.newCodeCarrier t) ts.length (h, g) (G, h')) := by
  kernel_exact strandCodePartCell_natural Y N Sw eI emb (cellLiftLetter Y x) Q t ts Gt hT hG hΛ G U r h g y

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
