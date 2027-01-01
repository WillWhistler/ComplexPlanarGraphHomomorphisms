module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCodePart
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutConsSide
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeTwist
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeCross
public import SymPlGH.Evaluation.Odd.Record.NewCodeOuterCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The side of the mirror cut at a list of codes with one more code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time; the later pairs cross the first code),
Lemma 13.19.

* `codeRelCoords`: the passage of the lift through the code `t` relative to its pair, on the coordinates of `t`;
* `cutSide_cons`: **the side of the mirror cut at `t :: ts`, `cs` is the step merge of the first pair and the relative
  passage of `t`, the code `t` (as a carrier of the old codes, `newCodeCarrier`) crossing the old frame, after the side
  at `ts`, `Fin.tail cs`**, entrywise, given the twisted code part of `t` as its relative passage after the later pairs
  cross `t` (`hNt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_adj ofEquiv_mul)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY_cellC2



section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

open scoped Notation.XC Notation.WT_WR_etc Notation.PP Notation.ZR_ZT

variable (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX Notation.ONEW Notation.ONEWT

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

/-- **The passage of the strand through the code `t` relative to its pair, on the coordinates of `t`.** -/
abbrev strandCodeRelCoords (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) :
    Matrix ((PP × XCA) × WT) ((N.G.code t).H × XCA) ℂ :=
  strandCodeRelPass Y N Sw eI A Q t * ((ofEquiv (eI t) * emb t) ⊗ₖ ONEA)

/-- **The passage of the lift through the code `t` relative to its pair, on the coordinates of `t`.** -/
abbrev codeRelCoords (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) :
    Matrix ((PP × XC) × WT) ((N.G.code t).H × XC) ℂ :=
  strandCodeRelCoords Y N Sw eI emb (cellLiftLetter Y x) Q t

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
