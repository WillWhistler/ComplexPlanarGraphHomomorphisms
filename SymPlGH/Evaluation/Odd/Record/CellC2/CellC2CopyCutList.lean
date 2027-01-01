module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyOff
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyList
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy of a list of codes and its cut naturality

The copy of the codes `ts` at the pairs `cs` (the merge of the pairs after the regrouped isometries of the codes
beside the old frame), the passage of the lift through the old frame and the codes, and the transported identity of
the lift beside the codes. The cut naturality at a point `c` follows from the cut naturality of the list at the new
codes (Lemma 15.17).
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The copy of the codes `ts` at the pairs `cs`**: the merge of the pairs after the regrouped isometries of the
codes beside the old frame. -/
abbrev listCopyJ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) (Fin Y.O.k × N.G.word ts) ℂ :=
  (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
      ts)) (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ *
    ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)).submatrix
      (Equiv.prodAssoc _ _ _) id

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
