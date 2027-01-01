module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2SingleLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRegroup
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The coordinates of the copy word of the new points are a regrouping (Lemmas 13.19, 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17 (successive tensorators agree
by associativity).

* `copyAppend_regroup`: the coordinates of the base word of a tensor product of words of all the shores are a
  regrouping (`wireAppend_regroup`);
* `copyWord_regroup`: the coordinates `copyWordEquiv` of the base word of a list of factors at their pairs are a
  regrouping onto the cell words of the factors side by side;
* `cellCopy_regroup`, `cellCopy_compPass`: **the coordinates `cellCopyEquiv` of the copy word of the new points are a
  regrouping onto the cell word of the new points**, so the compressed passage of the old regular frame through the
  carrier of its base word is that through the cell word of the new points, read through `cellCopyEquiv`.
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

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.FExtY Notation.FRngY Notation.FAlphY Notation.FSidesY
  Notation.FVacY Notation.FObjY

/-- **The coordinates of the base word of a tensor product of words of all the shores are a regrouping.** -/
theorem copyAppend_regroup (U U' : Detectors.Alpha.AWords (FObjY)) :
    WordRegroup (PcY) (copyBase Y (U ⊗ U')) (.tensor (copyBase Y U) (copyBase Y U')) (copyAppendEquiv Y U U') :=
  wireAppend_regroup (FExtY) (YB) (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) (PcY)
    ((FAlphY).rword U) ((FAlphY).rword U')

section Copies

variable {τ : Type} (Sw : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- **The coordinates of the base word of a list of factors at their pairs are a regrouping** onto the cell words of
the factors side by side. -/
theorem copyWord_regroup : ∀ ps : List (τ × (Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true))),
    WordRegroup (PcY) (copyBase Y (copyCellWord Y Sw ps)) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))
      (copyWordEquiv Y Sw ps)
  | [] => WordRegroup.cast (copyBase_nil Y Sw)
  | p :: ps => (copyAppend_regroup Y _ _).trans
      ((WordRegroup.cast (copyBase_atPair Y p.2 (Sw p.1))).prodCongr (copyWord_regroup ps))

end Copies

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords}
  (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- **The coordinates of the copy word of the new points at `c` are a regrouping onto the cell word of the new
points.** -/
theorem cellCopy_regroup (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    WordRegroup (PcY) (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))) (cellCopyEquiv Y N Sw c) :=
  (copyWord_regroup Y Sw (newPairs Y N c)).trans
    (WordRegroup.cast (congrArg (regroupWord (fun t => (CBaseY) (Sw t))) (newPairs_fst Y N c)))

/-- **The compressed passage of the old regular frame through the base word of the copy word of the new points** is
that through the cell word of the new points, read through `cellCopyEquiv`. -/
theorem cellCopy_compPass (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    S.outer.compPass (wordCar (PcY) (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        Y.O.sort Y.O.res.ι).submatrix ((cellCopyEquiv Y N Sw c).prodCongr (Equiv.refl _))
        ((Equiv.refl _).prodCongr (cellCopyEquiv Y N Sw c)) := by
  rw [(cellCopy_regroup Y N Sw c).1, CodeFamily.compPass_ofEquiv]

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
