module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyJSorted
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transported identity of the copy word of `Sw'` at the pairs `(cB, cD)` (Section 15)

See Section 15.

* `pinCopyJ_sorted_eq_right`: **`pinCopyJ` at the pairs `(cB, cD)` does not depend on `cD`** when the words outside
  the points of `P` are words of the wires;
* `pinCopyX_rtensor`: the transport of the identity of the copy word of `Sw'` beside `V`, on the coordinates `κ`, is
  the right tensor rule of `pinCopyJ`.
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
open scoped Kronecker



namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.SSY Notation.GW Notation.CRY

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.V0

/-- **`pinCopyJ` at the pairs `(cB, cD)` does not depend on `cD`** when the words of `Sw'` outside the points of `P`
are words of the wires (Section 15). -/
theorem pinCopyJ_sorted_eq_right (h' : ∀ t, Sw' t = Sw t ∨ Sw' t = wireListWord Y ((AlphY).rword (Sw t)))
    (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hw : ∀ a, ¬ Pb a → ∃ l, Sw' a.1 = wireListWord Y l) (cD cD' : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    pinCopyJ Y N Sw Sw' h' (sortedJoin S.outer Y.O Pb cB cD') =
      pinCopyJ Y N Sw Sw' h' (sortedJoin S.outer Y.O Pb cB cD) := by
  have hr := fun c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O =>
    copyCellWord_rword_choice Y Sw Sw' h' (newPairs Y N c)
  have k := copyTransport_id_submatrix_heq Y (copyCellWord_sorted_eq Y N Sw' Pb cB hw cD' cD)
    (fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB cD')))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD')).symm t))
    (fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB cD)))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm t))
    (fun t => (cast_heq _ _).trans ((cellCopyEquiv_symm_heq Y N Sw _ _ t).trans (cast_heq _ _).symm))
  unfold pinCopyJ
  kernel_exact k

/-- **The transport of the identity of the copy word of `Sw'` beside `V`, on the coordinates `κ`, is the right tensor
rule of `pinCopyJ`.** -/
theorem pinCopyX_rtensor (V : Detectors.Alpha.AWords (LObjY))
    (h' : ∀ t, Sw' t = Sw t ∨ Sw' t = wireListWord Y ((AlphY).rword (Sw t)))
    (hV : (FCTY) FId[V0] = 1) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix
        (Prod.map id (cellPinKappa Y N Sw Sw' c V (copyCellWord_rword_choice Y Sw Sw' h' (newPairs Y N c))).symm)
        (Prod.map id (cellPinKappa Y N Sw Sw' c V (copyCellWord_rword_choice Y Sw Sw' h' (newPairs Y N c))).symm) =
      Fine.rtensorMat (pinCopyJ Y N Sw Sw' h' c) (Wv V) := by
  have a := copyTransportE_projAt Y (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
    (copyCellWord Y Sw' (newPairs Y N c) ⊗ V0)
    (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw' h' (newPairs Y N c))
      (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))
  have b := pinCopyA_rtensor Y N Sw Sw' V h' hV c
  have c1 := congrArg (fun M => M.submatrix (Prod.map id (cellPinEquiv Y N Sw c V).symm)
    (Prod.map id (cellPinEquiv Y N Sw c V).symm)) a
  unfold pinCopyA at b
  kernel_exact c1.symm.trans b

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
