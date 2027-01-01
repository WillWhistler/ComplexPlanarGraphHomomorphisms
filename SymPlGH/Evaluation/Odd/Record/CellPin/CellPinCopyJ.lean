module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMeetUniform
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transported projection of the copy word of `Sw''` beside `V` as a family beside `1` (Section 15)

Lemmas 15.17 and 13.27.

* `pinCopyJ`: the transport of the identity of the copy word of `Sw''` read through the cast `θ_c` on the coordinates of
  the cell word;
* `pinCopyA_rtensor`: **`pinCopyA` is `pinCopyJ` beside the identity of the coordinates of `V`**
  (`cellPin_projAt_tensor`);
* `pinCopyJFam`: the family of `pinCopyJ` at the pairs `(cB, cD)`;
* `pinCopyJ_uniform`: **`pinCopyJ` is uniform in the pairs outside `P`** given the transports of the cell words of
  `Sw''` (`cellCopy_id_uniform_sorted`);
* `exists_pinCopyDm`: so its merged family is `1 ⊗ Dm` for a matrix `Dm` (`sum_merge_uniform`).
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
  Notation.Xc Notation.Wv Notation.SSY Notation.GW

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

/-- **The transport of the identity of the copy word of `Sw''` at `c`, read through the cast `θ_c` on the coordinates
of the cell word.** -/
def pinCopyJ (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) : Matrix (Fin Y.O.k × TAY) (Fin Y.O.k × TAY) ℂ :=
  ((FCTY) FId[copyCellWord Y Sw'' (newPairs Y N c)]).submatrix
    (Prod.map id fun t => Equiv.cast (congrArg (GW) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c)))
      ((cellCopyEquiv Y N Sw c).symm t))
    (Prod.map id fun t => Equiv.cast (congrArg (GW) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c)))
      ((cellCopyEquiv Y N Sw c).symm t))

/-- **`pinCopyA` is `pinCopyJ` beside the identity of the coordinates of `V`.** -/
theorem pinCopyA_rtensor (V : Detectors.Alpha.AWords (LObjY))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (hV0 : (FCTY) FId[V0] = 1) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    pinCopyA Y N Sw Sw'' V h'' c = Fine.rtensorMat (pinCopyJ Y N Sw Sw'' h'' c) (Wv V) := by
  unfold pinCopyA pinCopyJ
  kernel_exact cellPin_projAt_tensor Y N Sw Sw'' V c (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c)) hV0

/-- **The family of `pinCopyJ` at the pairs `(cB, cD)`, over the pairs `cD` outside `P`.** -/
def pinCopyJFam (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O) :
    ({a // ¬ Pb a} → PositionPair S.outer Y.O) → Matrix (Fin Y.O.k × TAY) (Fin Y.O.k × TAY) ℂ :=
  fun cD => pinCopyJ Y N Sw Sw'' h'' (sortedJoin S.outer Y.O Pb cB cD)

/-- **`pinCopyJ` is uniform in the pairs outside `P`.** -/
theorem pinCopyJ_uniform (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hB : ∀ a, Pb a → (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw'' a.1)) = 1)
    (hU : ∀ a, ¬ Pb a → (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw'' a.1)) ∈ SSY (Sw'' a.1)) :
    pinCopyJFam Y N Sw Sw'' h'' Pb cB ∈ UniformSpan S.outer Y.O {a // ¬ Pb a} (TAY) (TAY) := by
  unfold pinCopyJFam
  have hr := fun c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O =>
    copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c)
  have hθ : ∀ (c c' : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (t : TAY),
      cellCopyEquiv Y N Sw'' c (Equiv.cast (congrArg (GW) (hr c)) ((cellCopyEquiv Y N Sw c).symm t)) =
        cellCopyEquiv Y N Sw'' c' (Equiv.cast (congrArg (GW) (hr c')) ((cellCopyEquiv Y N Sw c').symm t)) :=
    fun c c' t => cellCopyEquiv_heq Y N Sw'' c c' _ _
      ((cast_heq _ _).trans ((cellCopyEquiv_symm_heq Y N Sw c c' t).trans (cast_heq _ _).symm))
  have hJ := cellCopy_id_uniform_sorted Y N Sw'' Pb cB hB hU
  have h1 := UniformSpan.submatrix hJ
    (fun t => cellCopyEquiv Y N Sw'' (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)
      (Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
        ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)).symm t)))
    (fun t => cellCopyEquiv Y N Sw'' (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)
      (Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
        ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)).symm t)))
  refine prop_of_pointwise (p := fun X => X ∈ UniformSpan S.outer Y.O {a // ¬ Pb a} (TAY) (TAY)) h1 fun cD => ?_
  have k := submatrix_symm_submatrix (M := copyTransport Y (@CategoryStruct.id (CopyWords Y) _
      (copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))))
    (cellCopyEquiv Y N Sw'' (sortedJoin S.outer Y.O Pb cB cD))
    (fun t => cellCopyEquiv Y N Sw'' (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)
      (Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
        ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)).symm t)))
    (fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB cD)))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm t))
    (fun t => (congrArg (cellCopyEquiv Y N Sw'' (sortedJoin S.outer Y.O Pb cB cD)).symm
      (hθ (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) (sortedJoin S.outer Y.O Pb cB cD) t)).trans
      ((cellCopyEquiv Y N Sw'' (sortedJoin S.outer Y.O Pb cB cD)).symm_apply_apply _))
  have br := copyTransport_id_copyWords Y
    (copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
  kernel_exact ((congrArg (fun M' : Matrix
      (Fin Y.O.k × FYw[copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD))])
      (Fin Y.O.k × FYw[copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD))]) ℂ =>
    M'.submatrix (Prod.map id fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB cD)))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm t))
      (Prod.map id fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB cD)))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm t))) br.symm).trans k.symm)

/-- **The merged family of `pinCopyJ` over the pairs outside `P` is presented by a matrix `Dm`**
(`sum_merge_uniform`). -/
theorem exists_pinCopyDm (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hB : ∀ a, Pb a → (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw'' a.1)) = 1)
    (hU : ∀ a, ¬ Pb a → (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw'' a.1)) ∈ SSY (Sw'' a.1)) :
    ∃ Dm : Matrix (({a // ¬ Pb a} → S.outer.X false × S.outer.X true) × TAY)
        (({a // ¬ Pb a} → S.outer.X false × S.outer.X true) × TAY) ℂ,
      ∑ cD, (mergeCoord S.outer Y.O {a // ¬ Pb a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) *
          pinCopyJ Y N Sw Sw'' h'' (sortedJoin S.outer Y.O Pb cB cD) *
          (mergeCoord S.outer Y.O {a // ¬ Pb a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ =
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) :=
  sum_merge_uniform S.outer Y.O {a // ¬ Pb a} (Fintype.equivFin _) (pinCopyJ_uniform Y N Sw Sw'' h'' Pb cB hB hU)

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
