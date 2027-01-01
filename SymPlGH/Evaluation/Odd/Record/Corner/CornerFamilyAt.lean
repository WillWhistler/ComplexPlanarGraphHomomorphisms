module

public import SymPlGH.Evaluation.Odd.Record.PairingCornerAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerColumns

/-!
# The corner tables from a spanning family of right-linear maps, at a member

Lemma 15.24 (for a compressed basis matrix `B` an operator stored by matrix elements `F = B^*TB` has the action
matrix `G^{-1}F`; independent columns of this product are kept with their original ambient labels; a basis of
`D_I T_I` is kept).

At a member `C` of the phase calculation over an abstract action, on a word of read pieces whose readers are not cut
to zero, with members that are corner states and block components left-linear and fixed by the corner projection:

* `PhaseComp.cornerTablesAtL_of_family`: a family whose span contains the corner `𝔇` applied to every right-linear map
  gives the corner tables in the pairing chart of its conjugated columns and columns (`cols_of_family`,
  `rows_of_family`, the corner projection being self-adjoint);
* `PhaseComp.cornerTablesAtL_of_cols`: so does a family whose columns span the columns of `𝔇` (`rows_of_cols`);
* `PhaseComp.cornerTablesAtL_of_nodeFamily`: in particular the family of a node of the tree of intervals.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}

/-- **The corner tables in the chart of a spanning family** at the member (Lemma 15.24 with the product law and
faithfulness, the actions being
bimodule maps and the corner projection self-adjoint): the pairing chart of the conjugated columns and the columns of
a family spanning the corner applied to the right-linear maps. -/
theorem cornerTablesAtL_of_family (hA : A.Laws) (hAL : C.ActionLaws) (Rz : C.Realization P)
    {U : List (Fin V.pieces)} (hU : C.LiveWord U) (hR : ocut R C.comp (readerWord laws V.reader U) ≠ 0) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : C.NMor [] U) (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) (ms : List (R.OMap (A.nw []) (A.nw U)))
    (hms : ∀ m ∈ ms, CornerState Rz U Dst m) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (hMs : ∀ α, R.LeftLinear (Ms α) ∧
      atUnitLin laws _ (A.act U Dst.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (A.act U Dst.1) =
        atUnitLin laws _ (Ms α))
    {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ X, R.RightLinVec laws X → atUnitLin laws _ (A.act U Dst.1) * X ∈ Submodule.span L.K (Set.range f)) :
    CornerTablesAtL Rz U Dst ms Pst Qst Ms
      (let φ := (Phase.pairingChart (famRows f) (famCols f)).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
          List.ofFn fun j : Fin ms.length => P.ι (φ (A.act U ms[j]) e),
        List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
          List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e)))) :=
  cornerTablesAtL_of_pairing_actions hA hAL Rz hU hR cls hcls Dst hD ms hms Pst Qst Ms hMs
    (famRows f) (famCols f)
    (rows_of_family (laws := laws) f _ hf (stateMat_corner_adj hAL cls hcls Dst hD))
    (cols_of_family (laws := laws) f _ hf)

/-- **The corner tables in the chart of a corner family in columns** at the member (Lemma 15.24 with the product law
and faithfulness, the actions being bimodule maps and the corner projection self-adjoint): the pairing chart of the
conjugated columns and the columns of a family whose columns span those of the corner. -/
theorem cornerTablesAtL_of_cols (hA : A.Laws) (hAL : C.ActionLaws) (Rz : C.Realization P)
    {U : List (Fin V.pieces)} (hU : C.LiveWord U) (hR : ocut R C.comp (readerWord laws V.reader U) ≠ 0) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : C.NMor [] U) (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) (ms : List (R.OMap (A.nw []) (A.nw U)))
    (hms : ∀ m ∈ ms, CornerState Rz U Dst m) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (hMs : ∀ α, R.LeftLinear (Ms α) ∧
      atUnitLin laws _ (A.act U Dst.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (A.act U Dst.1) =
        atUnitLin laws _ (Ms α))
    {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ y, (fun v => stateMat U Dst v y) ∈ Submodule.span L.K (Set.range (famCols f))) :
    CornerTablesAtL Rz U Dst ms Pst Qst Ms
      (let φ := (Phase.pairingChart (famRows f) (famCols f)).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
          List.ofFn fun j : Fin ms.length => P.ι (φ (A.act U ms[j]) e),
        List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
          List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e)))) :=
  cornerTablesAtL_of_pairing_actions hA hAL Rz hU hR cls hcls Dst hD ms hms Pst Qst Ms hMs
    (famRows f) (famCols f) (rows_of_cols f _ hf (stateMat_corner_adj hAL cls hcls Dst hD)) hf

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
