module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRule
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The rule of the copies of the single-lift cable for the summands of the lift (Section 15)

Lemma 15.16 (an A-bimodule projection on `F_A(T)` is a `K′`-bimodule projection of this
realisation, extended by zero on its ambient word through the isometric inclusion, to which the projection rule
applies), Lemmas 15.16 and 15.17.

* `FrameChain.pairsSummand_adjoinedLift`: **the summand `J_c` of the compression of the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` is
  the lift `(i_c ⊗ 1) G (i_c ⊗ 1)ᴴ` by the copy `i_c` of the presentation** (`copyPresent`);
* `rtensorMat_fix_lift`: a lift by a map fixed by a self-adjoint matrix `E` is fixed on both sides by `E ⊗ 1`;
* `copyTransport_id_adjoint`, `copyTransport_id_cellPin`: the transport of the identity of a word of all the shores is
  self-adjoint; at the copy word beside a carried word in `W`, `Wᵛ` it is that of the copy word beside the identity;
* `cellPin_rangeFixed`: **the summand at `c` read on the base word of the copy word beside `V` lies in the range of its
  realization** when the transport of the identity of the copy word fixes the copy of the presentation (`hP`);
* `cellPinCopy_summand_rule`: **the copy at `c` of the single-lift cable is natural for the summand `J_c` of the
  compression of the lift of `G`** (`copyPairsSummand_rule_range` through `cellPinCopy_eq_copyOld`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Plain

variable {K0 Kj T' W H Wq : Type} [Fintype K0] [DecidableEq K0] [Fintype Kj] [DecidableEq Kj] [Fintype T']
  [DecidableEq T'] [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype Wq] [DecidableEq Wq]

end Plain

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Codes.FrameChain

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Kronecker

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]

end SymPlGH.Evaluation.Odd.Codes.FrameChain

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
  Notation.Xc Notation.Wv


/-- **The transport of the identity of a word of all the shores is self-adjoint.** -/
theorem copyTransport_id_adjoint (U : Detectors.Alpha.AWords (FObjY)) : ((FCTY) (𝟙 U))ᴴ = (FCTY) (𝟙 U) := by
  have e := Detectors.Alpha.Realized.realize_adjoint (FAlphY) (𝟙 (Detectors.Alpha.aread (FAlphY).obj U))
  simp only [Detectors.LiftDagger.adjoint_id'] at e
  have h1 := copyTransport_eq_copyTransportE Y (𝟙 U)
  exact (congrArg conjTranspose h1).trans ((copyTransportE_adjoint Y _).symm.trans
    ((congrArg (copyTransportE Y) e).trans h1.symm))

/-- **The transport of the identity of a product of words of all the shores**, on the pairs of coordinates, is the
right tensor rule of the transport of the identity of the first word when that of the second is `1`. -/
theorem copyTransport_id_tensor (U V : Detectors.Alpha.AWords (FObjY)) (hV : (FCTY) FId[V] = 1) :
    ((FCTY) (FId[U] ⊗ₘ FId[V])).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U V).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U V).symm) =
      rtensorMat ((FCTY) FId[U]) FYw[V] := by
  have h := copyTransport_tensorHom_mats Y FId[U] FId[V]
  have h0 : ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι) ((FCTY) FId[V]) *
      rtensorMat ((FCTY) FId[U]) FYw[V] = rtensorMat ((FCTY) FId[U]) FYw[V] :=
    (congrArg (· * _) ((congrArg (ltensorMat _) hV).trans
      (ltensorMat_one _ (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) _)).1))).trans (Matrix.one_mul _)
  exact h.trans h0

/-- **The transport of the range projection of a product of words of all the shores is the transport of the tensor
product of their identities.** -/
theorem copyRproj_tensor (U V : Detectors.Alpha.AWords (FObjY)) :
    copyTransportE Y ((FAlphY).rproj (U ⊗ V)) = (FCTY) (𝟙 U ⊗ₘ 𝟙 V) := by
  have e1 := (FAlphY).realize_id (U ⊗ V)
  have e2 := congrArg ((FAlphY).realize (U := U ⊗ V) (V := U ⊗ V))
    (MonoidalCategory.id_tensorHom_id (Detectors.Alpha.aread (FAlphY).obj U) (Detectors.Alpha.aread (FAlphY).obj V))
  have e5 : (FAlphY).realize (𝟙 U ⊗ₘ 𝟙 V).hom = (FAlphY).realize (U := U ⊗ V) (V := U ⊗ V)
      (𝟙 (Detectors.Alpha.aread (FAlphY).obj U) ⊗ₘ 𝟙 (Detectors.Alpha.aread (FAlphY).obj V)) := rfl
  have e4 := copyTransport_eq_copyTransportE Y (𝟙 U ⊗ₘ 𝟙 V)
  have e3 := e1.symm.trans e2.symm
  exact (congrArg (copyTransportE Y) (e3.trans e5.symm)).trans e4.symm

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → Detectors.Alpha.AWords (LObjY))
  {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.TAY_2

set_option hygiene false in
local notation "UcV" => copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V

/-- **The copy of the presentation at `c` lies in the range of the realization of the copy word at `c`** (Lemma 15.16:
`A` is an actual supported object in a word): the transport of the identity of the copy word, read on the coordinates
of the cell word of the new points, fixes the copy of the presentation. -/
structure CellPinPresentFix (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) : Prop where
  /-- The transport of the identity of the copy word fixes the copy of the presentation. -/
  fix :
    ((FCTY) (FId[copyCellWord Y Sw (newPairs Y N c)])).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) *
        (show Matrix (Fin Y.O.k × (TAY)) Cd.frameCode.H ℂ from
          FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c) =
      (show Matrix (Fin Y.O.k × (TAY)) Cd.frameCode.H ℂ from
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c)

open scoped Notation.BBY Notation.NCW

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.XL

set_option hygiene false in
local notation "PNV" => (Fine.wordCar (PcY) (NCW)).tensor (Fine.wordCar (PcY) ((CBaseY) V))

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
