module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAgreeLeft
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTurnRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnPinRead
public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Chains.PtReadTurn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassRangeRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Evaluation.Odd.Record.Cut.CutZPinsComm
public import SymPlGH.Evaluation.Odd.Codes.ChartCutPassageOn
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinProducts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The column of the centre at a pin is the output reading of the slices on the head pin block (Lemma 15.17)

See Lemma 15.17.

The turned action of a coordinate `(p, v)` of the opened host word ends in the junction block `Q_p` of its pin
(`centreTurnAct_out`), and the junction blocks are orthogonal, so `Q_t` times the slice of a range vector is its column
at `t` (`pin_sum_of_output`, `RNatCell.headPin_output_zero`), also read through `Ū` on the second head letter
(`RNatCell.headPin_output_one`). Read on the dual wire letter with the column `ξ Q_(h', t)` (`cellQv_turnCol_root`):
`A P_t σ_h' = (ξ Q_(h', t)) A` (`RNatCell.headPin_output_letter`). No support of the column on the input side is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker
set_option maxHeartbeats 480000

/-- Cutting a sum of actions by one of a family of orthogonal projections fixing the actions of their own index keeps
only the terms of that index. -/
theorem pin_sum_of_output {W T V n : Type} [Fintype W] [Fintype T] [Fintype V] [Fintype n] [DecidableEq T]
    (e : W ≃ T × V) (f : W → ℂ) (g : T × V → ℂ) (hfg : ∀ w, f w = g (e w))
    (Act : T × V → Matrix n n ℂ) (Q : T → Matrix n n ℂ)
    (hQ : ∀ p t, Q p * Q t = if p = t then Q p else 0)
    (hout : ∀ p v, Q p * Act (p,v) = Act (p,v)) (t : T) :
    Q t * (∑ w, f w • Act (e w)) = ∑ v, g (t,v) • Act (t,v) := by
  have e1 : ∑ w, f w • Act (e w) = ∑ x, g x • Act x :=
    (Finset.sum_congr rfl fun w _ => by rw [hfg w]).trans (Equiv.sum_comp e (fun x => g x • Act x))
  rw [e1, Fintype.sum_prod_type, Matrix.mul_sum, Fintype.sum_eq_single t]
  · simp only [Matrix.mul_sum, Matrix.mul_smul, hout]
  · intro p hp
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.mul_smul, ← hout p v, ← Matrix.mul_assoc, hQ, ite_eq_right (Ne.symm hp),
      Matrix.zero_mul, smul_zero]

/-- Conjugating a factorisation `Q S = C` by a coisometry `U` gives `U (Uᴴ Q U)(Uᴴ S U) = C U`. -/
theorem output_conj {n : Type} [Fintype n] [DecidableEq n] (U S C Q : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) (h : Q * S = C) :
    U * (Uᴴ * Q * U) * (Uᴴ * S * U) = C * U := by
  calc
    _ = (U * Uᴴ) * Q * (U * Uᴴ) * S * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one, h]

/-- If `A * P * S = Cm * A`, then the same identity holds for the submatrices along `n × Unit → n`,
    with `S` and `Cm` both scaled by `r`. -/
theorem output_submatrix_fst {n : Type} [Fintype n] [DecidableEq n] (A S Cm P : Matrix n n ℂ) (r : ℂ)
    (h : A * P * S = Cm * A) :
    A.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) *
        P.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) *
        (r • S.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n)) =
      (r • Cm.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n)) *
        A.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) := by
  have hbij : Function.Bijective (Prod.fst : n × Unit → n) := (Equiv.prodPUnit n).bijective
  rw [Matrix.mul_smul, Matrix.smul_mul, ← submatrix_fst_mul3, ← Matrix.submatrix_mul _ _ _ Prod.fst _ hbij, h]

/-- If `P * S = Cm`, then `1 * P' * (r • S') = (r • Cm') * 1` for the submatrices `P'`, `S'`, `Cm'`
    along `n × Unit → n`. -/
theorem output_submatrix_fst_one {n : Type} [Fintype n] [DecidableEq n] (S Cm P : Matrix n n ℂ) (r : ℂ)
    (h : P * S = Cm) :
    (1 : Matrix (n × Unit) (n × Unit) ℂ) *
        P.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) *
        (r • S.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n)) =
      (r • Cm.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n)) * 1 := by
  have hbij : Function.Bijective (Prod.fst : n × Unit → n) := (Equiv.prodPUnit n).bijective
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, ← Matrix.submatrix_mul _ _ _ Prod.fst _ hbij, h]

namespace RNatCell

open scoped Notation.cSY Notation.HostY Notation.LObjY Notation.AlphY Notation.EActY Notation.YB Notation.CBaseY
  Notation.HB Notation.wT Notation.Eb Notation.Rb_2 Notation.cw Notation.dW_3 Notation.PbS Notation.eWv Notation.QvZ

section Letter

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

variable (hcup : cupWire Y ∈ (EActY).actual) (hv : [dW] = cellWord Y N R' X (Eb) (wT))
  (hu : List.append (((AlphY).rword (HostY).obj).map (cw)) [dW] = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))

/-- The pin block of the centre cuts the sum of the centre turn actions to the terms of the pin `t`. -/
theorem headPin_output_zero (t : oneSlotPt S) {Lc : RNatSort → LeftOpenedCode S}
    (hw : (cellCodes Y Lc RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    (Kc : Codes.FrobCode) (emb : Matrix (openedIdx S (cellCodes Y Lc RNatSort.centre).word) Kc.H ℂ)
    (c : (zWordCode Y).codeR.H → Kc.H) (hemb : ∀ w h', emb w (c h') = (zWordCode Y).embR (wordCastAt Y hw w) h')
    (h' : (zWordCode Y).codeR.H) :
    cellWvPinBlock Y (cellPairPt S) t *
      (∑ w, emb w (c h') • centreTurnAct Y κ (zWordCode Y).eOf (wordCastAt Y hw w)) =
      ∑ v, (zWordCode Y).embR (t, v) h' • centreTurnAct Y κ (zWordCode Y).eOf (t, v) :=
  pin_sum_of_output (wordCastAt Y hw) (fun w => emb w (c h')) (fun x => (zWordCode Y).embR x h')
    (fun w => hemb w h') (centreTurnAct Y κ (zWordCode Y).eOf) (cellWvPinBlock Y (cellPairPt S))
    (cellWvPinBlock_orth Y) (centreTurnAct_out Y (zWordCode Y).he κ) t

/-- On the other shore, the pin block of the centre cuts the conjugated sum of the centre turn actions to the terms of
the pin `t`, conjugated by the right head source. -/
theorem headPin_output_one (M : pair.ShoreMatrices C finite S.charts) (t : oneSlotPt S)
    {Lc : RNatSort → LeftOpenedCode S}
    (hw : (cellCodes Y Lc RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    (Kc : Codes.FrobCode) (emb : Matrix (openedIdx S (cellCodes Y Lc RNatSort.centre).word) Kc.H ℂ)
    (c : (zWordCode Y).codeR.H → Kc.H) (hemb : ∀ w h', emb w (c h') = (zWordCode Y).embR (wordCastAt Y hw w) h')
    (h' : (zWordCode Y).codeR.H) :
    rightHeadSrc (D := D) (period := period) *
        ((rightHeadSrc (D := D) (period := period))ᴴ * cellWvPinBlock Y (cellPairPt S) t *
          rightHeadSrc (D := D) (period := period)) *
        (∑ w, emb w (c h') • ((rightHeadSrc (D := D) (period := period))ᴴ *
          centreTurnAct Y κ (zWordCode Y).eOf (wordCastAt Y hw w) * rightHeadSrc (D := D) (period := period))) =
      (∑ v, (zWordCode Y).embR (t, v) h' • centreTurnAct Y κ (zWordCode Y).eOf (t, v)) *
          rightHeadSrc (D := D) (period := period) :=
  (congrArg (fun Z => rightHeadSrc (D := D) (period := period) *
      ((rightHeadSrc (D := D) (period := period))ᴴ * cellWvPinBlock Y (cellPairPt S) t *
        rightHeadSrc (D := D) (period := period)) * Z)
    (sum_smul_conj (rightHeadSrc (D := D) (period := period)) (fun w => emb w (c h'))
      (fun w => centreTurnAct Y κ (zWordCode Y).eOf (wordCastAt Y hw w)))).trans
  (output_conj (rightHeadSrc (D := D) (period := period))
    (∑ w, emb w (c h') • centreTurnAct Y κ (zWordCode Y).eOf (wordCastAt Y hw w))
    (∑ v, (zWordCode Y).embR (t, v) h' • centreTurnAct Y κ (zWordCode Y).eOf (t, v))
    (cellWvPinBlock Y (cellPairPt S) t) (srcMat_unitary M _)
    (headPin_output_zero Y t hw κ Kc emb c hemb h'))

include hcup in
/-- The column of the centre at a pin is the output reading of the slices on the head pin block, scaled by the turned
cell scale. -/
theorem headPin_output_letter (M : pair.ShoreMatrices C finite S.charts) (t : oneSlotPt S)
    {Lc : RNatSort → LeftOpenedCode S}
    (hw : (cellCodes Y Lc RNatSort.centre).word = keptWord Y (HostY).obj)
    (Kc : Codes.FrobCode) (emb : Matrix (openedIdx S (cellCodes Y Lc RNatSort.centre).word) Kc.H ℂ)
    (c : (zWordCode Y).codeR.H → Kc.H) (hemb : ∀ w h', emb w (c h') = (zWordCode Y).embR (wordCastAt Y hw w) h')
    (b : Fin 2) (A : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (hA : A = if b = 0 then 1 else
      Matrix.of fun a a' : WordIdx (Rb).letterDim [dW] => rightHeadSrc (D := D) (period := period) a.1 a'.1)
    (h' : (zWordCode Y).codeR.H) :
    A * (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
        (headPinBlock Y b t).submatrix (Prod.fst : Fin q × Unit → Fin q) (Prod.fst : Fin q × Unit → Fin q)) *
      (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
        (X.L.complexEmbedding (cellBlockRoot Y X))⁻¹ •
          (Codes.openedVec emb (centreHeadAct hw (za Y / (cSY)) (zWordCode Y).eOf b) (c h')).submatrix
            (Prod.fst : Fin q × Unit → Fin q) (Prod.fst : Fin q × Unit → Fin q)) =
    (X.L.complexEmbedding (cellTurnedScale Y X) • (QvZ) h' t) * A := by
  have hQ := cellQv_turnCol_root Y N R' X E hcup hv hu (zWordCode Y) (turnedClassCount_ne (pair := pair)) t h'
  refine Eq.trans ?_ (congrArg (· * A) hQ.symm)
  match b, hA with
  | 0, hA =>
    have hA1 : A = 1 := hA.trans rfl
    subst hA1
    have h0 := headPin_output_zero Y t hw (za Y / (cSY)) Kc emb c hemb h'
    have ho : Codes.openedVec emb (centreHeadAct hw (za Y / (cSY)) (zWordCode Y).eOf 0) (c h') =
        ∑ w, emb w (c h') • centreTurnAct Y (za Y / (cSY)) (zWordCode Y).eOf (wordCastAt Y hw w) := rfl
    have h1 := (congrArg (cellWvPinBlock Y (cellPairPt S) t * ·) ho).trans h0
    exact output_submatrix_fst_one _ _ _ (X.L.complexEmbedding (cellBlockRoot Y X))⁻¹ h1
  | 1, hA =>
    have hA1 : A = (rightHeadSrc (D := D) (period := period)).submatrix (Prod.fst : Fin q × Unit → Fin q)
        (Prod.fst : Fin q × Unit → Fin q) := hA.trans rfl
    subst hA1
    have h0 := headPin_output_one Y M t hw (za Y / (cSY)) Kc emb c hemb h'
    have ho : Codes.openedVec emb (centreHeadAct hw (za Y / (cSY)) (zWordCode Y).eOf 1) (c h') =
        ∑ w, emb w (c h') • ((rightHeadSrc (D := D) (period := period))ᴴ *
          centreTurnAct Y (za Y / (cSY)) (zWordCode Y).eOf (wordCastAt Y hw w) *
            rightHeadSrc (D := D) (period := period)) := rfl
    have h1 := (congrArg (fun Mx => rightHeadSrc (D := D) (period := period) *
      ((rightHeadSrc (D := D) (period := period))ᴴ * cellWvPinBlock Y (cellPairPt S) t *
        rightHeadSrc (D := D) (period := period)) * Mx) ho).trans h0
    exact output_submatrix_fst _ _ _ _ (X.L.complexEmbedding (cellBlockRoot Y X))⁻¹ h1

end Letter

end RNatCell

end SymPlGH.Evaluation.Odd.Record
