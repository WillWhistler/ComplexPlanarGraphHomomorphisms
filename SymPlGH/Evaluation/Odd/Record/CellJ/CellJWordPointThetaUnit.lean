module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitAtCell
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPinUnit
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeSep
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKillsW
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn
public import SymPlGH.Evaluation.Odd.Codes.PairMidSliceUnit
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSupportUnit
public import SymPlGH.Evaluation.Odd.Chains.PtReadPosFix
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit law of the action by places of a code on the word of two host letters (Lemma 15.17)

Lemma 15.17 (the unit `ι ⊗ ι` of `J`), Lemma 15.17.

For a code on the word of two host letters with unit `λ⁻¹ (ι ⊗ ι)`, `ι` the unit of the host on the two probe letters,
the action of its opened coordinates by the legs of the chart of the host letters on the wire twin, scaled by `s`, has
the unit law `Σ_h η_h Θ_h = 1` as soon as `b s c_S² = 1`, `b` the scale of the unit of the code
(`jWordCode_pointTheta_unit`):

* the unit read at the copied pin is a sum over the pins of products of the two factors of `ι ⊗ ι` (`embR_unitPair`);
* the left leg of the chart on the wire twin reads as the left leg of the chart on the probe letters
  (`cellMidL_legL_chartL`), whose blocks are cut by the blocks of the identity of the host letters, so it kills the
  factors at the pins other than the copied one (`cellMidL_unitLegL_kill`, `hostPinCuts`);
* at the copied pin the first factor is fixed by the passage of the pins past the wire twin, since the position of the
  cell acts on a state from either side alike (`unitLegR_hostLetterUnit_pair`), and the two factors are the unit of
  the host on the wire twin, read through the realizations of the probes (`pairReadAll_hostWireUnit`);
* the legs are unital there (`jHostChartW_supportLeg_unit`, `jHostChartW_legL_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **A map whose reading commutes with the position at the copied point is fixed by the cut** (Section 15): if
`pL f = f pR`, `pL` reads as the identity and `pR` as the cut at `t₀`, the cut fixes the reading of `f` at `t₀`. -/
theorem rd_fix_of_pos_comm_map {Z X : C} {f : Z ⟶ X} {pL : Z ⟶ Z} {pR : X ⟶ X} (hf : K.act f) (hL : K.act pL)
    (hR : K.act pR) (hcomm : pL ≫ f = f ≫ pR) (t₀ : K.Pt)
    (hLr : ∀ y y', K.rd pL (t₀, y) (t₀, y') = if y = y' then 1 else 0)
    (hRr : ∀ y y', K.rd pR (t₀, y) (t₀, y') = K.passCut X t₀ t₀ y y') (a : K.ι X) (b : K.ι Z) :
    ∑ c, K.passCut X t₀ t₀ a c * K.rd f (t₀, c) (t₀, b) = K.rd f (t₀, a) (t₀, b) := by
  have e : K.rd (pL ≫ f) (t₀, a) (t₀, b) = K.rd (f ≫ pR) (t₀, a) (t₀, b) := by rw [hcomm]
  rw [K.rd_comp_pt hL hf, K.rd_comp_pt hf hR] at e
  simp only [hLr, hRr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e.symm

end PtRead

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF

/-! ### The realizations of the probes in the readings -/

/-- The realizations of the two probes followed by the realization of their wire twin: the realization of the two
probe letters. -/
theorem rincl_probe : inclTF ≫ (AlphY).rincl (XW) = (AlphY).rincl (probeLetters) :=
  ((congrArg (inclTF ≫ ·) (rincl_jRealWord_pair Y)).trans (comp_idTensor_comp (inclTF)
    ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv)).trans (rincl_probeLetters Y).symm

/-- **The unit of the host on the wire twin realizes as the unit on the probe letters.** -/
theorem realize_hostWireUnit :
    (AlphY).realize (hostWireUnit Y).hom = (AlphY).realize (hostLetterUnit (Y := Y)).hom := by
  show (EDagY).adjoint ((AlphY).rincl (𝟙_ _)) ≫ ((hostLetterUnit (Y := Y)).hom ≫ inclTF) ≫ (AlphY).rincl (XW) =
    (EDagY).adjoint ((AlphY).rincl (𝟙_ _)) ≫ (hostLetterUnit (Y := Y)).hom ≫ (AlphY).rincl (probeLetters)
  have e := rincl_probe Y
  exact congrArg (fun z => (EDagY).adjoint ((AlphY).rincl (𝟙_ _)) ≫ z)
    ((Category.assoc _ _ _).trans (congrArg (fun z => (hostLetterUnit (Y := Y)).hom ≫ z) e))

/-- **The unit of the host on the wire twin reads as the unit on the probe letters** (Lemma 15.17). -/
theorem pairReadAll_hostWireUnit : pairReadAll Y (hostWireUnit Y) = pairReadAll Y (hostLetterUnit (Y := Y)) := by
  unfold pairReadAll cellLastRead
  conv_lhs => rw [realize_hostWireUnit Y]
  rfl

/-- **The left leg of the chart on the probe letters realizes as the left leg of the chart on the wire twin.** -/
theorem realize_legL_chartL :
    (AlphY).realize (cellLegL Y Y.jHostChartL).hom = (AlphY).realize (cellLegL Y Y.jHostChartW).hom := by
  have hW : cellWireWords Y (cellW Y) := rfl
  have eL : (AlphY).realize (Y.jHostChartL ▷ cellW Y).hom =
      ((ExtCY).appendIso ((AlphY).rword (probeLetters)) ((AlphY).rword (cellW Y))).hom ≫
        ((AlphY).realize Y.jHostChartL.hom ▷ (ExtCY).wordObj ((AlphY).rword (cellW Y))) ≫
          ((ExtCY).appendIso ((AlphY).rword (cellW Y ⊗ cellWv Y)) ((AlphY).rword (cellW Y))).inv :=
    realize_whiskerRight_of_rproj (AlphY) (rproj_wire Y hW) Y.jHostChartL.hom
  have eW : (AlphY).realize (Y.jHostChartW ▷ cellW Y).hom =
      ((ExtCY).appendIso ((AlphY).rword (XW)) ((AlphY).rword (cellW Y))).hom ≫
        ((AlphY).realize Y.jHostChartW.hom ▷ (ExtCY).wordObj ((AlphY).rword (cellW Y))) ≫
          ((ExtCY).appendIso ((AlphY).rword (cellW Y ⊗ cellWv Y)) ((AlphY).rword (cellW Y))).inv :=
    realize_whiskerRight_of_rproj (AlphY) (rproj_wire Y hW) Y.jHostChartW.hom
  have hc1 : (AlphY).realize (cellLegL Y Y.jHostChartL).hom = (AlphY).realize (Y.jHostChartL ▷ cellW Y).hom ≫
      (AlphY).realize ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫
        cellPosL Y).hom :=
    Detectors.Alpha.Realized.realize_comp (AlphY) (Y.jHostChartL ▷ cellW Y).hom
      ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫ cellPosL Y).hom
  have hc2 : (AlphY).realize (cellLegL Y Y.jHostChartW).hom = (AlphY).realize (Y.jHostChartW ▷ cellW Y).hom ≫
      (AlphY).realize ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫
        cellPosL Y).hom :=
    Detectors.Alpha.Realized.realize_comp (AlphY) (Y.jHostChartW ▷ cellW Y).hom
      ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫ cellPosL Y).hom
  have eC := realize_jHostChartW Y
  refine (hc1.trans (congrArg (· ≫ (AlphY).realize ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫
    (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫ cellPosL Y).hom) eL)).trans ?_
  refine Eq.trans ?_ (hc2.trans (congrArg (· ≫ (AlphY).realize ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫
    (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫ cellPosL Y).hom) eW)).symm
  exact congrArg (fun z => (((ExtCY).appendIso ((AlphY).rword (XW)) ((AlphY).rword (cellW Y))).hom ≫
      (z ▷ (ExtCY).wordObj ((AlphY).rword (cellW Y))) ≫
        ((ExtCY).appendIso ((AlphY).rword (cellW Y ⊗ cellWv Y)) ((AlphY).rword (cellW Y))).inv) ≫
      (AlphY).realize ((α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫
        cellPosL Y).hom) eC.symm

/-- **The left leg of the chart on the probe letters reads as the left leg of the chart on the wire twin.** -/
theorem pairReadAll_legL_chartL :
    pairReadAll Y (cellLegL Y Y.jHostChartL) = pairReadAll Y (cellLegL Y Y.jHostChartW) := by
  unfold pairReadAll cellLastRead
  conv_lhs => rw [realize_legL_chartL Y]
  rfl

/-- **The left leg of the chart on the probe letters acts as the left leg of the chart on the wire twin.** -/
theorem cellMidL_legL_chartL (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    cellMidL Y (cellLegL Y Y.jHostChartL) b = cellMidL Y (cellLegL Y Y.jHostChartW) b := by
  ext x' x
  exact congrFun (congrFun (pairReadAll_legL_chartL Y) _) _

/-! ### The two factors of the unit at the copied pin -/

/-- **The second factor of the unit `λ⁻¹ (ι ⊗ ι)` at the copied pin is the unit of the host on the wire twin.** -/
theorem unitLegL_hostLetterUnit (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    unitLegL Y (hostLetterUnit (Y := Y)) (cellPairPt S) b = pairStateBlock Y (hostWireUnit Y) b :=
  (congrFun (congrFun (pairReadAll_hostWireUnit Y) _) _).symm

/-- The block of the passage of the pins past the wire twin at the copied pin is its cut. -/
theorem cellPairPassMat_block_eq_passCut (a a' : Fine.wordTy (YB) ((CBaseY) (XW))) :
    passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a a' =
      (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) a a' := by
  have hc := cellPairPassMat_checkerboard Y (XW)
  have hB : (passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S))ᴴ *
      passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) =
        passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) := by
    have h1 := (hc.hermitian (cellPairPt S) (cellPairPt S)).eq
    have h2 := (hc.idempotent (cellPairPt S) (cellPairPt S)).eq
    exact (congrArg (· * passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S)) h1).trans h2
  have e := congrFun (congrFun hB a) a'
  rw [Matrix.mul_apply] at e
  refine e.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Matrix.conjTranspose_apply]
  rfl

/-- **The position of the cell acting on the unit of the host on the wire twin from the left end is acting from the
right end** (a state). -/
theorem unitLeft_hostWireUnit :
    unitLeft (cellPosAW Y) (𝟙_ _) ≫ hostWireUnit Y = hostWireUnit Y ≫ unitRight (cellPosAW Y) (XW) :=
  (unitLeft_natural (cellPosAW Y) (hostWireUnit Y)).trans
    (comp_unitLeft_eq_comp_unitRight (cellPosAW Y) (hostWireUnit Y))

/-- **The first factor of the unit `λ⁻¹ (ι ⊗ ι)` at the copied pin, passed back to it, is the unit of the host on the
wire twin** (Section 15): the cut of the points returning past the wire twin fixes the unit read at the
copied pin, since the position acts on a state from either side alike. -/
theorem unitLegR_hostLetterUnit_pair (a : Fine.wordTy (YB) ((CBaseY) (XW))) :
    unitLegR Y (hostLetterUnit (Y := Y)) (cellPairPt S) (cellPairPt S) a = pairStateBlock Y (hostWireUnit Y) a := by
  have hX : cellWireWords Y (XW) := jHostWire_wire Y
  have hli : (λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv.hom ∈ (EActY).actual :=
    ChainData.leftUnitor_inv_actual (act := EActY) _
  have hri : (ρ_ (XW)).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (XW)))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have hL : (unitLeft (cellPosAW Y) (𝟙_ (Detectors.Alpha.AWords (LObjY)))).hom ∈ (EActY).actual :=
    (EActY).comp_mem hli ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellPosAW_actual Y))
      ((EActY).leftUnitor_mem _))
  have hR : (unitRight (cellPosAW Y) (XW)).hom ∈ (EActY).actual :=
    (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
      ((EActY).rightUnitor_mem _))
  have hfix := (cellPtRead Y).rd_fix_of_pos_comm_map (hostWireUnit_actual Y) hL hR (unitLeft_hostWireUnit Y)
    (cellPairPt S) (rd_unitLeft_cellPosAW Y trivial) (rd_unitRight_cellPosAW Y hX) a ()
  have hr : (cellPtRead Y).rd (hostWireUnit Y) = pairReadAll Y (hostLetterUnit (Y := Y)) :=
    pairReadAll_hostWireUnit Y
  rw [hr] at hfix
  change ∑ a', passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a a' *
      pairReadAll Y (hostLetterUnit (Y := Y)) (cellPairPt S, a') (cellPairPt S, ()) =
    pairReadAll Y (hostWireUnit Y) (cellPairPt S, a) (cellPairPt S, ())
  refine (Finset.sum_congr rfl fun a' _ => congrArg (fun z => z * pairReadAll Y (hostLetterUnit (Y := Y))
    (cellPairPt S, a') (cellPairPt S, ())) (cellPairPassMat_block_eq_passCut Y a a')).trans (hfix.trans ?_)
  exact (congrFun (congrFun (pairReadAll_hostWireUnit Y) _) _).symm

/-! ### The unit law -/

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The unit law of the action of a code on the word of two host letters by the scaled legs of the chart on the wire
twin** (Lemma 15.17): for a code with unit `λ⁻¹ (ι ⊗ ι)` and scale `b` of its unit, an opening whose
coordinates and points are those of the code on its range, and `b s c_S² = 1`, the passed partitions of the action by
`s` times the legs of the chart on the wire twin sum to `1` under the unit. -/
theorem jWordCode_pointTheta_unit (hχ : Y.jHostChartW.hom ∈ (EActY).actual) {e : Y.jWord ⟶ Y.jWord}
    {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord} {u : 𝟙_ _ ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u)
    (hu₀ : u = (λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫
      (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (O : CodeOpening N J X) (j : Fin 2)
    (σ : X ≃ openedIdx S (keptWord Y Y.jWord)) (τ : (N.family.code (Sum.inr J)).H ≃ K.codeR.H)
    (hemb : ∀ x y, O.emb x y = K.embR (σ x) (τ y))
    (hη : ∀ y, (N.family.code (Sum.inr J)).η y () = K.codeR.η (τ y) ()) (s : ℂ)
    (hs : K.b * s * ((cSY) * (cSY)) = 1) :
    ∑ h, (N.family.code (Sum.inr J)).η h () • O.pointTheta j (fun w => s • cellPinAct Y
      (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (Equiv.cast (congrArg (openedIdx S) hw) (σ w))) h = 1 := by
  have hc : (cSY) ≠ 0 := hostChartScale_ne_zero Y
  have hfl : (hostLetterUnit (Y := Y)).hom ∈ (EActY).actual := hostLetterUnit_actual
  have hχL : Y.jHostChartL.hom ∈ (EActY).actual := jHostChartL_actual_of_W Y hχ
  let E : X ≃ (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (XW))) × Fine.wordTy (YB) ((CBaseY) (XW)) :=
    (σ.trans (cellPinProdE Y hw)).trans (Equiv.prodAssoc _ _ _).symm
  let R : Fine.wordTy (YB) ((CBaseY) (XW)) → Matrix (Fin q) (Fin q) ℂ :=
    fun a => s • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a
  let L : Fine.wordTy (YB) ((CBaseY) (XW)) → Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
    fun b => cellMidL Y (cellLegL Y Y.jHostChartW) b
  let u₁ : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ :=
    fun x a => (K.b * (cSY)) * unitLegR Y (hostLetterUnit (Y := Y)) (cellPairPt S) x a
  let u₂ : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ :=
    fun x b => (cSY)⁻¹ * unitLegL Y (hostLetterUnit (Y := Y)) x b
  have hA : ∀ w, (fun w => s • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (Equiv.cast (congrArg (openedIdx S) hw) (σ w))) w =
      if (E w).1.1 = cellPairPt S then R (E w).1.2 ⊗ₖ L (E w).2 else 0 := by
    intro w
    have e0 := cellPinAct_prodE_of_legSupport Y hw (jRealWord_pair_wire Y) (jRealWord_pair_wire Y)
      (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
      (cellMidR_legR_jHostChartW Y hχ) (cellPinProdE Y hw (σ w))
    simp only [Equiv.symm_apply_apply] at e0
    change s • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (Equiv.cast (congrArg (openedIdx S) hw) (σ w)) = if (cellPinProdE Y hw (σ w)).1 = cellPairPt S then
      (s • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) (cellPinProdE Y hw (σ w)).2.1) ⊗ₖ
        cellMidL Y (cellLegL Y Y.jHostChartW) (cellPinProdE Y hw (σ w)).2.2 else 0
    rw [e0]
    split_ifs
    · rw [Matrix.smul_kronecker]
    · exact smul_zero _
  have hu : ∀ a b, ∑ y, O.emb (E.symm ((cellPairPt S, a), b)) y * (N.family.code (Sum.inr J)).η y () =
      ∑ x, u₁ x a * u₂ x b := by
    intro a b
    have h1 := jWord_prodE_coord Y hw (cellPairPt S) a b
    have hr : σ (E.symm ((cellPairPt S, a), b)) =
        ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
          (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b) := by
      have hσ : σ (E.symm ((cellPairPt S, a), b)) = (cellPinProdE Y hw).symm (cellPairPt S, (a, b)) := by
        simp [E]
      rw [Equiv.eq_symm_apply, hσ]
      exact h1
    have e1 : ∑ y, O.emb (E.symm ((cellPairPt S, a), b)) y * (N.family.code (Sum.inr J)).η y () =
        ∑ g, K.embR (σ (E.symm ((cellPairPt S, a), b))) g * K.codeR.η g () := by
      simp only [hemb, hη]
      exact Equiv.sum_comp τ (fun g => K.embR (σ (E.symm ((cellPairPt S, a), b))) g * K.codeR.η g ())
    have e2 := K.embR_unitPair hfl hfl hu₀ (cellPairPt S) a b
    rw [e1, hr]
    refine e2.trans (Finset.sum_congr rfl fun x _ => ?_)
    simp only [u₁, u₂]
    have hci := mul_inv_cancel₀ hc
    calc K.b * unitLegR Y (hostLetterUnit (Y := Y)) (cellPairPt S) x a * unitLegL Y (hostLetterUnit (Y := Y)) x b
        = K.b * unitLegR Y (hostLetterUnit (Y := Y)) (cellPairPt S) x a *
            unitLegL Y (hostLetterUnit (Y := Y)) x b * ((cSY) * (cSY)⁻¹) := by rw [hci, mul_one]
      _ = _ := by ring
  have hL₀ : ∀ x, x ≠ cellPairPt S → ∑ b, u₂ x b • L b = 0 := by
    intro x hx
    have k := cellMidL_unitLegL_kill Y hfl (cellLegL_actual Y hχL) Y.hostPinCuts hx
    simp only [u₂, L, ← cellMidL_legL_chartL Y, ← smul_smul, ← Finset.smul_sum]
    exact (congrArg (fun M => (cSY)⁻¹ • M) k).trans (smul_zero _)
  have hR : ∑ a, u₁ (cellPairPt S) a • R a = 1 := by
    have e : ∀ a, u₁ (cellPairPt S) a • R a = (K.b * s * ((cSY) * (cSY))) •
        (((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) a) •
          supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a) := fun a => by
      simp only [u₁, R, unitLegR_hostLetterUnit_pair Y, smul_smul]
      first | refine congrArg (fun t => t • _) ?_ | congr 1
      field_simp
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.smul_sum, jHostChartW_supportLeg_unit Y hχ, hs, one_smul]
  have hL : ∑ b, u₂ (cellPairPt S) b • L b = 1 := by
    simp only [u₂, L, unitLegL_hostLetterUnit Y]
    exact jHostChartW_legL_unit Y hχ
  exact coordMidSlice_unit_of_support_sum ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) O.emb E
    (cellPairPt S) R L _ hA (fun h => (N.family.code (Sum.inr J)).η h ()) u₁ u₂
    (passageBlock_unit_of_passLaws ((pairFirstCarrier period N.V' N.W' j).laws (Sum.inr J))) hu hL₀ hR hL

end RNatCell

end SymPlGH.Evaluation.Odd.Record
