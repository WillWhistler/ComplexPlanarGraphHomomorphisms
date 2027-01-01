module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDPinCutEG
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDPinCutShape
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleSummand
public import SymPlGH.Evaluation.Odd.Record.SortedSummandFixGen
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellIdSlotSpan
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The rule at the cut caps for every member of the bend frame placement (Lemma 15.17)

Lemma 15.17 (A is an actual supported object in a word), Lemma 15.17.

The merged projection `1 ⊗ Dm` of the copy words of `Sw''` fixes the regular compression of the whole presentation,
so it fixes the summand of the pairs of the lift of every `G` (`summand_fix_of_compress`); the summand carried by
`(pin ⊗ 1) Dm` is then the summand carried by the pins alone, whose raw merged map is a member
(`cellPin_raw_mem` with `Dm = 1`), and `copyPairsSummand_rule_proj_summand` applies.

* `summand_eq_of_fix`, `summand_zero_of_conj`: the matrix algebra of the two carriers of the summand;
* `cellPin_EG_gen`: **the premise `hEG` for every member `G`**;
* `cellPinCopy_sortedRule_sortsLeftD_pinCut_gen`: **the rule at the word of the pins at the cut caps for every member
  `G` of the bend frame placement**, with `Sw'`, `Sw''` chosen by the rank of the codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.NYD Notation.eID_embD_etc Notation.DL Notation.AlphY Notation.Eb Notation.Rn_2 Notation.RLaws_2
  Notation.Rb_2 Notation.lawsb_2 Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY Notation.Xc
  Notation.Wv Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY
  Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY Notation.FJCY
  Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB Notation.XL_AD_etc Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.GW Notation.FId Notation.SwD_pD_etc Notation.V0 Notation.DbY
  Notation.PrX_NN_etc Notation.IPr_JwR

set_option hygiene false in
local notation "IJ" => adjoinedIota S.outer Y.O (Σ t, Cd.X (Sum.inr t)) Cd.newEnum

open scoped Notation.αS

set_option hygiene false in
local notation "AsS" => (show Matrix (S.outer.Tup (KB) × ((DL) × TAY)) Cd.frameCode.H ℂ from
  (IPr).submatrix (αS) id)

open scoped Notation.γS

section Plain

variable {K A A' Yv B B' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] [Fintype Yv] [DecidableEq Yv] [Fintype B] [Fintype B']

/-- **The summand carried by `P Dm` is the summand carried by `P`** when `Dm` is self-adjoint and fixes it. -/
theorem summand_eq_of_fix (Pm : Matrix A A' ℂ) (Dm : Matrix A' A' ℂ) (hDs : Dmᴴ = Dm)
    (Sm : Matrix (K × (A' × Yv)) (K × (A' × Yv)) ℂ)
    (hl : ((1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ))) * Sm = Sm)
    (hr : Sm * ((1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ))) = Sm) :
    ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * Dm) ⊗ₖ (1 : Matrix Yv Yv ℂ))) * Sm *
        ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * Dm) ⊗ₖ (1 : Matrix Yv Yv ℂ)))ᴴ =
      ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Yv Yv ℂ))) * Sm *
        ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Yv Yv ℂ)))ᴴ := by
  have hs : ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * Dm) ⊗ₖ (1 : Matrix Yv Yv ℂ))) =
      ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Yv Yv ℂ))) *
        ((1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ))) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  have hD : ((1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ)))ᴴ =
      (1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ)) := by
    simp only [conjTranspose_kronecker, conjTranspose_one, hDs]
  rw [hs, conjTranspose_mul, hD]
  calc _ = ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Yv Yv ℂ))) *
        (((1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ))) * Sm *
          ((1 : Matrix K K ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Yv Yv ℂ)))) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((Pm * (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Yv Yv ℂ)))ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl, hr]

/-- **A summand supported on `Wᴴ W` and carried to zero by `W` is zero.** -/
theorem summand_zero_of_conj (Wm : Matrix B B' ℂ) (Sm : Matrix B' B' ℂ) (hl : Wmᴴ * Wm * Sm = Sm)
    (hr : Sm * (Wmᴴ * Wm) = Sm) (h0 : Wm * Sm * Wmᴴ = 0) : Sm = 0 := by
  calc Sm = Wmᴴ * Wm * Sm * (Wmᴴ * Wm) := by rw [hl, hr]
    _ = Wmᴴ * (Wm * Sm * Wmᴴ) * Wm := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

end Plain

set_option maxHeartbeats 500000 in
include X E in
/-- **The premise `hEG` of the rule at the cut caps for every lift** (Section 15): the summand of the pairs
at `cB` of the lift of any `Gm` lies in the range of the realization of the word `U` of the pins beside the copy word
of `Sw'`; only the regular compression of the presentation enters (`merged_pin_fix_gen`). -/
theorem cellPin_EG_gen (V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cd.frameCode.H × Wv V) (Cd.frameCode.H × Wv V) ℂ)
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
    (Sw' Sw'' : (NYD).τ → Detectors.Alpha.AWords (LObjY))
    (hch : ∀ t, (Sw' t = (sc t).U ∧ Sw'' t = wireListWord Y ((AlphY).rword ((sc t).U))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword ((sc t).U)) ∧ Sw'' t = (sc t).U))
    (hw : ∀ a, ¬ Cd.RankZero a → ∃ l, Sw' a.1 = wireListWord Y l)
    (hwB : ∀ a, Cd.RankZero a → ∃ l, Sw'' a.1 = wireListWord Y l)
    (hV : (FCTY) FId[V0] = 1)
    (Dm : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)
    (hJ : ∑ cD, (mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ
          (1 : Matrix (TAY) (TAY) ℂ)) *
          pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw'' (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD) *
          (mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ =
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) :
    CopyRangeFixed Y (cellPinU Y (NYD) Sw' pD (c0) V) (copySummandRead Y
      (show Fine.wordTy (YB) (aWP) × Wv V ≃ Fine.wordTy (YB) ((FBaseY) (cellPinU Y (NYD) Sw' pD (c0) V)) from
        (cellPinUEquiv Y (NYD) (SwD) Sw' pD (c0) V
          (copyCellWord_rword_choice Y (SwD) Sw' (HC1)
            (newPairs Y (NYD) (c0)))).symm)
      {a // Cd.RankZero a} (Fintype.equivFin _)
      (isoWordConj VwAP (XS)) cB) := by
  have hr := copyCellWord_rword_choice Y (SwD) Sw' (HC1) (newPairs Y (NYD) (c0))
  have hκ : ((1 : ℂ) * ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)) ^
      pD ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (OddSupportPair.ShoreMatrices.wirePin_normSq_pos Y.M)).ne'))
  have hout := fun xp : PositionPair S.outer Y.O => midCut_merge_outer_literal S.outer Y.O
    (outerCodeFamily_cross_literal _ _ _ _) Y.M.L1 xp Y.M.refPin ((1 : ℂ) • Fine.coevDiag (Fin q))
  have hchain := fun cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O =>
    Y.M.wireCutChain_sortedTailMerge (Wt := TAY) (Yt := Wv V) Y.O 1 Cd.RankZero hout (pinWordEquiv Y pD) cD
  have ef : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      (fun i => (List.ofFn (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)).get
        (Fin.cast (List.length_ofFn (f := cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)).symm i)) =
        cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm := fun cD =>
      funext fun i => List.get_ofFn _ _
  have k : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      (PiU) * ChainOf (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm) =
      ChainOf (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm) * (PrX) := fun cD => by
    kernel_exact cellPin_id_mul_chain_fun Y (NYD) (SwD) Sw' (c0) V hr
      (List.ofFn (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)) List.length_ofFn
      (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm) (ef cD)
  have hPn : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O, (PiU) * (NN cD) = (NN cD) * (PrX) :=
    fun cD => mul_eq_mul_of_smul (k cD) (by kernel_exact hchain cD) hκ
  have hfix := fun (cB' : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
      (cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O) =>
    pinCopyJ_fix_copyPresent_sorted Y (NYD) (SwD) Sw' Sw'' hch (HC2) Cd.RankZero hwB (eID) (embD)
      (sortsLeftD_readFix Y hper sc kc Dd) cB cB' cD
  have hZ := sorted_present_fix S.outer Y.O Cd.RankZero
    (fun cD => pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw'' (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD)) Dm hJ
    (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr) (fun cB' cD => by kernel_exact hfix cB' cD)
  have hι := adjoinedIota_sorted S.outer Y.O Cd.RankZero
  have hAs := compress_sorted_eq (IJ) (IPr) _ _ _ hι
  have hchS : ∀ t, (Sw'' t = (sc t).U ∧ Sw' t = wireListWord Y ((AlphY).rword ((sc t).U))) ∨
      (Sw'' t = wireListWord Y ((AlphY).rword ((sc t).U)) ∧ Sw' t = (sc t).U) := fun t =>
    (hch t).elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  have hPX := pinCopyX_rtensor Y (NYD) (Cd := Cd) (SwD) Sw' V (HC1) hV (c0)
  have hT : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      (PiU) * Fine.rtensorMat (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))) *
        (mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)).submatrix
          (Equiv.prodAssoc _ _ (TAY)).symm id) (Wv V) =
      Fine.rtensorMat (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))) *
        (mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)).submatrix
          (Equiv.prodAssoc _ _ (TAY)).symm id) (Wv V) *
        Fine.rtensorMat (pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw' (HC1)
          (sortedJoin S.outer Y.O Cd.RankZero cB cD)) (Wv V) := fun cD => by
    have e1 := pinMerge_rtensor S.outer Y.O Cd.RankZero (W := TAY) (Y := Wv V) (dPinPow Y (Cd := Cd)) cD
    have e2 := pinCopyJ_sorted_eq_right Y (NYD) (Cd := Cd) (SwD) Sw' (HC1) Cd.RankZero cB hw cD (fun _ => cellPair₀ Y)
    have hQ := hPX.trans (congrArg (fun M => Fine.rtensorMat M (Wv V)) e2)
    kernel_exact comm_transport (hPn cD) e1 hQ
  have hPJ : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw' (HC1) (sortedJoin S.outer Y.O Cd.RankZero cB cD) *
        ((mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ *
          ((mergeCoord S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) cB ⊗ₖ
            (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
            (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr).submatrix (γS) id).submatrix
              (Equiv.prodAssoc _ _ _) id) =
      (mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ *
          ((mergeCoord S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) cB ⊗ₖ
            (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
            (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr).submatrix (γS) id).submatrix
              (Equiv.prodAssoc _ _ _) id := fun cD => by
    have hm := mergeCoord_sorted S.outer Y.O Cd.RankZero (sortedJoin S.outer Y.O Cd.RankZero cB cD)
    have e1 : (fun x : {a // Cd.RankZero a} => sortedJoin S.outer Y.O Cd.RankZero cB cD x.1) = cB :=
      funext fun x => by simp [sortedJoin, x.2]
    have e2 : (fun x : {a // ¬ Cd.RankZero a} => sortedJoin S.outer Y.O Cd.RankZero cB cD x.1) = cD :=
      funext fun x => by simp [sortedJoin, x.2]
    rw [e1, e2] at hm
    have ks := kron_adjoint_split (W := TAY) (sortedColEquiv Cd.RankZero (S.outer.X false × S.outer.X true) Y.O.k)
      _ _ _ hm (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr)
    have f := pinCopyJ_fix_copyPresent Y (NYD) (SwD) Sw'' Sw' hchS (HC1) (eID) (embD)
      (sortedJoin S.outer Y.O Cd.RankZero cB cD) (sortsLeftD_readFix Y hper sc kc Dd)
    have f0 : pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw' (HC1) (sortedJoin S.outer Y.O Cd.RankZero cB cD) *
        ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (sortedEnum Cd.RankZero)
          (sortedJoin S.outer Y.O Cd.RankZero cB cD) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ *
          (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr)) =
        (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (sortedEnum Cd.RankZero)
          (sortedJoin S.outer Y.O Cd.RankZero cB cD) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ *
          (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr) := by
      kernel_exact f
    kernel_exact fix_transport f0 ks
  have hmain := merged_pin_fix_gen (PiU) _ _ _ (mergeCoord_sum S.outer Y.O {a // ¬ Cd.RankZero a}
    (Fintype.equivFin _)) (dPinPow Y (Cd := Cd)) Dm _ _ hAs hZ _ hPJ hT
  have hXS : XS = ((AsS) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)) * Gm *
      ((AsS) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))ᴴ := by
    kernel_exact lift_eq (Y := Wv V) (IPr) Gm (αS)
  have k2 := conj_summand_pairs S.outer Y.O (Y := Wv V) {a // Cd.RankZero a} (Fintype.equivFin _) (VwAP)
    (AsS) Gm cB
  have hS := (congrArg (fun Xm => pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
    (isoWordConj VwAP Xm) cB) hXS).trans k2
  have fin := copyRangeFixed_of_fix Y (cellPinUEquiv Y (NYD) (SwD) Sw' pD (c0) V hr).symm _ hmain _ _ hS
  kernel_exact fin

open scoped Notation.CTY

set_option maxHeartbeats 1350000 in
include X E in
/-- **The rule at the word of the pins at the cut caps for every member `G` of the bend frame placement**
(Lemma 15.17): with the words `Sw'`, `Sw''` chosen by the rank of the codes and `Dm` from
`exists_pinCopyDm`, the merged projection fixes the summand of the pairs of the lift (`summand_fix_of_compress`), so
the summand carried by `(pin ⊗ 1) Dm` is the summand carried by the pins, whose raw merged map is a member
(`cellPin_raw_mem` at `Dm = 1`); `copyPairsSummand_rule_proj_summand` gives the rule, with `hEG` from
`cellPin_EG_gen`. -/
theorem strandPinCopy_sortedRule_sortsLeftD_pinCut_gen (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z)
    (hpin : ∀ cs : List (Fin (FExtY).hL × Fin (FExtY).hR), (ρ_ Z).inv ≫ (Z ◁ copyPinState Y cs) ≫ p (copyPinWord Y cs) =
      (λ_ Z).inv ≫ (copyPinState Y cs ▷ Z) ≫ (copyPinWord Y cs ◁ ec))
    (habs : ∀ W : Detectors.Alpha.AWords (FObjY), (ec ▷ W) ≫ p W = p W)
    (Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop)
    (hP : ∀ {T : List Bool} {B : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, B ∈ (FActY).actual → ∀ t : ℂ,
      (t • B) ≫ (t • B) = t • B → Pn (t • B))
    (hnat : ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), Pn ((FAlphY).realize f.hom) →
      (Z ◁ f) ≫ p U = p U ≫ (f ▷ Z))
    (V : Detectors.Alpha.AWords (LObjY))
    {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd V)) (Fin k' × WordIdx (Rn).letterDim (cwd V)) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd V)) (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd V)) ℂ}
    (hG : FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd V))) R'.ι Jm G)
    (Gm : Matrix (Cd.frameCode.H × Wv V) (Cd.frameCode.H × Wv V) ℂ)
    (hGm : Gm = G.submatrix ((Equiv.refl _).prodCongr (cwe V).symm) ((Equiv.refl _).prodCongr (cwe V).symm))
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
    (hGV : strandGV Y A V (g V) =
      (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) V).symm.prodCongr
          (eZ).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((eZ).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) V).symm)))
    (htens : CopyPassesTensor Y (Z := Z) (p))
    (hrange : ∀ (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w'),
      (FAlphY).RangeIn w w' h → p w = (Z ◁ rwordCmp Y w w' h) ≫
        p w' ≫ (rwordCmp Y w' w h.symm ▷ Z))
    (hV : (FCTY) FId[V0] = 1) (hVu : (FAlphY).rproj (V0) = 𝟙 _)
    [Nonempty (Fin Y.O.k)] [Nonempty (Wv V)]
    (hS : ((cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).bendWireFramePlacement R' Y.xfer Y.roots C
      Y.conj Y.keep X E false).ShapeMem (.prod .ref (.word (cwd V))) (.prod .ref (.word (cwd V))) G) :
    sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y (NYD) (Cd := Cd) (fun t => (sc t).U) A g Z eZ p V) cB *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB) =
      (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) *
        sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y (NYD) (Cd := Cd) (fun t => (sc t).U) A g Z eZ p V) cB := by
  by_cases hG0 : G = 0
  · have hz : pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB = 0 := by
      subst hG0
      rw [hGm]
      simp [FrameChain.adjoinedLift, pairsSummand, pairsCompress]
    exact cable_comm_of_summand_zero _ _ _ hz hz
  obtain ⟨Sw', hSw'⟩ : ∃ f : (NYD).τ → Detectors.Alpha.AWords (LObjY), f = fun t =>
      if Cd.rank (Sum.inr t) = 0 then (sc t).U else wireListWord Y ((AlphY).rword ((sc t).U)) := ⟨_, rfl⟩
  obtain ⟨Sw'', hSw''⟩ : ∃ f : (NYD).τ → Detectors.Alpha.AWords (LObjY), f = fun t =>
      if Cd.rank (Sum.inr t) = 0 then wireListWord Y ((AlphY).rword ((sc t).U)) else (sc t).U := ⟨_, rfl⟩
  have hch : ∀ t, (Sw' t = (sc t).U ∧ Sw'' t = wireListWord Y ((AlphY).rword ((sc t).U))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword ((sc t).U)) ∧ Sw'' t = (sc t).U) := fun t => by
    subst hSw' hSw''
    by_cases h : Cd.rank (Sum.inr t) = 0
    · exact Or.inl ⟨ite_eq_left h, ite_eq_left h⟩
    · exact Or.inr ⟨ite_eq_right h, ite_eq_right h⟩
  have hw : ∀ a, ¬ Cd.RankZero a → ∃ l, Sw' a.1 = wireListWord Y l := fun a h => by
    subst hSw'
    exact ⟨_, ite_eq_right h⟩
  have hwB : ∀ a, Cd.RankZero a → ∃ l, Sw'' a.1 = wireListWord Y l := fun a h => by
    subst hSw''
    exact ⟨_, ite_eq_left h⟩
  have hB : ∀ a, Cd.RankZero a →
      (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw'' a.1)) = 1 := fun a h =>
    (hwB a h).elim fun l e => by
      rw [e]
      exact cellTransport_id_wire Y (wireListWord_wire Y l)
  have hDm := exists_pinCopyDm Y (NYD) (Cd := Cd) (SwD) Sw'' (HC2) Cd.RankZero cB hB
    (fun a _ => cellTransport_id_slotSpan Y _)
  obtain ⟨Dm, hJ⟩ := hDm
  have hr := copyCellWord_rword_choice Y (SwD) Sw' (HC1)
    (newPairs Y (NYD) (c0))
  have hOld := fun cD => strandPinCopy_sorted Y (NYD) (SwD) Sw' Sw'' A g Z eZ p V Cd.RankZero cB hch hw hGV htens hrange hV hVu cD
  have hκ : ((1 : ℂ) * ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)) ^
      pD ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (OddSupportPair.ShoreMatrices.wirePin_normSq_pos Y.M)).ne'))
  have hout := fun xp : PositionPair S.outer Y.O => midCut_merge_outer_literal S.outer Y.O
    (outerCodeFamily_cross_literal _ _ _ _) Y.M.L1 xp Y.M.refPin ((1 : ℂ) • Fine.coevDiag (Fin q))
  have hchain := fun cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O =>
    Y.M.wireCutChain_sortedTailMerge (Wt := TAY) (Yt := Wv V) Y.O 1 Cd.RankZero hout (pinWordEquiv Y pD) cD
  have hσ := fun cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O =>
    copyTransport_pinStateAt_ofFn Y (NYD) (SwD) Sw' (c0) V hr (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)
  have hσ' := fun cD => (hσ cD).trans ((congrArg (fun Z => Z * (PrX)) (hchain cD)).trans (Matrix.smul_mul _ _ _))
  have hNP := fun cD => strandPinCopy_state_smul Y (NYD) (SwD) Sw' A g Z eZ p ec htens hpin habs V pD (c0) hr
    (List.ofFn (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)) List.length_ofFn ((NN cD) * (PrX))
    (((1 : ℂ) * ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)) ^ pD) hκ
    (by kernel_exact hσ' cD)
  have ef : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      (fun i => (List.ofFn (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)).get
        (Fin.cast (List.length_ofFn (f := cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)).symm i)) =
        cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm := fun cD =>
      funext fun i => List.get_ofFn _ _
  have k : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      (PiU) * ChainOf (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm) =
      ChainOf (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm) * (PrX) := fun cD => by
    kernel_exact cellPin_id_mul_chain_fun Y (NYD) (SwD) Sw' (c0) V hr
      (List.ofFn (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm)) List.length_ofFn
      (cD ∘ (Fintype.equivFin {j // ¬ Cd.RankZero j}).symm) (ef cD)
  have hPn : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O, (PiU) * (NN cD) = (NN cD) * (PrX) :=
    fun cD => mul_eq_mul_of_smul (k cD) (by kernel_exact hchain cD) hκ
  have hN := fun cD => cable_carries_of_absorb _ _ _ _ _
    (strandPinU_old_absorb Y (NYD) (SwD) Sw' A g Z eZ p V pD (c0) hr) (strandPinCopyOld_absorb Y (NYD) (SwD) Sw' A g Z eZ p V (c0) hr)
    (hPn cD) (hNP cD)
  have hD0 := sum_sortedTailMerge_rtensor S.outer Y.O Cd.RankZero cB
    (fun cD => pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw'' (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD)) Dm hJ
    (pinCopyA Y (NYD) (Cd := Cd) (SwD) Sw'' V (HC2))
    (fun cD => pinCopyA_rtensor Y (NYD) (SwD) Sw'' V (HC2) hV (sortedJoin S.outer Y.O Cd.RankZero cB cD))
  have hDP := sortedMerged_proj S.outer Y.O Cd.RankZero _ (pinCopyA_adjoint Y (NYD) (SwD) Sw'' V (HC2))
    (pinCopyA_idem Y (NYD) (SwD) Sw'' V (HC2)) cB Dm hD0
  have hOld' : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      strandPinCopyW Y (NYD) (Cd := Cd) (fun t => (sc t).U) A g Z eZ p V (sortedJoin S.outer Y.O Cd.RankZero cB cD) =
        (pinCopyA Y (NYD) (Cd := Cd) (SwD) Sw'' V (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD) ⊗ₖ
          (1 : Matrix (Wv A) (Wv A) ℂ)) * strandPinCopyOld Y (NYD) (Cd := Cd) (SwD) Sw' A g Z eZ p V (c0) hr *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ
          pinCopyA Y (NYD) (Cd := Cd) (SwD) Sw'' V (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD)) :=
    fun cD => by kernel_exact hOld cD
  have hId := @sortedCopy_eq_pinCompress S.outer Y.O _ _ _ Cd.RankZero (fun a => instDecidableEqNat _ _) (TAY) (Wv V) (Wv A) _ _ _ _ _ _ _ _ _ (strandPinCopyW Y (NYD) (Cd := Cd) (fun t => (sc t).U) A g Z eZ p V)
    (pinCopyA Y (NYD) (Cd := Cd) (SwD) Sw'' V (HC2))
    (strandPinCopyOld Y (NYD) (Cd := Cd) (SwD) Sw' A g Z eZ p V (c0) hr) cB
    hOld' Dm hDP.1 hD0 (dPinPow Y (Cd := Cd)) (dPinPow_iso Y (NYD)) _ hN
  have hfix := fun (cB' : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
      (cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O) =>
    pinCopyJ_fix_copyPresent_sorted Y (NYD) (SwD) Sw' Sw'' hch (HC2) Cd.RankZero hwB (eID) (embD)
      (sortsLeftD_readFix Y hper sc kc Dd) cB cB' cD
  have hZ := sorted_present_fix S.outer Y.O Cd.RankZero
    (fun cD => pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw'' (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD)) Dm hJ
    (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr) (fun cB' cD => by kernel_exact hfix cB' cD)
  have hι := adjoinedIota_sorted S.outer Y.O Cd.RankZero
  have hAs := compress_sorted_eq (IJ) (IPr) _ _ _ hι
  have hZ' : ((1 : Matrix (Fin Y.O.k × ({a // Cd.RankZero a} → S.outer.X false × S.outer.X true))
      (Fin Y.O.k × ({a // Cd.RankZero a} → S.outer.X false × S.outer.X true)) ℂ) ⊗ₖ Dm) *
      (((adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _))ᴴ ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) * AsS) =
      ((adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _))ᴴ ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) * AsS := by
    have e : ((adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _))ᴴ ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) * AsS =
        (((IJ)ᴴ ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * IPr).submatrix (γS) id := by
      have e0 := hAs
      rw [conjTranspose_kronecker, conjTranspose_one] at e0
      kernel_exact e0
    rw [e]
    kernel_exact hZ
  have hXS : XS = ((AsS) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)) * Gm * ((AsS) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))ᴴ := by
    kernel_exact lift_eq (Y := Wv V) (IPr) Gm (αS)
  have hSeq : pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB =
      ((((mergeCoord S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) cB ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
        (adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ * AsS) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm id) * Gm *
      ((((mergeCoord S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) cB ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
        (adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ * AsS) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm id)ᴴ := by
    rw [hXS]
    unfold pairsSummand pairsCompress
    exact conj_summand_plain _ _ _ _
  have hD0 := sum_sortedTailMerge_rtensor S.outer Y.O Cd.RankZero cB
    (fun cD => pinCopyJ Y (NYD) (Cd := Cd) (SwD) Sw'' (HC2) (sortedJoin S.outer Y.O Cd.RankZero cB cD)) Dm hJ
    (pinCopyA Y (NYD) (Cd := Cd) (SwD) Sw'' V (HC2))
    (fun cD => pinCopyA_rtensor Y (NYD) (SwD) Sw'' V (HC2) hV (sortedJoin S.outer Y.O Cd.RankZero cB cD))
  have hDP := sortedMerged_proj S.outer Y.O Cd.RankZero _ (pinCopyA_adjoint Y (NYD) (SwD) Sw'' V (HC2))
    (pinCopyA_idem Y (NYD) (SwD) Sw'' V (HC2)) cB Dm hD0
  have hfS := summand_fix_of_compress (Y := Wv V)
    (adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _))
    (mergeCoord S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) cB) Dm hDP.1 (AsS) Gm hZ'
  have hDl : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))) *
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB =
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB := by
    rw [hSeq]; exact hfS.1
  have hDr : pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))) =
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB := by
    rw [hSeq]; exact hfS.2
  have h1 : (VwAP)ᴴ * (VwAP) = Dm := by
    rw [Matrix.conjTranspose_mul, hDP.1, Matrix.mul_assoc, ← Matrix.mul_assoc
      (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ))ᴴ, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, dPinPow_iso Y (NYD), Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul, hDP.2]
  have hl : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (((VwAP)ᴴ * (VwAP)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))) *
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB =
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB := by
    rw [h1]; exact hDl
  have hr' : pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (((VwAP)ᴴ * (VwAP)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))) =
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB := by
    rw [h1]; exact hDr
  have hEq : pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (isoWordConj VwAP (XS)) cB =
      pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
        (isoWordConj ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))
          (XS)) cB := by
    rw [pairsSummand_isoWordConj, pairsSummand_isoWordConj]
    exact summand_eq_of_fix _ Dm hDP.1 _ hDl hDr
  -- the lift and the pins alone
  have hG' := hG.reindexCarrier (cwe V).symm
  have hG14 : FullPowerRep Cd.fullMul (Cd.framePass ((X.adjoinWireWordCarrier R' (Eb) false (cwd V)).ofEquiv
      (cwe V).symm)) R'.ι
      (Jm.submatrix ((Equiv.refl _).prodCongr (cwe V).symm) ((Equiv.refl _).prodCongr (cwe V).symm))
      (G.submatrix ((Equiv.refl _).prodCongr (cwe V).symm) ((Equiv.refl _).prodCongr (cwe V).symm)) := by
    have hf := FrobCodeFamily.Coords.framePass_ofEquiv (C := Cd) (cwe V).symm
      (X.adjoinWireWordCarrier R' (Eb) false (cwd V))
    rw [hf]
    exact hG'
  rw [← hGm] at hG' hG14
  have hLx := sortedWord_comm S.outer Y.O Cd.RankZero (XL)
    (fun v => sortsLeftD_lift_tailConst Y hper sc kc Dd L R' hrank hG' v)
  have hBx := sortsLeftD_lift_sorted_iota Y hper sc kc Dd L R' hG'
  have hXi := sortsLeftD_lift_sorted_idem Y hper sc kc Dd L R' hG'
  have hJS := pairsSummand_idem S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) hLx
    (pairsCompress_idem S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) hXi hBx) cB
  have hW1 : ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
      ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) = 1 := by
    rw [Matrix.mul_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      dPinPow_iso Y (NYD), Matrix.one_mul, Matrix.one_kronecker_one]
  have hk1 : (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
      (((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
      ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)))) ⊗ₖ
      (1 : Matrix (Wv V) (Wv V) ℂ)) = 1 := by
    rw [hW1, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hXD1l : (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
      (((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
      ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)))) ⊗ₖ
      (1 : Matrix (Wv V) (Wv V) ℂ)) * XS = XS := by
    exact (congrArg (· * XS) hk1).trans (Matrix.one_mul _)
  have hXD1r : XS * (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
      (((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
      ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)))) ⊗ₖ
      (1 : Matrix (Wv V) (Wv V) ℂ)) = XS := by
    exact (congrArg (XS * ·) hk1).trans (Matrix.mul_one _)
  have hVw0 := CodeFamily.Carrier.Hom.comp (CodeFamily.Carrier.Hom.id ((pinCarrierD (NYD) (Cd := Cd)).tensor
    (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer (NYD).G (NYD).mixed Cd (fun t => (CBaseY) (sc t).U)))))
    (CodeFamily.Carrier.Hom.kron (dPinPow_hom Y (NYD)) (CodeFamily.Carrier.Hom.id (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer (NYD).G (NYD).mixed Cd (fun t => (CBaseY) (sc t).U)))))
  have hP0 := CodeFamily.Carrier.Hom.kron (CodeFamily.Carrier.Hom.comp (CodeFamily.Carrier.Hom.adjoint hVw0) hVw0)
    (CodeFamily.Carrier.Hom.id (Fine.wordCar (PcY) ((CBaseY) V)))
  have hVV0 : ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) *
      ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ))ᴴ *
      ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) =
      (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ) := by
    rw [Matrix.mul_assoc, hW1, Matrix.mul_one]
  have hcomm0 := framePassage_hom_kron hP0 (KB)
  have hRc := fun y => sortsLeftD_lift_sorted_rightCompress Y hper sc kc Dd L R' X E hrank ((AlphY).rword V) hG14
    (pinCarrierD (NYD) (Cd := Cd)) (pinCarrierD_cross (NYD) (Cd := Cd)) (dPinPow Y (Cd := Cd)) (dPinPow_hom Y (NYD))
    (dPinPow_iso Y (NYD)) 1 (CodeFamily.Carrier.Hom.id _) Matrix.conjTranspose_one (Matrix.mul_one 1) hXD1l hXD1r y
  have hL0 := fun y => isoWordConj_comm ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) *
    (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) (XS) _ (hLx y)
  have hB0 := isoWordConj_comm ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) *
    (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) (XS) _ hBx
  have hR0 := fun y => isoWordConj_passage_comm ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) *
    (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) (XS) _ _
    (passage_mul_wordIso_of_proj _ hVV0 _ hcomm0) (passage_adjoint_mul_wordIso_of_proj _ hVV0 _ hcomm0) _ (hRc y)
  have hXmem := bendCellD_lift_mem_shape Y sc hper kc Dd L R' X E V hS hG0
  rw [← hGm] at hXmem
  have hA := cellAdjoinedTup_bank Y (cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L)
  have hM' := cellPin_raw_mem Y (NYD) hA (XL) hXmem 1 Matrix.conjTranspose_one (Matrix.mul_one 1) hXD1l hXD1r cB
  have hEG := cellPin_EG_gen Y hper sc kc Dd L R' X E V Gm cB Sw' Sw'' hch hw hwB hV Dm hJ
  have hWm : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((VwAP) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)))ᴴ *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((VwAP) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (((VwAP)ᴴ * (VwAP)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)) := by
    simp only [conjTranspose_kronecker, conjTranspose_one]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rcases hM' with h0 | ⟨s, hs, hMs⟩
  · have hS0 : pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
        (isoWordConj ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) *
          (1 : Matrix ((DL) × TAY) ((DL) × TAY) ℂ)) (XS)) cB = 0 := by
      rw [pairsSummand_eq_cmp, h0, Matrix.mul_zero, Matrix.zero_mul]
    have hV0 := hEq.trans hS0
    rw [pairsSummand_isoWordConj] at hV0
    have hz := summand_zero_of_conj _ _ (by rw [hWm]; exact hl) (by rw [hWm]; exact hr') hV0
    exact cable_comm_of_summand_zero _ _ _ hz hz
  · rw [hId]
    kernel_exact strandPairsSummand_rule_proj_summand Y Pn hP Z p hnat _ (compPass_cellPinU Y (NYD) (SwD) Sw' pD (c0) V hr)
      (cellPinU_bank Y (NYD) (SwD) Sw' pD (c0) V hr (BBY)) (VwAP) (XS) _ cB hL0 hB0 hR0 s hs hMs hEq hJS hl hr'
      hEG (eZ).symm

set_option maxHeartbeats 1350000 in
include X E in

/-- **The rule at the word of the pins at the cut caps for every member `G` of the bend frame placement**
(Lemma 15.17): with the words `Sw'`, `Sw''` chosen by the rank of the codes and `Dm` from
`exists_pinCopyDm`, the merged projection fixes the summand of the pairs of the lift (`summand_fix_of_compress`), so
the summand carried by `(pin ⊗ 1) Dm` is the summand carried by the pins, whose raw merged map is a member
(`cellPin_raw_mem` at `Dm = 1`); `copyPairsSummand_rule_proj_summand` gives the rule, with `hEG` from
`cellPin_EG_gen`. -/
theorem cellPinCopy_sortedRule_sortsLeftD_pinCut_gen (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (x : Bool)
    (V : Detectors.Alpha.AWords (LObjY))
    {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd V)) (Fin k' × WordIdx (Rn).letterDim (cwd V)) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd V)) (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd V)) ℂ}
    (hG : FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd V))) R'.ι Jm G)
    (Gm : Matrix (Cd.frameCode.H × Wv V) (Cd.frameCode.H × Wv V) ℂ)
    (hGm : Gm = G.submatrix ((Equiv.refl _).prodCongr (cwe V).symm) ((Equiv.refl _).prodCongr (cwe V).symm))
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
    (hII : CarriedAt Y (cellPair₀ Y) ((StrandY x).pass V) (copyStrandPassF Y x (copyWordAt Y (cellPair₀ Y) V)))
    (hV : (FCTY) FId[V0] = 1) (hVu : (FAlphY).rproj (V0) = 𝟙 _)
    [Nonempty (Fin Y.O.k)] [Nonempty (Wv V)]
    (hS : ((cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).bendWireFramePlacement R' Y.xfer Y.roots C
      Y.conj Y.keep X E false).ShapeMem (.prod .ref (.word (cwd V))) (.prod .ref (.word (cwd V))) G) :
    sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NYD) (fun t => (sc t).U) x V) cB *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB) =
      (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) (XS) cB ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) *
        sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NYD) (fun t => (sc t).U) x V) cB :=
  by kernel_exact strandPinCopy_sortedRule_sortsLeftD_pinCut_gen (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (hrank := hrank) (V := V) (hG := hG) (Gm := Gm) (hGm := hGm) (cB := cB) (hV := hV) (hVu := hVu) (hS := hS) (hGV := cellLiftGV_of_carried Y x V hII) (htens := vacStrand_copyPassesTensor Y x) (hrange := copyStrandPassF_rangeIn Y x) (ec := 𝟙 _) (hpin := fun cs => by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]; kernel_exact copyPinState_transparent Y x cs) (habs := fun W => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]) (Pn := fun A => WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).wordPassage A) (hP := fun hB t idem => copyVacRule Y Y.lxfer x hB t idem) (hnat := fun f hf => copyStrandPassF_natural Y x f hf) (R' := R') (X := X) (E := E) (sc := sc) (hper := hper) (kc := kc) (Dd := Dd) (L := L) (G := G) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
