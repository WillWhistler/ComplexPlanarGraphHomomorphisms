module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseLawsOf
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyProd
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCutUnitBlocksBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned actions of the cut units of the host of the cell compose as the blocks (Lemma 15.17)

Lemma 15.17 and Section 15 (the crossed product; the opposite action and the right
trace: one module law of the whole host serves every block).

At the host of the cell, at every vacuum `v`, the projection, the product and the passages are the slot twists of the
realized uncut host, and the passages and charts of the blocks those of the realized passages and charts of the
blocks. The braided-opposite product of the base host is `ξ` times the crossed product of the blocks
(`RNatCell.cellHost_crossedLaw_bent`), and the base turned actions are modules for it (`RNatCell.CellTurnedModLaws`).
So the whole turned actions on `W` and on `Wᵛ` are modules of `rX ≫ rM` at `v`, and with the copies of the centre
multiplying as the blocks at the uncut host (`RNatCell.centreCopy_prod_cell`) the actions of the cut units through
`ξ` times the turned actions compose as the blocks on both sides (`RNatCell.cellBent_turnedCutUnit_blocks`): the
premises `hblkL`, `hblkR` of `RNatCell.copyMemberOps_of_land`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.KW Notation.PW Notation.eH Notation.mH
  Notation.uH Notation.Rn_2 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.BB

include Np hN hper hNe hNm hNu rest in
/-- **The turned actions of the cut units of the host of the cell compose as the blocks** (Lemma 15.17): at every vacuum
`v` of the host of the cell, when the crossed product of the host has its inputs and the base turned actions are modules
for it at the turned scale, the actions of the cut units through `ξ` times the turned left action on `W` and through `ξ`
times the turned right action on `Wᵛ` compose as the blocks. -/
theorem cellBent_turnedCutUnit_blocks (hX : (CuI).vacua.RecordLaws)
    (hE : ∀ z ∈ centreEntries Y Cd, z ∈ X.L.complexEmbedding.range) (hA : CellHostCrossInputs Y N R' X (Eb))
    (hT : CellTurnedModLaws hK hO hA (cellTurnedScale Y X)) (hNB : BlockPassesNatural Y N R' X (Eb))
    (hNC : ChartsNatural Y N R' X (Eb)) (v : (CuI).vacua.V) [dv : DecidableEq ((CuI).vacua.ι v)]
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    (∀ i k,
      copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
        copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k) =
      if i = k then copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) else 0) ∧
    (∀ i k,
      ((ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH)) ≫
        ((ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH)) =
      if i = k then (ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH) else 0) := by
  let c : X.L.K := Exists.choose hT
  have hξc := (Exists.choose_spec hT).1
  have hL := (Exists.choose_spec hT).2.1
  have hR := (Exists.choose_spec hT).2.2
  have hN₀ := cellHost_crossedLaw_bent hK hO hA (UL₀) (cellTurnedScale Y X) c hξc
  have hp₀ := fun b => obimod_bentPassD₀ Y N R' X E hK hO b (hNB b true)
  have hq₀ := fun b => obimod_bentPassDv₀ Y N R' X E hK hO b (hNB b false)
  have hF₀ := fun b => obimod_toBend N R' X E (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) (hNC b))
  have hκ₀ := obimod_cellBentTwist₀ hK hO hA
  have h₁₀ := obimod_cellBentBlockMul₀ hK hO hA c true
  have h₂₀ := obimod_cellBentBlockMul₀ hK hO hA c false
  have hB : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hP := centreCopy_prod_cell Y N R' X E hK hO hE hF (fun i => X.unbend_obimod (Eb) false (rest.hcd i).obimod_c)
  have hprod₀ : ∀ i k : Fin ((Rb).slots (Sum.inr zs)), RecordDatum.ocomp (lawsb) (mH)
      (RecordDatum.otensor (lawsb) ((c₀b) k) ((c₀b) i)) = @ite _ (i = k) (dv i k) ((c₀b) i) 0 :=
    fun i k => RecordDatum.ite_swap_of_eq (ι := Fin (Fintype.card (Cd.X (Sum.inr zs)))) (instDecidableEqFin _) dv
      (fun k i => RecordDatum.ocomp (lawsb) (mH) (RecordDatum.otensor (lawsb) ((c₀b) k) ((c₀b) i))) (c₀b) hP i k
  kernel_exact RecordDatum.WireCell.ofOrbit_turnedCutUnit_blocks_of_base (lawsb) (Ob) (Ab)
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO (KW) hNe))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostMul Y N R' X (Eb) hK hO (KW) hNm))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostUnit Y N R' X (Eb) hK hO (KW) hNu))
    (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
      (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
    (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
      (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
    (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
    (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
    (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
    (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
    (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)
    (cellHost_openedHostLaws_bend Y N R' X (Eb) hK hO (KW) hNe hNm hNu) hX hB (cellTurnedScale Y X) v hH (dv := dv)
    (d := dW) (B := BB)
    (κ₀ := cellBentTwist₀ hK hO hA) (m₁₀ := cellBentBlockMul₀ hK hO hA c true)
    (m₂₀ := cellBentBlockMul₀ hK hO hA c false)
    («p₀» := fun b => bentPassD₀ Y N R' X E hK hO b) (q₀ := fun b => bentPassDv₀ Y N R' X E hK hO b)
    (F₀ := fun b => cellChartRec Y N R' X E hK hO b) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp₀ hq₀ hF₀ hκ₀ h₁₀ h₂₀ hN₀ hL hR hprod₀

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
