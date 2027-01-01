module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSwapRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistTheta
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The exchanged left action of the host on `d` at every vacuum of the host of the cell (Lemmas 15.16 and 15.17 and
Section 15)

Lemmas 15.16 and 15.17 and Section 15.

* `RNatCell.swapBase_realNat`: the composite of the realized turned actions with the blocks exchanged is the
  composite in the order of the host after the realized native twist beside `d`, on the record words of a host;
* `RNatCell.cellTurnedSwap_ocomp`: **at every vacuum `v` of the host of the cell the left action of the host on `d`
  with the blocks exchanged is the left action `turnedSideRU` after the twist `cellTwistTheta` of the realized native
  twist beside `d`**, as opened maps of the bent datum;
* `RNatCell.obimod_cellTwistTheta`: the twisted native twist, cast to the host word, is an opened bimodule map;
* `RecordDatum.RecordVacua.wordRd_swap_of_ocomp`: the identity read as maps of opened words, `θ ▷ d` followed by the
  reading of `turnedSideRU`.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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
open scoped Kronecker


namespace RecordDatum

without_info_trees
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A twisted action after a twisted map beside a letter** from the base identity, for actions given as twists and
a map whose source and target words are cast to the same word. -/
theorem eq_ocomp_twist_of_base' (k : R.Perms) {h h' h'' w w' : List (Fin R.letters)} (hh : h' = h) (hh' : h'' = h)
    {A B S0 R0 : R.OMap (h ++ w) w'} (K : R.OMap h' h'') (eS : A = otwist laws k S0) (eR : B = otwist laws k R0)
    (hR : R.LeftLinear R0) (e : S0 = ocomp laws R0 (otensor laws (ocast R hh hh' K) (oid laws w))) :
    A = ocomp laws B (otensor laws (ocast R hh hh' (otwist laws k K)) (oid laws w)) := by
  rw [eS, eR, e, otwist_ocomp laws k hR, otwist_otensor, otwist_oid, otwist_ocast]

without_info_trees

namespace RecordVacua

/-- **The exchanged action read as maps of opened words**: if the left action of the host on `d` with the blocks
exchanged is `turnedSideRU` after `θ₀` beside `d`, its reading is the reading of `θ₀` beside `d` followed by that of
`turnedSideRU`, for bimodule block data and a bimodule map `θ₀`. -/
theorem wordRd_swap_of_ocomp (X : RecordVacua laws) {d : Fin R.letters} (B : X.BlockLetterActs d) (hB : B.Obimod)
    (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (θ₀ : R.OMap (X.host v) (X.host v)) (hθ₀ : R.OBimod laws θ₀)
    (e : (ocast R (by rw [hH]; rfl) rfl
      (ocomp laws (B.turnD v false) (otensor laws (oid laws [d, R.dual d, d, R.dual d]) (B.turnD v true)) :
        R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d]) :
        R.OMap (X.host v ++ [d]) [d]) = ocomp laws (X.turnedSideRU B v hH) (otensor laws θ₀ (oid laws [d]))) :
    wordRd laws (ocast R (by rw [hH]; rfl) rfl
      (ocomp laws (B.turnD v false) (otensor laws (oid laws [d, R.dual d, d, R.dual d]) (B.turnD v true)) :
        R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d]) :
        R.OMap (X.host v ++ [d]) [d]) =
      (wordRd laws θ₀ ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (X.turnedSideRU B v hH) := by
  rw [e, wordRd_ocomp laws (obimod_otensor hθ₀ (obimod_oid laws _)) (obimod_turnedSideRU hB v hH),
    wordRd_otensor_oid_right laws hθ₀ [d]]

end RecordVacua

end RecordDatum


section RnPart

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.ExtY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.PassY

without_info_trees
open scoped Notation.κY

without_info_trees
open scoped Notation.RN

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BWn" => [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

set_option maxHeartbeats 1600000 in
include hcup hpiv in
/-- **The base identity of the exchanged action on the record words of a host** (Lemmas 15.16 and 15.17): the
composite `A_f r_f ∘ (1 ⊗ A_t r_t)` of the realized turned actions is `A_t r_t ∘ (1 ⊗ A_f r_f)` after the realized
native twist beside `d`. -/
theorem swapBase_realNat (h : List (Fin (Rn).letters)) (hH : h = BWn ++ BWn) :
    (RecordDatum.ocast (Rn) (show BWn ++ (BWn ++ [cw true]) = h ++ [cw true] by rw [hH]; rfl) rfl
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO false)))
          (cellBlockPass Y N R' X E hK hO false true))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) BWn)
          (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO true)))
          (cellBlockPass Y N R' X E hK hO true true)))) : (Rn).OMap (h ++ [cw true]) [cw true]) =
      RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (show BWn ++ (BWn ++ [cw true]) = h ++ [cw true] by
          rw [hH]; rfl) rfl
        (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
          (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO true)))
          (cellBlockPass Y N R' X E hK hO true true))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) BWn)
          (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
              (cellChartRec Y N R' X E hK hO false)))
          (cellBlockPass Y N R' X E hK hO false true)))))
        (RecordDatum.otensor (RLaws) (RecordDatum.ocast (Rn)
          (show cellWord Y N R' X E (blockWord Y false ⊗ blockWord Y true) = h by rw [hH]; rfl)
          (show cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false) = h by rw [hH]; rfl)
          (RN (κY) (nativeTwist_actual Y))) (RecordDatum.oid (RLaws) [cw true])) := by
  have hu : cellWord Y N R' X E ((blockWord Y false ⊗ blockWord Y true) ⊗ wireListWord Y [true]) =
      h ++ [cw true] := by rw [hH]; rfl
  have hv : cellWord Y N R' X E ((blockWord Y true ⊗ blockWord Y false) ⊗ wireListWord Y [true]) =
      h ++ [cw true] := by rw [hH]; rfl
  have hw : cellWord Y N R' X E (wireListWord Y [true]) = [cw true] := rfl
  have h1 : cellWord Y N R' X E (blockWord Y false ⊗ blockWord Y true) = h := by rw [hH]; rfl
  have h2 : cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false) = h := by rw [hH]; rfl
  apply eq_of_heq
  refine (RecordDatum.heq_ocast _ _ _).trans (((heq_realNat_cellSideRUSwap_base Y N R' X E hK hO hcup hpiv).symm.trans
    (heq_realNat_cellSideRUSwap_twist Y N R' X E hK hO hcup)).trans ?_)
  exact RecordDatum.heq_ocomp hu hv hw
    ((heq_realNat_cellSideRU_base Y N R' X E hK hO hcup hpiv).trans (RecordDatum.heq_ocast _ _ _).symm)
    ((RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_otensor h1 h2 hw hw (RecordDatum.heq_ocast _ _ _).symm
      (RecordDatum.heq_oid hw)))

end RNatCell

end RnPart

section Bent

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell


without_info_trees
open scoped Notation.Eb

without_info_trees
open scoped Notation.Rb_2

without_info_trees
open scoped Notation.lawsb_2

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.srcD

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.KW

without_info_trees
open scoped Notation.PW

without_info_trees
open scoped Notation.hWW

without_info_trees
open scoped Notation.eH

without_info_trees
open scoped Notation.mH

without_info_trees
open scoped Notation.uH

without_info_trees
open scoped Notation.Rn_2

without_info_trees
open scoped Notation.TPk

without_info_trees
open scoped Notation.W0_3

without_info_trees
open scoped Notation.UL₀

without_info_trees
open scoped Notation.p₀

without_info_trees
open scoped Notation.X₀

without_info_trees
open scoped Notation.c₀b_2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "rHs" => (Rn).conj (X.ι (KW).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀b" => fun j : Fin ((Rb).slots (Sum.inr zs)) =>
  (rHs) • centreSupp (Eb) hK hO hF (cellBlockRoot Y X) j (hostDB Y)

without_info_trees
open scoped Notation.Ob

without_info_trees
open scoped Notation.Ab

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CuI" => cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.StrandY_3

without_info_trees
open scoped Notation.dW_3

without_info_trees
open scoped Notation.Bw_2

without_info_trees
open scoped Notation.BB_2

without_info_trees
open scoped Notation.HB

without_info_trees
open scoped Notation.RLaws_2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BWb" => [dW, (Rb).dual dW, dW, (Rb).dual dW]

without_info_trees
variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)




set_option maxHeartbeats 4000000 in
/-- **At every vacuum of the host of the cell the left action of the host on `d` with the blocks exchanged is the left
action `turnedSideRU` after the twist of the realized native twist beside `d`** (Lemmas 15.16 and 15.17),
as opened maps of the bent datum. -/
theorem cellTurnedSwap_ocomp (v : (CuI).vacua.V) (hH : (CuI).vacua.host v = BWb ++ BWb) :
    (RecordDatum.ocast (Rb) (by rw [hH]; rfl) rfl
      (RecordDatum.ocomp (lawsb) ((BB).turnD v false) (RecordDatum.otensor (lawsb)
        (RecordDatum.oid (lawsb) BWb) ((BB).turnD v true))) :
        (Rb).OMap (List.append ((CuI).vacua.host v) [dW]) [dW]) =
      RecordDatum.ocomp (lawsb) ((CuI).vacua.turnedSideRU (BB) v hH)
        (RecordDatum.otensor (lawsb) (RecordDatum.ocast (Rb)
          (show cellWord Y N R' X (Eb) (blockWord Y false ⊗ blockWord Y true) = (CuI).vacua.host v by rw [hH]; rfl)
          (show cellWord Y N R' X (Eb) (blockWord Y true ⊗ blockWord Y false) = (CuI).vacua.host v by rw [hH]; rfl)
          (cellTwistTheta Y N R' X (Eb) hK hO (Ob) v)) (RecordDatum.oid (lawsb) [dW])) := by
  have eS := (CuI).vacua.turnedSwap_eq_otwist (BB) (fun _ => (Ob).shift v) v hH
    (fun b => bentPassD₀ Y N R' X (Eb) hK hO b) (fun b => blockChartBent₀ Y N R' X (Eb) hK hO b)
    (fun _ => rfl) (fun _ => rfl)
  have eR := (CuI).vacua.turnedSideRU_eq_otwist (BB) (fun _ => (Ob).shift v) v hH
    (fun b => bentPassD₀ Y N R' X (Eb) hK hO b) (fun b => blockChartBent₀ Y N R' X (Eb) hK hO b)
    (fun _ => rfl) (fun _ => rfl)
  have hR : (Rb).LeftLinear (RecordDatum.rightActD (lawsb) dW (BB).hdd) :=
    (RecordDatum.obimod_rightActD (laws := lawsb) dW (BB).hdd).1
  have base := swapBase_realNat Y N R' X (Eb) hK hO (cupWire_actual Y) (X.adjoinWireDatum_pivotalBends' (Eb) false)
    ((CuI).vacua.host v) hH
  refine RecordDatum.eq_ocomp_twist_of_base' ((Ob).shift v) _ _ (cellTwistRec Y N R' X (Eb) hK hO) eS eR
    (RecordDatum.leftLinear_ocast _ _ (RecordDatum.leftLinear_ocomp (RecordDatum.leftLinear_ocomp
      (RecordDatum.leftLinear_ocomp hR _) _) _)) ?_
  kernel_exact base

/-- **The twist of the realized native twist, cast to the host word, is an opened bimodule map** of the bent datum,
when the native twist is natural. -/
theorem obimod_cellTwistTheta (hNk : CellNatural Y N R' X (Eb) (cellTwistMap Y)) (v : (Ob).V)
    {h : List (Fin (Rb).letters)} (h1 : cellWord Y N R' X (Eb) (blockWord Y false ⊗ blockWord Y true) = h)
    (h2 : cellWord Y N R' X (Eb) (blockWord Y true ⊗ blockWord Y false) = h) :
    (Rb).OBimod (lawsb) (RecordDatum.ocast (Rb) h1 h2 (cellTwistTheta Y N R' X (Eb) hK hO (Ob) v)) := by
  kernel_exact RecordDatum.obimod_ocast (R := Rb) (laws := lawsb) h1 h2 (RecordDatum.obimod_otwist (lawsb)
    ((Ob).shift v) (obimod_toBend N R' X (Eb) (obimod_realNat Y N R' X (Eb) hK hO (cellTwistMap_actual Y) hNk)))

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
