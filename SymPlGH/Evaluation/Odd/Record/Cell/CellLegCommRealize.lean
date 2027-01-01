module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTurnedLegComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedLegComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The whole turned left action of the host of the cell commutes with a realized right leg (Lemmas 15.17 and 15.18)

Lemma 15.17 (the right leg of `J` acts by the
right action on `Sᵛ`), Lemma 15.17 (the host acts on the first letter by its whole turned action), Lemma 15.18.

A commutation `(B ◁ r) A = α⁻¹ (A ▷ H) r` of a left action `A` and a right action `r` over the alphabet of the cell is
realized at the record as the square `A₁ (1 ⊗ f₁) = f₁ (A₁ ⊗ 1)` of the realizations
(`RNatCell.realNat_leftRight_osquare`): the realized identities of the outer words are absorbed by the realized
actions. At the wire cell of the host of the cell, the turned left action is the twist of the realization of the cell
action, so a right leg `r` on `d` commuting with the turned actions of both blocks gives the commutation of the whole
turned left action with the twisted realization of `r` (`RNatCell.cellWireCell_wholeTurnedR_leftRightComm`); for the
right leg of a chart `χ` whose legs cross the blocks and are natural for the strands this is
`RNatCell.cellWireCell_wholeTurnedR_legComm`.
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

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.EActY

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

/-- **A realized action absorbs the realized identity of its acting word.** -/
theorem ocomp_realNat_absorbL {B M : Detectors.Alpha.AWords (LObjY)} {A : B ⊗ M ⟶ M}
    (hA : A.hom ∈ (EActY).actual)
    (hM : realNat Y N R' X E hK hO (𝟙 M) ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cellWord Y N R' X E M))
    {A₁ : (Rn).OMap (cellWord Y N R' X E B ++ cellWord Y N R' X E M) (cellWord Y N R' X E M)}
    (hA₁ : HEq A₁ (realNat Y N R' X E hK hO A hA)) :
    RecordDatum.ocomp (RLaws) A₁ (RecordDatum.otensor (RLaws)
      (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)) (RecordDatum.oid (RLaws) (cellWord Y N R' X E M))) =
      A₁ := by
  have hW : (𝟙 B ▷ M).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ ((EActY).id_mem _)
  have e1 := realNat_of_eq Y N R' X E hK hO (show (𝟙 B ▷ M) ≫ A = A by simp) ((EActY).comp_mem hW hA) hA
  have e2 := ocomp_realNat Y N R' X E hK hO hW hA
  have w := heq_realNat_whiskerRight_id Y N R' X E hK hO ((EActY).id_mem _) M hW
  rw [hM] at w
  have c := RecordDatum.heq_ocomp_congr (RLaws) (cellWord_tensor Y N R' X E B M)
    (cellWord_tensor Y N R' X E B M) rfl hA₁ w.symm
  exact eq_of_heq ((c.trans (heq_of_eq (e2.trans e1))).trans hA₁.symm)

/-- **A realized right action absorbs the realized identity of its acting word.** -/
theorem ocomp_realNat_absorbR {M H : Detectors.Alpha.AWords (LObjY)} {r : M ⊗ H ⟶ M}
    (hr : r.hom ∈ (EActY).actual)
    (hM : realNat Y N R' X E hK hO (𝟙 M) ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cellWord Y N R' X E M))
    {f₁ : (Rn).OMap (cellWord Y N R' X E M ++ cellWord Y N R' X E H) (cellWord Y N R' X E M)}
    (hf₁ : HEq f₁ (realNat Y N R' X E hK hO r hr)) :
    RecordDatum.ocomp (RLaws) f₁ (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E M))
      (realNat Y N R' X E hK hO (𝟙 H) ((EActY).id_mem _))) = f₁ := by
  have hW : (M ◁ 𝟙 H).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ ((EActY).id_mem _)
  have e1 := realNat_of_eq Y N R' X E hK hO (show (M ◁ 𝟙 H) ≫ r = r by simp) ((EActY).comp_mem hW hr) hr
  have e2 := ocomp_realNat Y N R' X E hK hO hW hr
  have w := heq_realNat_whiskerLeft_id Y N R' X E hK hO M ((EActY).id_mem _) hW
  rw [hM] at w
  have c := RecordDatum.heq_ocomp_congr (RLaws) (cellWord_tensor Y N R' X E M H)
    (cellWord_tensor Y N R' X E M H) rfl hf₁ w.symm
  exact eq_of_heq ((c.trans (heq_of_eq (e2.trans e1))).trans hf₁.symm)

/-- **A commutation of a left and a right action over the alphabet of the cell is realized as a square of opened
maps** (Lemma 15.17): for `(B ◁ r) A = α⁻¹ (A ▷ H) r` with `M` a word whose realized identity
is the opened identity, the realizations `A₁`, `f₁` (along the record words) satisfy `A₁ (1 ⊗ f₁) = f₁ (A₁ ⊗ 1)` as
soon as `A₁` is a bimodule map. -/
theorem realNat_leftRight_osquare {B M H : Detectors.Alpha.AWords (LObjY)} {A : B ⊗ M ⟶ M} {r : M ⊗ H ⟶ M}
    (hA : A.hom ∈ (EActY).actual) (hr : r.hom ∈ (EActY).actual)
    (hM : realNat Y N R' X E hK hO (𝟙 M) ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cellWord Y N R' X E M))
    (hc : Chains.LeftRightComm A r)
    {A₁ : (Rn).OMap (cellWord Y N R' X E B ++ cellWord Y N R' X E M) (cellWord Y N R' X E M)}
    {f₁ : (Rn).OMap (cellWord Y N R' X E M ++ cellWord Y N R' X E H) (cellWord Y N R' X E M)}
    (hA₁ : HEq A₁ (realNat Y N R' X E hK hO A hA)) (hf₁ : HEq f₁ (realNat Y N R' X E hK hO r hr))
    (hA₁b : (Rn).OBimod (RLaws) A₁) (hf₁l : (Rn).LeftLinear f₁) :
    RecordDatum.ocomp (RLaws) A₁ (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E B)) f₁) =
      RecordDatum.ocast (Rn) (List.append_assoc (cellWord Y N R' X E B) (cellWord Y N R' X E M)
          (cellWord Y N R' X E H)) rfl
        (RecordDatum.ocomp (RLaws) f₁ (RecordDatum.otensor (RLaws) A₁
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E H)))) := by
  have oB := RecordDatum.obimod_oid (RLaws) (cellWord Y N R' X E B)
  have oM := RecordDatum.obimod_oid (RLaws) (cellWord Y N R' X E M)
  -- the left side: the realized identity of `B` is absorbed by `A₁`
  have eL : RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)) f₁ =
      RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E M)))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E B)) f₁) := by
    rw [RecordDatum.otensor_ocomp (RLaws) _ _ _ _ oB.2.2 oM.2.1, RecordDatum.ocomp_oid_right,
      RecordDatum.ocomp_oid_left (RLaws) f₁ hf₁l]
  have aL := ocomp_realNat_absorbL Y N R' X E hK hO hA hM hA₁
  have hLs : RecordDatum.ocomp (RLaws) A₁
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)) f₁) =
      RecordDatum.ocomp (RLaws) A₁
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E B)) f₁) := by
    rw [eL, RecordDatum.ocomp_assoc, aL]
  -- the right side: the realized identity of `H` is absorbed by `f₁`
  have hQc : (Rn).LeftComm (RLaws) (realNat Y N R' X E hK hO (𝟙 H) ((EActY).id_mem _)) :=
    leftComm_realNatAt Y N R' X E hK hO ((EActY).id_mem _) _ _
  have eR : RecordDatum.otensor (RLaws) A₁ (realNat Y N R' X E hK hO (𝟙 H) ((EActY).id_mem _)) =
      RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E M))
        (realNat Y N R' X E hK hO (𝟙 H) ((EActY).id_mem _)))
      (RecordDatum.otensor (RLaws) A₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E H))) := by
    rw [RecordDatum.otensor_ocomp (RLaws) _ _ _ _ hA₁b.2.2 hQc, RecordDatum.ocomp_oid_right,
      RecordDatum.ocomp_oid_left (RLaws) A₁ hA₁b.1]
  have aR := ocomp_realNat_absorbR Y N R' X E hK hO hr hM hf₁
  have hRs : RecordDatum.ocomp (RLaws) f₁
      (RecordDatum.otensor (RLaws) A₁ (realNat Y N R' X E hK hO (𝟙 H) ((EActY).id_mem _))) =
      RecordDatum.ocomp (RLaws) f₁
        (RecordDatum.otensor (RLaws) A₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E H))) := by
    rw [eR, RecordDatum.ocomp_assoc, aR]
  -- the realized commutation
  have hWl : (B ◁ r).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hr
  have hWr : (A ▷ H).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hA
  have hAr : ((A ▷ H) ≫ r).hom ∈ (EActY).actual := (EActY).comp_mem hWr hr
  have hαAr : ((α_ B M H).inv ≫ (A ▷ H) ≫ r).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hAr
  have e0 := realNat_of_eq Y N R' X E hK hO hc ((EActY).comp_mem hWl hA) hαAr
  have l1 := ocomp_realNat Y N R' X E hK hO hWl hA
  have l2 := heq_realNat_whiskerLeft_id Y N R' X E hK hO B hr hWl
  have r1 := heq_realNat_assocInv_comp Y N R' X E hK hO hAr hαAr
  have r2 := ocomp_realNat Y N R' X E hK hO hWr hr
  have r3 := heq_realNat_whiskerRight_id Y N R' X E hK hO hA H hWr
  have c1 := RecordDatum.heq_ocomp_congr (RLaws)
    ((congrArg (cellWord Y N R' X E B ++ ·) (cellWord_tensor Y N R' X E M H)).trans
      (cellWord_tensor Y N R' X E B (M ⊗ H))) (cellWord_tensor Y N R' X E B M) rfl hA₁
    ((RecordDatum.heq_otensor_congr (RLaws) rfl rfl (cellWord_tensor Y N R' X E M H) rfl HEq.rfl hf₁).trans
      l2.symm)
  have c2 := RecordDatum.heq_ocomp_congr (RLaws)
    ((congrArg (· ++ cellWord Y N R' X E H) (cellWord_tensor Y N R' X E B M)).trans
      (cellWord_tensor Y N R' X E (B ⊗ M) H)) (cellWord_tensor Y N R' X E M H) rfl hf₁
    ((RecordDatum.heq_otensor_congr (RLaws) (cellWord_tensor Y N R' X E B M) rfl rfl rfl hA₁ HEq.rfl).trans
      r3.symm)
  have H1 : HEq (RecordDatum.ocomp (RLaws) A₁
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E B)) f₁))
      (RecordDatum.ocomp (RLaws) f₁
        (RecordDatum.otensor (RLaws) A₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E H)))) :=
    ((((heq_of_eq hLs.symm).trans c1).trans (heq_of_eq (l1.trans e0))).trans
      (r1.trans (heq_of_eq r2.symm))).trans (c2.symm.trans (heq_of_eq hRs))
  exact eq_of_heq (H1.trans (RecordDatum.heq_ocast _ _ _).symm)

/-- **The realized square along identified record words.** -/
theorem realNat_leftRight_osquare_of {B M H : Detectors.Alpha.AWords (LObjY)} {A : B ⊗ M ⟶ M} {r : M ⊗ H ⟶ M}
    (hA : A.hom ∈ (EActY).actual) (hr : r.hom ∈ (EActY).actual)
    (hM : realNat Y N R' X E hK hO (𝟙 M) ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cellWord Y N R' X E M))
    (hc : Chains.LeftRightComm A r) {h d x : List (Fin (Rn).letters)} (hh : cellWord Y N R' X E B = h)
    (hd : cellWord Y N R' X E M = d) (hx : cellWord Y N R' X E H = x) {A₁ : (Rn).OMap (h ++ d) d}
    {f₁ : (Rn).OMap (d ++ x) d} (hA₁ : HEq A₁ (realNat Y N R' X E hK hO A hA))
    (hf₁ : HEq f₁ (realNat Y N R' X E hK hO r hr)) (hA₁b : (Rn).OBimod (RLaws) A₁) (hf₁l : (Rn).LeftLinear f₁) :
    RecordDatum.ocomp (RLaws) A₁ (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) h) f₁) =
      RecordDatum.ocast (Rn) (List.append_assoc h d x) rfl
        (RecordDatum.ocomp (RLaws) f₁ (RecordDatum.otensor (RLaws) A₁ (RecordDatum.oid (RLaws) x))) := by
  subst hh hd hx
  exact realNat_leftRight_osquare Y N R' X E hK hO hA hr hM hc hA₁ hf₁ hA₁b hf₁l

open scoped Notation.Rb_3 Notation.lawsb_3 Notation.dW_2 Notation.HB Notation.wT

/-- **The twisted realization of a right leg on `d`**, as an opened map of the datum with bent coupons. -/
abbrev twistedLegR (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (r : wT ⊗ H ⟶ wT)
    (hr : r.hom ∈ (EActY).actual) : (Rb).OMap (([dW] : List (Fin (Rn).letters)) ++ cellWord Y N R' X E H) [dW] :=
  RecordDatum.otwist (lawsb) k (RecordDatum.ocast (Rb)
    (show cellWord Y N R' X E (wT ⊗ H) = ([dW] : List (Fin (Rn).letters)) ++ cellWord Y N R' X E H from
      (cellWord_tensor Y N R' X E wT H).symm)
    (show cellWord Y N R' X E wT = [dW] from rfl) (realNat Y N R' X E hK hO r hr))

/-- **The realized square of the untwisted whole turned action with a realized right leg** (Lemma 15.17): when the
untwisted turned action `S₀` on `d` is the realization of `cellSideRU` and `e₀` is the realization of a host map `e`,
and `S₀ (e₀ ⊗ 1)` is the untwist of the whole turned action, a right leg `r` on `d` commuting with the turned actions
of both blocks makes a square with it. -/
theorem wholeSide_osquare_realNat (V : RecordDatum.RecordVacua (lawsb)) {B : V.BlockLetterActs dW} (hB : B.Obimod)
    (k : (Rb).Perms) (v : V.V)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {S₀ : (Rb).OMap (V.host v ++ ([dW] : List (Fin (Rb).letters))) [dW]} (hS₀l : (Rb).LeftLinear S₀)
    (hS : V.turnedSideRU B v hH = RecordDatum.otwist (lawsb) k S₀)
    (hS₀ : HEq S₀ (realNat Y N R' X E hK hO (cellSideRU Y) (cellSideRU_actual Y (cupWire_actual Y))))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (r : wT ⊗ H ⟶ wT) (hr : r.hom ∈ (EActY).actual)
    (hrc : ∀ b, Chains.LeftRightComm (cellTurnD Y b) r) :
    RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) S₀
        (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW])))
      (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (V.host v)) (RecordDatum.ocast (Rb)
        (show cellWord Y N R' X E (wT ⊗ H) = ([dW] : List (Fin (Rn).letters)) ++ cellWord Y N R' X E H from
          (cellWord_tensor Y N R' X E wT H).symm)
        (show cellWord Y N R' X E wT = [dW] from rfl) (realNat Y N R' X E hK hO r hr))) =
    RecordDatum.ocast (Rb) (List.append_assoc _ _ _) rfl
      (RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb)
        (show cellWord Y N R' X E (wT ⊗ H) = ([dW] : List (Fin (Rn).letters)) ++ cellWord Y N R' X E H from
          (cellWord_tensor Y N R' X E wT H).symm)
        (show cellWord Y N R' X E wT = [dW] from rfl) (realNat Y N R' X E hK hO r hr))
        (RecordDatum.otensor (lawsb) (RecordDatum.ocomp (lawsb) S₀
          (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW])))
          (RecordDatum.oid (lawsb) (cellWord Y N R' X E H)))) := by
  have hcup := cupWire_actual Y
  have hSa := cellSideRU_actual Y hcup
  have heT : (e ▷ wT).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ he
  have hAa : ((e ▷ wT) ≫ cellSideRU Y).hom ∈ (EActY).actual := (EActY).comp_mem heT hSa
  have hc := cellSide_leftRightComm Y r hrc e
  have hh : cellWord Y N R' X E HB = V.host v := by rw [hH]; rfl
  -- the untwisted whole action is the realization of `(e ▷ d) ≫ cellSideRU`
  have c := ocomp_realNat Y N R' X E hK hO heT hSa
  have w2 := (heq_realNat_whiskerRight_id Y N R' X E hK hO he wT heT).trans
    (RecordDatum.heq_otensor_congr (RLaws) rfl rfl rfl rfl HEq.rfl
      (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true)))
  have hA₁ : HEq (RecordDatum.ocomp (lawsb) S₀ (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW])))
      (realNat Y N R' X E hK hO ((e ▷ wT) ≫ cellSideRU Y) hAa) :=
    (RecordDatum.heq_ocomp_congr (RLaws) ((congrArg (· ++ [dW]) hh.symm).trans (cellWord_tensor Y N R' X E HB wT))
      ((congrArg (· ++ [dW]) hh.symm).trans (cellWord_tensor Y N R' X E HB wT)) rfl hS₀
      ((RecordDatum.heq_otensor_congr (RLaws) hh.symm hh.symm rfl rfl hE HEq.rfl).trans w2.symm)).trans
      (heq_of_eq c)
  -- the untwisted whole action is a bimodule map
  have hT : RecordDatum.otwist (lawsb) k
      (RecordDatum.ocomp (lawsb) S₀ (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW]))) =
      RecordDatum.ocomp (lawsb) (V.turnedSideRU B v hH)
        (RecordDatum.otensor (lawsb) (V.e v) (RecordDatum.oid (lawsb) [dW])) := by
    rw [RecordDatum.otwist_ocomp (lawsb) k hS₀l, RecordDatum.otwist_otensor, RecordDatum.otwist_oid, ← hS, ← he₀]
  have hob : (Rb).OBimod (lawsb) (RecordDatum.ocomp (lawsb) (V.turnedSideRU B v hH)
      (RecordDatum.otensor (lawsb) (V.e v) (RecordDatum.oid (lawsb) [dW]))) :=
    RecordDatum.obimod_ocomp (RecordDatum.RecordVacua.obimod_turnedSideRU hB v hH)
      (RecordDatum.obimod_otensor (V.obimod_e v) (RecordDatum.obimod_oid (lawsb) _))
  have hinv := RecordDatum.otwist_otwist_inv (lawsb) k⁻¹
    (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) hS₀l
      (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW])))
  rw [inv_inv, hT] at hinv
  have hA₁b : (Rb).OBimod (lawsb)
      (RecordDatum.ocomp (lawsb) S₀ (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW]))) :=
    hinv ▸ RecordDatum.obimod_otwist (lawsb) k⁻¹ hob
  have hA₁b' : (Rn).OBimod (RLaws)
      (RecordDatum.ocomp (lawsb) S₀ (RecordDatum.otensor (lawsb) e₀ (RecordDatum.oid (lawsb) [dW]))) := hA₁b
  have hq := realNat_leftRight_osquare_of Y N R' X E hK hO hAa hr (realNat_id_wireSingle Y N R' X E hK hO true) hc
    hh rfl rfl (f₁ := RecordDatum.ocast (Rn)
        (show cellWord Y N R' X E (wT ⊗ H) = cellWord Y N R' X E wT ++ cellWord Y N R' X E H from
          (cellWord_tensor Y N R' X E wT H).symm) rfl (realNat Y N R' X E hK hO r hr)) hA₁
    (RecordDatum.heq_ocast _ _ _) hA₁b'
    (RecordDatum.leftLinear_ocast _ _ ((Rn).leftLinear_leftExtend (RLaws) _))
  exact hq

set_option maxHeartbeats 700000 in
/-- **The whole turned left action of vacua with realized block data commutes with a twisted realized right leg**
(Lemmas 15.17 and 15.18): for vacua of the datum with bent coupons whose
passages through `d` and charts at `v` are the twists by `k` of the realized block passages and charts and whose
projection there is the twist of the realization of a host map `e`, every right leg `r` on `d` commuting with the
turned actions of both blocks, natural for the extra words, gives
`α⁻¹ (W ▷ x) f = (h ◁ f) W` for the whole turned left action `W` and the twisted realization `f` of `r`. -/
theorem wholeTurnedR_leftRightComm_realNat (hpiv : (Rn).PivotalBends') (V : RecordDatum.RecordVacua (lawsb))
    (B : V.BlockLetterActs dW) (hB : B.Obimod) (k : (Rb).Perms) (v : V.V) (ξ : X.L.K)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hP : ∀ b, B.passD v b = RecordDatum.otwist (lawsb) k (cellBlockPass Y N R' X E hK hO b true))
    (hF : ∀ b, B.chart v b = RecordDatum.otwist (lawsb) k (cellChartRec Y N R' X E hK hO b))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (r : wT ⊗ H ⟶ wT) (hr : r.hom ∈ (EActY).actual)
    (hrc : ∀ b, Chains.LeftRightComm (cellTurnD Y b) r) (hNr : CellNatural Y N R' X E r) :
    (α_ (V.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y N R' X E H⟩).inv ≫
        (V.wholeTurnedR B ξ v hH ▷ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb) (twistedLegR Y N R' X E hK hO k r hr) =
      (V.rH v ◁ RecordDatum.wordRd (lawsb) (twistedLegR Y N R' X E hK hO k r hr)) ≫ V.wholeTurnedR B ξ v hH := by
  have hS := V.turnedSideRU_eq_otwist B (fun _ => k) v hH (fun b => cellBlockPass Y N R' X E hK hO b true)
    (fun b => cellChartRec Y N R' X E hK hO b) hP hF
  have hR := (RecordDatum.obimod_rightActD (laws := lawsb) dW B.hdd).1
  have hf₁ : (Rb).LeftLinear (RecordDatum.ocast (Rb)
      (show cellWord Y N R' X E (wT ⊗ H) = ([dW] : List (Fin (Rn).letters)) ++ cellWord Y N R' X E H from
      (cellWord_tensor Y N R' X E wT H).symm)
      (show cellWord Y N R' X E wT = [dW] from rfl) (realNat Y N R' X E hK hO r hr)) :=
    RecordDatum.leftLinear_ocast _ _ ((Rn).leftLinear_leftExtend (RLaws) _)
  have hf : (Rb).OBimod (lawsb) (twistedLegR Y N R' X E hK hO k r hr) :=
    RecordDatum.obimod_otwist (lawsb) k (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO hr hNr))
  refine RecordDatum.RecordVacua.wholeTurnedR_leftRightComm hB ξ v hH k ?_ hS he₀ hf₁ hf ?_
  · exact RecordDatum.leftLinear_ocast _ _ (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb)
      (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) hR _)
        _) _)
  have hb := (heq_realNat_cellSideRU_base Y N R' X E hK hO (cupWire_actual Y) hpiv).symm
  have h := wholeSide_osquare_realNat Y N R' X E hK hO V hB k v hH
    (RecordDatum.leftLinear_ocast _ _ (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb)
      (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) hR _)
        _) _)) hS ((RecordDatum.heq_ocast _ _ _).trans hb) he he₀ hE r hr hrc
  exact h

/-- **The whole turned left action commutes with the twisted realized right leg of a chart** (Lemmas 15.17 and 15.18):
for a chart `χ` whose right leg crosses the right actions of both blocks (`LegsCrossBlocks`) and is natural for the
strands of the vacuum lifts (`LegsNatural`) and for the extra words, the whole turned left action of vacua with
realized block data commutes with the twisted realization of the leg. -/
theorem wholeTurnedR_legComm_realNat (hpiv : (Rn).PivotalBends') (V : RecordDatum.RecordVacua (lawsb))
    (B : V.BlockLetterActs dW) (hB : B.Obimod) (k : (Rb).Perms) (v : V.V) (ξ : X.L.K)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hP : ∀ b, B.passD v b = RecordDatum.otwist (lawsb) k (cellBlockPass Y N R' X E hK hO b true))
    (hF : ∀ b, B.chart v b = RecordDatum.otwist (lawsb) k (cellChartRec Y N R' X E hK hO b))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχc : Y.LegsCrossBlocks χ)
    (hχn : Y.LegsNatural χ) (hr : (Y.cellLegRW χ).hom ∈ (EActY).actual)
    (hNr : CellNatural Y N R' X E (Y.cellLegRW χ)) :
    (α_ (V.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y N R' X E H⟩).inv ≫
        (V.wholeTurnedR B ξ v hH ▷ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb) (twistedLegR Y N R' X E hK hO k (Y.cellLegRW χ) hr) =
      (V.rH v ◁ RecordDatum.wordRd (lawsb) (twistedLegR Y N R' X E hK hO k (Y.cellLegRW χ) hr)) ≫
        V.wholeTurnedR B ξ v hH :=
  wholeTurnedR_leftRightComm_realNat Y N R' X E hK hO hpiv V B hB k v ξ hH hP hF he he₀ hE (Y.cellLegRW χ) hr
    (fun b => cellTurnD_leftRightComm Y b (Y.cellLegRW χ) (hχn b) (hχc b)) hNr

end RNatCell

end SymPlGH.Evaluation.Odd.Record
