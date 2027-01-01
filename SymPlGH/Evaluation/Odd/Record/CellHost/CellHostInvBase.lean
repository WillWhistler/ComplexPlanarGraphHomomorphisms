module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRealizeWire
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The involutivity of the crossings of the realized host at the base for the slot twists (Lemmas 15.17 and 15.16)

The proof of Lemma 15.17 (the relative crossing between the transports at two independent slot pairs, whose
square with the reverse is the identity), Lemma 15.16.

The record cable of the realized host through its own word is the realization, in pairs of host coordinates, of the
cable of the cut passages (`letterCable_host_pairs`). The crossing of the host with its slot twist, and the twist of
the reverse crossing, are then realizations of `B · T · A` and `A · α(T) · B` with `A = e ⊗ α(e)`, `B = α(e) ⊗ e`, so
the base identity of `ofOrbit_hinv_of_base` at a slot twist is the identity `(A · α(T) · B) · (B · T · A) = A` of the
realized matrices (`hinv_base_of_mat`).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord Notation.BBY Notation.PcY Notation.TPk

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


open scoped Notation.cU Notation.TcY_aaY

/-- The cable of the cut passages through the word of the realization list, in pairs of coordinates of the host. -/
abbrev hostCabMat : Matrix (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U)))
    (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U))) ℂ :=
  reix (twPairL Y (U := U) U).symm (twPairR Y (U := U) U).symm ((CTY) (TcY))

/-- The projection beside a slot conjugate of the projection, in pairs of coordinates of the host. -/
abbrev hostEEkMat (f g : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U))
    (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    Matrix (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U)))
      (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U))) ℂ :=
  openWhiskerRight (Fine.wordTy (YB) ((CBaseY) U)) f * openWhiskerLeft (cU) g

include K in
/-- **The record cable of the realized host through its own word in pairs of host coordinates.** -/
theorem letterCable_host_pairs
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (hT : MatOverL X.L (hostCabMat Y Pp)) :
    RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass (cellHostWord Y N R' X E U) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) hT := by
  have hC := hostCable_actual Y K Pp ((AlphY).rword U)
  have l1 := letterCable_host_of_eq Y N R' X E hK hO K Pp pass hpass U (cellWord_wireListWord_rword Y N R' X E U)
  have l2 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (aaY) (aaY) (twPairL Y (U := U) U).symm (twPairR Y (U := U) U).symm
    (realNat_overL Y N R' X hO hC) hT
  have cL : (aaY).trans (twPairL Y (U := U) U).symm =
      twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U) :=
    (congrArg (fun f => Equiv.trans f (twPairL Y (U := U) U).symm) (twPairL_coords Y N R' X E U
      (cellWord_wireListWord_rword Y N R' X E U) (cellWordEquiv Y N R' X E U)
      (cellWordEquiv_wireListWord_rword Y N R' X E U)).symm).trans
      ((Equiv.trans_assoc _ _ _).trans ((congrArg _ (Equiv.self_trans_symm _)).trans (Equiv.trans_refl _)))
  have cR : (aaY).trans (twPairR Y (U := U) U).symm =
      twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U) :=
    (congrArg (fun f => Equiv.trans f (twPairR Y (U := U) U).symm) (twPairR_coords Y N R' X E U
      (cellWord_wireListWord_rword Y N R' X E U) (cellWordEquiv Y N R' X E U)
      (cellWordEquiv_wireListWord_rword Y N R' X E U)).symm).trans
      ((Equiv.trans_assoc _ _ _).trans ((congrArg _ (Equiv.self_trans_symm _)).trans (Equiv.trans_refl _)))
  refine l1.trans (Eq.trans ?_ l2.symm)
  exact RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) cL.symm cR.symm rfl _ _

include K in
/-- **The involutivity of the crossings of the realized host at the base for a slot twist, from the matrices**
(Lemmas 15.17 and 15.16): with `A = e ⊗ α(e)`, `B = α(e) ⊗ e` and `T` the cable of the cut passages in pairs of
host coordinates, the identity `(A · α(T) · B) · (B · T · A) = A` of the realized matrices gives the base identity
of `ofOrbit_hinv_of_base` at the slot twist with old slot move `g₀`. -/
theorem hinv_base_of_mat
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    (hmat : (hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)) *
        (kronConj (Y.O.res.α g₀) (hostCabMat Y Pp) *
          hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e))) *
      (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e) *
        (hostCabMat Y Pp * hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e)))) =
      hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e))) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otwist (RLaws) k (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
          (RecordDatum.otwist (RLaws) k⁻¹ (cellHostE Y N R' X E hK hO K)) pass))
        (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
          (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) pass) =
      RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) := by
  have he := CellWordCode.he K
  have hC := hostCable_actual Y K Pp ((AlphY).rword U)
  have hEo := realNat_overL Y N R' X hO he
  have hEl := realNat_leftLin Y he
  have hKo := kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) he g₀
  have hKl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (kronConj (Y.O.res.α g₀) ((CTY) e)) :=
    Fine.leftLin_kronConj (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
      hEl
  have hTo : MatOverL X.L (hostCabMat Y Pp) := fun _ _ => realNat_overL Y N R' X hO hC _ _
  have hTl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (hostCabMat Y Pp) :=
    leftLin_reix (realNat_leftLin Y hC) _ _
  have hKTo : MatOverL X.L (kronConj (Y.O.res.α g₀) (hostCabMat Y Pp)) :=
    (congrArg (MatOverL X.L) (Fine.kronConj_reix _ _ _ _)).mpr
      (fun _ _ => kronConj_cellTransport_overL (Y := Y) (N := N) (R' := R') (X := X) (hO := hO) hC g₀ _ _)
  have hKTl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (kronConj (Y.O.res.α g₀) (hostCabMat Y Pp)) :=
    Fine.leftLin_kronConj (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
      hTl
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have lA : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι)
      (hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e))) :=
    Fine.leftLin_mul (leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2
      (Y.O.res.compPass_mul' _) hKl) (leftLin_openWhiskerRight hEl)
  have lB : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι)
      (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e)) :=
    Fine.leftLin_mul (leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2
      (Y.O.res.compPass_mul' _) hEl) (leftLin_openWhiskerRight hKl)
  have hAo : MatOverL X.L (hostEEkMat Y (U := U) ((CTY) e) (kronConj (Y.O.res.α g₀) ((CTY) e))) :=
    (RecordDatum.openWhiskerRight_overL hEo).mul
      (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK _) hKo)
  have hBo : MatOverL X.L (hostEEkMat Y (U := U) (kronConj (Y.O.res.α g₀) ((CTY) e)) ((CTY) e)) :=
    (RecordDatum.openWhiskerRight_overL hKo).mul
      (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK _) hEo)
  have hEk : RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K) = realMat Y N R' X E hK hO _ hKo :=
    otwist_realNatAt Y N R' X E hK hO k g₀ hg₀ he (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)
  have hE0 : cellHostE Y N R' X E hK hO K = realMat Y N R' X E hK hO _ hEo := rfl
  have tA : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
      (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) hAo := by
    rw [hEk, hE0]
    exact otensor_realMat Y N R' X E hK hO hEl hKl hEo hKo
  have tB : RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
      (cellHostE Y N R' X E hK hO K) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) hBo := by
    rw [hEk, hE0]
    exact otensor_realMat Y N R' X E hK hO hKl hEl hKo hEo
  have hL := letterCable_host_pairs Y N R' X E hK hO K Pp pass hpass hTo
  have hLk : RecordDatum.letterCable (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
      (fun c => RecordDatum.otwist (RLaws) k (pass c)) (cellHostWord Y N R' X E U) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) hKTo :=
    (RecordDatum.otwist_letterCable (RLaws) k _ pass _).symm.trans ((congrArg (RecordDatum.otwist (RLaws) k) hL).trans
      (otwist_cellRealizeAtL Y N R' X E hK hO k g₀ hg₀ (aaY) (aaY) hTl hTo hKTo))
  have hY : RecordDatum.otwist (RLaws) k (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
      (RecordDatum.otwist (RLaws) k⁻¹ (cellHostE Y N R' X E hK hO K)) pass) =
      RecordDatum.vcrossOf (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
        (cellHostE Y N R' X E hK hO K) (fun c => RecordDatum.otwist (RLaws) k (pass c)) := by
    rw [RecordDatum.otwist_vcrossOf (RLaws) k _ pass he₀.1, RecordDatum.otwist_otwist_inv (RLaws) k he₀.1]
  have i1 := RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) lA hTl hAo hTo (hTo.mul hAo)
  have i2 := RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) (Fine.leftLin_mul lA hTl) lB (hTo.mul hAo) hBo (hBo.mul (hTo.mul hAo))
  have j1 := RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) lB hKTl hBo hKTo (hKTo.mul hBo)
  have j2 := RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) (Fine.leftLin_mul lB hKTl) lA (hKTo.mul hBo) hAo (hAo.mul (hKTo.mul hBo))
  have k1 := RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) (aaY) hK
    (oldUnitCol_overL Y N R' X hO) (Fine.leftLin_mul (Fine.leftLin_mul lA hTl) lB)
    (Fine.leftLin_mul (Fine.leftLin_mul lB hKTl) lA) (hBo.mul (hTo.mul hAo)) (hAo.mul (hKTo.mul hBo))
    ((hAo.mul (hKTo.mul hBo)).mul (hBo.mul (hTo.mul hAo)))
  have hZ : RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
      (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) pass =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) (hBo.mul (hTo.mul hAo)) := by
    exact (congrArg₂ (RecordDatum.ocomp (RLaws)) tB ((congrArg₂ (RecordDatum.ocomp (RLaws)) hL tA).trans i1)).trans i2
  have hYm : RecordDatum.vcrossOf (RLaws) (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))
      (cellHostE Y N R' X E hK hO K) (fun c => RecordDatum.otwist (RLaws) k (pass c)) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (aaY) (aaY) hK
        (oldUnitCol_overL Y N R' X hO) (hAo.mul (hKTo.mul hBo)) := by
    exact (congrArg₂ (RecordDatum.ocomp (RLaws)) tA ((congrArg₂ (RecordDatum.ocomp (RLaws)) hLk tB).trans j1)).trans
      j2
  exact (congrArg₂ (RecordDatum.ocomp (RLaws)) (hY.trans hYm) hZ).trans (k1.trans
    ((RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) rfl rfl hmat _ _).trans tA.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
