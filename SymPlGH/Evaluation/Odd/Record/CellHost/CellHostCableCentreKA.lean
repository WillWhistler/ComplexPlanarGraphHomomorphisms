module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentre
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGradeK
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCentreCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The host comparison of the code of the centre: its strand form at a position pair (Lemmas 15.17 and 13.27)

See Lemmas 15.17 and 13.27.

The statements of `CellHostCableGrade` for the code of the centre with its lift data (`centreLiftData`), the vacuum
lifts of the joint family in place of the vacuum lifts:

* `stepOne_vac_Q`, `stepOne_vac_Q_at`: the slot conjugate of the transported range of the lift word;
* `centre_cols_eq`, `centre_rows_eq`, `centre_wire_split`, `centre_k_read`, `centre_ha_read`, `centre_td_read`,
  `centre_aq_read`, `centre_rz_read`: the readings in the chart of all the shores;
* `centre_strand_of_E`: **the strand form of the host comparison of the code of the centre**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.LObjY Notation.RY
  Notation.EWY Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.UC Notation.WC Notation.FmY Notation.c0Y
  Notation.ExtF Notation.hLY Notation.hWY Notation.TC Notation.uLY Notation.WTF Notation.ActF Notation.SidesF
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB SymPlGH.Evaluation.Odd.Record.Notation.GC
  Notation.ZC Notation.WL Notation.TL Notation.CBaseY Notation.CTY Notation.TZR' Notation.TZL' Notation.TVR'
  Notation.TVL' Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY
  Notation.FamY Notation.AWY Notation.HostY Notation.BWY Notation.WTY Notation.CRdY Notation.CRY Notation.WAY
  Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.FBWY Notation.FWAY Notation.UcY Notation.ULY Notation.BTY Notation.FFamY
  Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord Notation.crLetter Notation.LFX Notation.QFX
  Notation.LCX Notation.QCX Notation.PFL Notation.FEDagY Notation.uX Notation.TLX Notation.CWE Notation.RZg_RPg_etc
  Notation.KTg_2 Notation.PJXg

/-- Lift data with the same lifts and realizations have the same passages of the lift word. -/
theorem liftU_congr {cs : Y.CellSortCode} {Ls Ls' : Y.CellLiftData cs} {a b : Bool ⊕ Bool}
    (K₀ : Y.liftPairWord a b ⟶ UC cs) (ha : Ls.a = a) (hb : Ls.b = b) (hK : HEq Ls.K K₀) (ha' : Ls'.a = a)
    (hb' : Ls'.b = b) (hK' : HEq Ls'.K K₀) (t : WireTree) : Ls.U t = Ls'.U t := by
  have key : ∀ {a b a' b' : Bool ⊕ Bool} (K : Y.liftPairWord a b ⟶ UC cs) (K' : Y.liftPairWord a' b' ⟶ UC cs),
      a = a' → b = b' → HEq K K' → Y.liftPassOf K t = Y.liftPassOf K' t := by
    intro a b a' b' K K' h₁ h₂ h₃
    subst h₁ h₂
    cases h₃
    rfl
  exact (CellLiftData.U_eq_passOf Y Ls t).trans ((key Ls.K Ls'.K (ha.trans ha'.symm) (hb.trans hb'.symm)
    (hK.trans hK'.symm)).trans (CellLiftData.U_eq_passOf Y Ls' t).symm)

/-- A statement about the slot conjugate of the transported passages of the lift word of lift data holds for lift data
with the same lifts and realizations. -/
theorem kronU_transfer (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode} {L L' : Y.CellLiftData cs}
    (t : WireTree) {M : type_of% (kronConj (Y.O.res.α g) ((CTY) (L.U t).hom))}
    (st : kronConj (Y.O.res.α g) ((CTY) (L.U t).hom) = M) {a b : Bool ⊕ Bool} (K₀ : Y.liftPairWord a b ⟶ UC cs)
    (ha : L.a = a) (hb : L.b = b) (hK : HEq L.K K₀) (ha' : L'.a = a) (hb' : L'.b = b) (hK' : HEq L'.K K₀) :
    kronConj (Y.O.res.α g) ((CTY) (L'.U t).hom) = M := by
  rw [← Y.liftU_congr K₀ ha hb hK ha' hb' hK' t]
  exact st

section Coords

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (x : Bool) (d : PositionPair S.outer Y.O)


set_option maxHeartbeats 1600000
/-- The coordinates of the centre code beside the lift at a pair, through the copy of the code word, are the
coordinates of the code beside the lift read in the chart of all the shores. -/
theorem centre_cols_eq :
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (ZC).U).symm.prodCongr (liftBaseEquiv Y x).symm)).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (ZC).U) (copyLiftLetter Y x)).symm) =
    (RHc (ZC) x).trans (CWE (TC (ZC) ++ TLX x)) := by
  cases x <;> exact Equiv.ext fun _ => rfl
set_option maxHeartbeats 200000


set_option maxHeartbeats 1600000
/-- The coordinates of the lift beside the centre code at a pair, read in the chart of all the shores. -/
theorem centre_rows_eq :
    copyRowsAt Y (copyLiftLetter Y x) (copyWordAt Y d (ZC).U) (liftBaseEquiv Y x) (copyBaseEquiv Y d (ZC).U) =
    (CCc (ZC) x).trans (CWE (TLX x ++ TC (ZC))) := by
  cases x <;> exact Equiv.ext fun _ => rfl
set_option maxHeartbeats 200000


set_option maxHeartbeats 1600000
/-- **The strand passage of the centre code at a pair, read in the chart of all the shores.** -/
theorem centre_k_read : KXc (ZC) x d = (KTg x d).submatrix (CCc (ZC) x) (RHc (ZC) x) :=
  (pairsRead_strand_adj Y x d (ZC).U).trans
    (sub_trans_eq _ (Y.centre_rows_eq Hz x d) (Y.centre_cols_eq Hz x d))
set_option maxHeartbeats 200000


set_option maxHeartbeats 1600000
/-- **The host passage of the centre code at a pair, read in the chart of all the shores** (`stepOne_vac_at`). -/
theorem centre_ha_read :
    HAc (AXd d) (Y.centreLiftData Hz) (ZC) x = (XPg x d).submatrix (CCc (ZC) x) (RHc (ZC) x) := by
  have st := Y.kronU_transfer (pairSwap Y (cellPair₀ Y) d) (L' := Y.centreLiftData Hz) (TT x)
    (Y.stepOne_vac_at d Hz _ ((AlphY).rword (cellLiftLetter Y x)) (Y.centreLiftQ_both Hz (Y.centre_hn Hz))
      (Y.centreLiftU_both_list Hz (Y.centre_hn Hz) _)) (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (ZC)).hom) rfl rfl (heq_of_eq rfl) rfl rfl (heq_of_eq rfl)
  have hf := form_eq_submatrix ((CTY) ((Y.centreLiftData Hz).U (TT x)).hom) (CCc (ZC) x) (RRc (ZC) x)
    (Equiv.prodAssoc _ _ _).symm
  have kc := kron_conj_submatrix (AXd d) ((CTY) ((Y.centreLiftData Hz).U (TT x)).hom) _ _ (CCc (ZC) x) (RHc (ZC) x)
    (fun _ => rfl) (fun _ => rfl)
  have ex := congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) ((Y.centreLiftData Hz).U (TT x)).hom))
    (Y.cellExch_eq_pairSwap' d)
  exact (congrArg (fun M => (ALc (AXd d) (BXc x × WuC (ZC))) * M * (ARc (AXd d) (WuC (ZC) × BXc x))) hf).trans
    (kc.trans (congrArg (fun M => M.submatrix (CCc (ZC) x) (RHc (ZC) x)) (ex.trans st)))
set_option maxHeartbeats 200000


end Coords

end RNatCell

end SymPlGH.Evaluation.Odd.Record
