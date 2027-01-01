module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreKE
public import SymPlGH.Util.KernelRefl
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
  Notation.KTg_2 Notation.PJXg Notation.KTp_KTc

/-- The word of the code of the centre carried to a pair is the word of the vacuum pair at the pair. -/
theorem centre_pair_word (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (d : PositionPair S.outer Y.O) :
    copyWordAt Y d (ZC).U = copyPairWord Y d :=
  rfl

/-- **A map equal to the adjoint passage of the strand of `x` through a word has, read through maps of coordinates,
the transport of the adjoint passage of the strand through any equal word.** -/
theorem strand_sub_heq_word (x : Bool) {I J : Type} {W W' : Detectors.Alpha.AWords (FObjY)} (h : W = W')
    (g : W ⊗ copyLiftLetter Y x ⟶ copyLiftLetter Y x ⊗ W) (hg : g = copyStrandPassFAdj Y x W)
    (e₁ : I → Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x ⊗ W)))
    (e₂ : J → Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (W ⊗ copyLiftLetter Y x)))
    (e₁' : I → Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x ⊗ W')))
    (e₂' : J → Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (W' ⊗ copyLiftLetter Y x)))
    (h₁ : HEq e₁ e₁') (h₂ : HEq e₂ e₂') :
    (copyTransport Y g).submatrix e₁ e₂ = (copyTransport Y (copyStrandPassFAdj Y x W')).submatrix e₁' e₂' := by
  subst h hg
  cases h₁
  cases h₂
  rfl

/-- An equation `X R = A R` gives `X R = B R` for `A = B`. -/
theorem mul_right_transfer {I J K' : Type} [Fintype J] {X A B : Matrix I J ℂ} {R : Matrix J K' ℂ} (hc : A = B)
    (hE : X * R = A * R) : X * R = B * R :=
  hc ▸ hE

set_option maxHeartbeats 1600000
/-- The comparison in the chart of all the shores with the strand passage through the word of the vacuum pair gives
that through the word of the code of the centre carried to the pair. -/
theorem centre_hE_pair (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (x : Bool)
    (d : PositionPair S.outer Y.O) (hE : XPg x d * RZg x d = KTp x d * RZg x d) :
    XPg x d * RZg x d = KTg x d * RZg x d := by
  have hc := Y.strand_sub_heq_word x (Y.centre_pair_word Hz d).symm (copyStrandPassFAdj Y x (copyPairWord Y d)) rfl
    (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x)) (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x)) HEq.rfl HEq.rfl
  exact mul_right_transfer hc hE
set_option maxHeartbeats 200000


/-- The transport of the crossing of the vacuum pair of `d` with the lift is that of the adjoint passage of the
strand of the lift through the word of the vacuum pair. -/
theorem copyPairCross_transport (d : PositionPair S.outer Y.O) (x : Bool) :
    copyTransport Y (copyPairCross Y d x) = copyTransport Y (copyStrandPassFAdj Y x (copyPairWord Y d)) := by
  kernel_exact congrArg (copyTransport Y) (Y.copyPairCross_eq d x)

/-- `copyPairCross_transport` read on the coordinates of the code of the centre beside the lift. -/
theorem centre_cross_sub (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (d : PositionPair S.outer Y.O)
    (x : Bool) : KTc x d = KTp x d := by
  kernel_exact congrArg (fun M => Matrix.submatrix M (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x)))
    (Y.copyPairCross_transport d x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
