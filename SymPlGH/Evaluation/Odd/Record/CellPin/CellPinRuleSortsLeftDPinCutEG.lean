module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDPinCut
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyXSorted
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsDReadFix
public import SymPlGH.Evaluation.Odd.Record.SortedSummandFix
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRangeFixed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The summand of the pairs at the cut caps lies in the range of the word of the pins (Section 15)

Lemma 15.17 (A is an actual supported object in a word extended by zero on its ambient word
through the isometric inclusion), Lemma 15.17.

* `copyRangeFixed_of_fix`: a conjugate `Pm M Pmᴴ` read on the base word of `U` lies in the range of the realization
  of `U` when the transport of the identity of `U` fixes `Pm`;
* `cellPin_EG`: **the premise `hEG` of the rule at the cut caps**, for a representative supported on the regular
  range: the transported identity of `U` carries the pinned merges to themselves after the transported identity of
  the copy word of `Sw'` (the cut caps and the interchange law), which fixes each copy of the regular part of the
  presentation (`pinCopyJ_fix_copyPresent` with the roles of `Sw'` and `Sw''` exchanged), so it fixes the left factor
  of the summand (`merged_pin_fix`).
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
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
  Notation.HutY_2 Notation.StrandY_2 Notation.GW Notation.FId Notation.SwD_pD_etc Notation.V0 Notation.PrX_NN_etc
  Notation.IPr_JwR

set_option hygiene false in
local notation "IJ" => adjoinedIota S.outer Y.O (Σ t, Cd.X (Sum.inr t)) Cd.newEnum

open scoped Notation.αS Notation.γS

/-- **A conjugate `Pm M Pmᴴ` read on the base word of `U` lies in the range of the realization of `U`** when the
transport of the identity of `U`, read on the coordinates, fixes `Pm`. -/
theorem copyRangeFixed_of_fix {U : Detectors.Alpha.AWords (FObjY)} {Wab : Type} [Fintype Wab] [DecidableEq Wab]
    (e : Wab ≃ FYw[U]) {Zt : Type} [Fintype Zt] [DecidableEq Zt] (Pm : Matrix (Fin Y.O.k × Wab) Zt ℂ)
    (hP : ((FCTY) (𝟙 U)).submatrix (Prod.map id e) (Prod.map id e) * Pm = Pm)
    (Sm : Matrix (Fin Y.O.k × Wab) (Fin Y.O.k × Wab) ℂ) (Mi : Matrix Zt Zt ℂ) (hS : Sm = Pm * Mi * Pmᴴ) :
    CopyRangeFixed Y U (Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e) ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      Sm) := by
  have hTs := copyTransport_id_adjoint Y U
  have r := copyTransport_rproj_eq Y U
  have f := fix_of_resolved_reindex ((FCTY) (𝟙 U)) ((Equiv.refl (Fin Y.O.k)).prodCongr e) Pm
    (fun _ : Unit => (1 : Matrix Zt Zt ℂ)) (by simp) (fun _ => Pm) (fun _ => Matrix.mul_one _) (fun _ => hP) hTs
    Sm Mi hS
  exact ⟨(congrArg (fun M => M * Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      ((Equiv.refl (Fin Y.O.k)).prodCongr e) Sm) r).trans f.1,
    (congrArg (fun M => Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      ((Equiv.refl (Fin Y.O.k)).prodCongr e) Sm * M) r).trans f.2⟩

/-- A fixed matrix transported along an equality. -/
theorem fix_transport {A B : Type} [Fintype A] {Pm : Matrix A A ℂ} {Xm Xm' : Matrix A B ℂ} (h : Pm * Xm = Xm)
    (hX : Xm = Xm') : Pm * Xm' = Xm' := by
  subst hX
  exact h

/-- A commutation `T N = N Q` transported along `N = N'`, `Q = Q'`. -/
theorem comm_transport {A B : Type} [Fintype A] [Fintype B] {Tm : Matrix A A ℂ} {Nm Nm' : Matrix A B ℂ}
    {Qm Qm' : Matrix B B ℂ} (h : Tm * Nm = Nm * Qm) (hN : Nm = Nm') (hQ : Qm = Qm') : Tm * Nm' = Nm' * Qm' := by
  subst hN hQ
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
