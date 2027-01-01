module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrandLaws
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDPinCutGen
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandPass
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyWordMeet
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The rule at the cut caps at the words of the wires (Section 15)

Lemma 15.17.

* `cellPinCopy_sortedRule_sortsLeftD_wire`: **the rule of the partial merges of the copies at the bundle pairs at the
  word of a list `l` of the letters `W`, `Wᵛ`, for every member `G` of the bend frame placement**:
  `cellPinCopy_sortedRule_sortsLeftD_pinCut_gen` with the passage of the strand carried to the pair of the cell
  (`carriedAt_pair₀_strandPass`), the carried word of the wires realized by a unitary (`copyWire_unitary`,
  `copyTransport_id_of_wire`); empty coordinates give the rule trivially.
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

include X E in
/-- **The rule of the partial merges of the copies at the bundle pairs at a word of the wires, for every member `G` of
the bend frame placement** (Lemma 15.17). -/
theorem strandPinCopy_sortedRule_sortsLeftD_wire (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z) (hL : StrandCopyLaws Y A g Z eZ ec p)
    (l : List Bool)
    {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    (hS : ((cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).bendWireFramePlacement R' Y.xfer Y.roots C
      Y.conj Y.keep X E false).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l))))
        (.prod .ref (.word (cwd (wireListWord Y l)))) G)
    (hG : FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l))))
      R'.ι Jm G)
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O) :
    sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y (NYD) (fun t => (sc t).U) A g Z eZ p (wireListWord Y l)) cB *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
          ((FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (embD) (fun t => (CBaseY) (sc t).U)
            (eID) (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
              ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
      (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
          ((FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (embD) (fun t => (CBaseY) (sc t).U)
            (eID) (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
              ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
          (1 : Matrix (Wv A) (Wv A) ℂ)) *
        sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y (NYD) (fun t => (sc t).U) A g Z eZ p (wireListWord Y l)) cB := by
  rcases isEmpty_or_nonempty (Fin Y.O.k) with hk | hk
  · exact Matrix.ext fun i _ => (hk.false i.1.1).elim
  rcases isEmpty_or_nonempty (Wv (wireListWord Y l)) with hw | hw
  · exact Matrix.ext fun i _ => (hw.false i.1.2.2).elim
  obtain ⟨htens, hrange, hpin, -, habs, hGV, Pn, hP, hnat⟩ := hL
  have hVu := copyWire_unitary Y (cellPair₀ Y) l
  have h1 := copyTransport_id_of_wire Y (allLetters_cellWordAtPair Y (cellPair₀ Y) (wireListWord_wire Y l))
  have hV : (FCTY) FId[cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y l)] = 1 := by
    kernel_exact h1
  have k := strandPinCopy_sortedRule_sortsLeftD_pinCut_gen Y hper sc kc Dd L R' X E hrank A g Z eZ p ec hpin habs Pn hP hnat (wireListWord Y l) hG
    (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
      ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) rfl cB (by kernel_exact hGV l) htens hrange hV hVu hS
  kernel_exact k

include X E in
/-- **The rule of the partial merges of the copies at the bundle pairs at a word of the wires, for every member `G` of
the bend frame placement** (Lemma 15.17). -/
theorem cellPinCopy_sortedRule_sortsLeftD_wire (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (x : Bool)
    (l : List Bool)
    {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    (hS : ((cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).bendWireFramePlacement R' Y.xfer Y.roots C
      Y.conj Y.keep X E false).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l))))
        (.prod .ref (.word (cwd (wireListWord Y l)))) G)
    (hG : FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l))))
      R'.ι Jm G)
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O) :
    sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NYD) (fun t => (sc t).U) x (wireListWord Y l)) cB *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
          ((FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (embD) (fun t => (CBaseY) (sc t).U)
            (eID) (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
              ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
      (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
          ((FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (embD) (fun t => (CBaseY) (sc t).U)
            (eID) (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
              ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
            (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
          (1 : Matrix (Xc x) (Xc x) ℂ)) *
        sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NYD) (fun t => (sc t).U) x (wireListWord Y l)) cB :=
  by kernel_exact strandPinCopy_sortedRule_sortsLeftD_wire (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (hrank := hrank) (l := l) (hS := hS) (hG := hG) (cB := cB) (ec := 𝟙 _) (hL := by kernel_exact vacStrand_copyLaws Y Y.lxfer x) (R' := R') (X := X) (E := E) (sc := sc) (hper := hper) (kc := kc) (Dd := Dd) (L := L) (G := G) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
