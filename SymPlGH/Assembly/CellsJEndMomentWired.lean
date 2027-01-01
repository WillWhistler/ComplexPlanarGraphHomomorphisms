module

public import SymPlGH.Assembly.CellsJEndMomentPass
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Assembly.CellsJEndMomentRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentK
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The data of the end-cut moment at every cell, with the passage and the total moment wired

See Lemma 15.17.

The leaf `hfk` of `cellsJOneColumn_of_endMoment` (`cellsJEndMomentData_wired`): `cellsJEndMomentData_of` with the
naturality of `f fᴴ` on the first passage (`cellsJEnd_hS`) and the total moment on the first fused letter
(`RNatCell.cellsJ_endMoment_eig`) and the scaled-isometric range of the first unit insertions (`cellsJEnd_hrangeOf`),
from the trace of the block at the copied point pair of the cut end cut (`hcut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.cwD Notation.ActC
  SymPlGH.Notation.KJ Notation.QJ Notation.KZs Notation.FH_2 Notation.JDc Notation.MDc Notation.ZAc

set_option hygiene false in
local notation "EndCY" => cellEndCutPass cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
  cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv cell.lxfer cell.gradeVe_corner
  cell.gradeVe_mem cell.gradeVe_pos

open scoped Evaluation.Odd.Record.Notation.EDagY_YB_etc
set_option hygiene false in
local notation "FPY" => cellFineProj cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
  (C := C)
  (finite := finite)

open scoped Evaluation.Odd.Record.Notation.ExtCY Evaluation.Odd.Record.Notation.CBaseY_EActY
set_option hygiene false in
local notation "CRY" => cellLastRead cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res
  cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
  (cpass_whole cell.O.res
  cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR)
  cell.positive cell.conj
  cell.keep cell.roots cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

open scoped Evaluation.Odd.Record.Notation.PosEY Evaluation.Odd.Record.Notation.CoY

/-- **The data of the end-cut moment at every cell**: the leaf `hfk` of
`cellsJOneColumn_of_endMoment` from the trace of the block at the copied point pair of the cut end cut (`hcut`). -/
theorem cellsJEndMomentData_wired
    (hcut : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        (RNatCell.probeBlk cell (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace =
          (PassedCarrier.mat (cell.jFineCut.cEndCutPass cell.jEndScale)).trace) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ∃ (f : Matrix (KJ j).H (KZs).H ℂ) (k : ℂ) (A : (KZs).H → Matrix (Fin q) (Fin q) ℂ),
          (∀ z, A z ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) = colAct (fun h => QJ j h) f z) ∧
          k ≠ 0 ∧ star k = k ∧
          CellsJFirstPassSq DtD L j f ∧
          (∀ v : _ → ℂ, ∃ z : (KZs).H → ℂ, fᴴ *ᵥ (f *ᵥ z) = k • z ∧
            f *ᵥ z = (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))ᴴ *ᵥ
              fun p => v p.1 * RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell) p.2) ∧
          ∑ z, star (A z).trace * (A z).trace = (cell.hostDB : ℂ) * k := by
  kernel_exact @cellsJEndMomentData_of @cellsJEnd_hS @cellsJEnd_hrangeOf
    (fun {q P Rp D s} C hs finite roots pair ι₁ ι₂ S cell L => kcast%
      (RNatCell.cellsJ_endMoment_eig cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
        (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
        (cellsJWholeDiag C hs finite roots pair S cell).2.1 L 0
        (@hcut q P Rp D s C hs finite roots pair ι₁ ι₂ S cell)))

end SymPlGH.Assembly.OuterJoin
