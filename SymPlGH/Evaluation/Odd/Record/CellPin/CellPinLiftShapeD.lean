module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLiftMemD
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireWordMem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The lift of a nonzero member of the bend datum at the codes with the pin-summed sub-codes is a member
(Lemmas 15.17 and 17.24)

Lemmas 15.17 and 17.24.

* `bendCellD_lift_mem_shape`: **for a nonzero member `G` of the bend frame placement at the codes of the cell with the
  comparison codes on their pin-summed sub-codes, the lift of `G` read on the base word is a member of the frame with
  all the pairs** (`bendWireFramePlacement_scaledMem_word`, `bendCellD_lift_mem_record`, `bendCellD_lift_mem`; the
  premise `hXmem` from the shape membership of `G` that `hrule` supplies).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY_2 Notation.BBY Notation.LObjY Notation.AlphY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.RngY Notation.EDagCY Notation.LiftsY_2 Notation.jCY Notation.DbY
  Notation.K_Pab Notation.Wab Notation.cExtY_cLiftY_etc


section CellD

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes

variable (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NY_3 Notation.CrY_fullY_etc Notation.ewY

set_option hygiene false in
local notation "JY" => (Σ t, Cd.X (Sum.inr t))

/-- **The lift of a nonzero member of the bend frame placement, read on the base word, is a member of the frame with
all the pairs** at the codes with the comparison codes on their pin-summed sub-codes. -/
theorem bendCellD_lift_mem_shape {Cd : (NY).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NY).charged) (NY).letterSort
      (pointReaders R'.toSlotFrame ((NY).points R') ((NY).readers R')))
    (E : X.ExtendedReaders) (V : Detectors.Alpha.AWords (LObjY))
    {G : Matrix (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E false).letterDim (cellWord Y (NY) R' X E V))
      (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E false).letterDim (cellWord Y (NY) R' X E V)) ℂ}
    (hS : ((cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).bendWireFramePlacement R' Y.xfer Y.roots C
      Y.conj Y.keep X E false).ShapeMem (.prod .ref (.word (cellWord Y (NY) R' X E V)))
      (.prod .ref (.word (cellWord Y (NY) R' X E V))) G) (hG0 : G ≠ 0) :
    (FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY)
        (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
        (Y.sortsCoordsD hper sc kc Dd)
        (G.submatrix ((Equiv.refl Cd.frameCode.H).prodCongr (cellWordEquiv Y (NY) R' X E V).symm)
          ((Equiv.refl Cd.frameCode.H).prodCongr (cellWordEquiv Y (NY) R' X E V).symm))).submatrix
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (Equiv.refl _))
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (Equiv.refl _)) ∈
      (DbY).mem (adjoinedSort S.outer Y.O (Fintype.card JY))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U)) ((CBaseY) V))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U))
          ((CBaseY) V)) := by
  have hm := FrobNewCodes.Placement.bendWireFramePlacement_scaledMem_word R'
    (cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L) Y.xfer Y.roots C Y.conj Y.keep X E false
    (cellWord Y (NY) R' X E V) hS hG0
  exact bendCellD_lift_mem Y sc hper kc Dd L R' X E V (bendCellD_lift_mem_record Y sc hper kc Dd L R' X E V hm)

end CellD

end RNatCell

end SymPlGH.Evaluation.Odd.Record
