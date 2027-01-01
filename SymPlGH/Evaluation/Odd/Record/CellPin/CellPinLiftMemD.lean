module

public import SymPlGH.Evaluation.Odd.Record.BendCellLiftMem
public import SymPlGH.Evaluation.Odd.Record.BendCellLiftRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The lift of a member at the codes with the comparison codes on their sub-codes is a member (Section 15)

The proof of Lemma 15.17 (`A` presented by all the old slots, one old pair for every factor that is a
bundle, their product of old slots being `K′`), Lemmas 13.19 and 17.24.

At the placement of the new codes of the codes of the cell at the sorts with the comparison codes on their
pin-summed sub-codes (`sortsLeftD`; the sub-codes keep the words of the codes):

* `bendCellD_lift_mem_record`: the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a member `G` beside the record word of `V` is a
  member of the base frame data, read on the record word (`CodeRanges.adjoinedLift_mem`);
* `bendCellD_lift_mem`: **the same read on the base word** (the premise `hXmem` of the rule at the word of the pins).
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

/-- **The lift of a member at the bend cell is a member of the frame with the pairs** (Section 15):
for a member `G` of the frame code beside the record word of a word `V` at the member frame placement of the datum with
the wire on the extended family placed by ranges, the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ`, regrouped through the coordinates
`cellWordEquiv` of the record word as those of the base word, is a member of the base frame data
(`CodeRanges.adjoinedLift_mem`: the old codes on their class charts, the new codes opened on their base words
(`bank_wireKept_opened`), the record word on its base word (`bank_wireLetters`)). -/
theorem bendCellD_lift_mem_record {Cd : (NY).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NY).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NY).charged) (NY).letterSort
      (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (V : Detectors.Alpha.AWords (LObjY))
    {Gm : Matrix (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E false).letterDim (cellWord Y (NY) R' X E V))
      (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E false).letterDim (cellWord Y (NY) R' X E V)) ℂ}
    (hGm : Gm ∈ (FramedCyclicPresentation.localPalette D period).ScaledMem
      (shores (.tensor ((CrY).wordAmb Cd.frameWord) ((WFPY).wordW (cellWord Y (NY) R' X E V))))
      (shores (.tensor ((CrY).wordAmb Cd.frameWord) ((WFPY).wordW (cellWord Y (NY) R' X E V))))
      (currents (.tensor ((CrY).wordAmb Cd.frameWord) ((WFPY).wordW (cellWord Y (NY) R' X E V))))
      (currents (.tensor ((CrY).wordAmb Cd.frameWord) ((WFPY).wordW (cellWord Y (NY) R' X E V))))
      (orderedProductChart ((CrY).wordChart Cd.frameWord) ((WFPY).wordCh (cellWord Y (NY) R' X E V)))
      (orderedProductChart ((CrY).wordChart Cd.frameWord) ((WFPY).wordCh (cellWord Y (NY) R' X E V)))) :
    (FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY)
        (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
        (Y.sortsCoordsD hper sc kc Dd) Gm).submatrix
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (cellWordEquiv Y (NY) R' X E V))
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (cellWordEquiv Y (NY) R' X E V)) ∈
      (DbY).mem (adjoinedSort S.outer Y.O (Fintype.card JY))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U)) ((CBaseY) V))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U)) ((CBaseY) V)) :=
  CodeRanges.adjoinedLift_mem (CrY) (DbY) (PcY) (fun t => (CBaseY) (sc t).U)
    (Y.sortsCoordsD hper sc kc Dd) Cd Y.O ((WFPY).wordCh (cellWord Y (NY) R' X E V))
    (cellWordEquiv Y (NY) R' X E V) Gm ((WFPY).wordCh_iso _) (fun h => local_adjoint C Y.conj Y.keep h) (ewY)
    (baseFrameData_slotPasses (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
      (rightFine Y.M Y.xfer)) Y.xfer C Y.positive Y.conj Y.keep Y.roots) (fullY)
    (fun s => by
      rw [(cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).familyRanges_codeChart_inl]
      exact outerCode_wire Y.xfer S.charts s)
    (fun t => by
      cases t <;> exact bank_wireKept_opened Y ((AlphY).rword (sc _).U) (wireBase_eq_chargedList Y _).symm)
    (bank_wireLetters Y (NY) R' X E (CrY) (fullY) (ewY) Y.positive ((AlphY).rword V)) hGm

set_option hygiene false in
local notation "LiftY" => FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY)
  (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
  (Y.sortsCoordsD hper sc kc Dd) Gm

/-- **The lift of the bend cell read on the base word of a word is a member** (Section 15): the membership of the
lift of a map read on the record word of `V` (the form of `CodeRanges.adjoinedLift_mem` with
`eu = cellWordEquiv`) is the membership of the lift of the map read on the base word. -/
theorem bendCellD_lift_mem {Cd : (NY).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NY).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NY).charged) (NY).letterSort
      (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (V : Detectors.Alpha.AWords (LObjY))
    {Gm : Matrix (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E false).letterDim (cellWord Y (NY) R' X E V))
      (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E false).letterDim (cellWord Y (NY) R' X E V)) ℂ}
    (hX : (LiftY).submatrix
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (cellWordEquiv Y (NY) R' X E V))
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (cellWordEquiv Y (NY) R' X E V)) ∈
      (DbY).mem (adjoinedSort S.outer Y.O (Fintype.card JY))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U)) ((CBaseY) V))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U)) ((CBaseY) V))) :
    (FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY)
        (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
        (Y.sortsCoordsD hper sc kc Dd)
        (Gm.submatrix ((Equiv.refl Cd.frameCode.H).prodCongr (cellWordEquiv Y (NY) R' X E V).symm)
          ((Equiv.refl Cd.frameCode.H).prodCongr (cellWordEquiv Y (NY) R' X E V).symm))).submatrix
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (Equiv.refl _))
        (tensorRegroup (adjoinedSort S.outer Y.O (Fintype.card JY)) (Equiv.refl _)) ∈
      (DbY).mem (adjoinedSort S.outer Y.O (Fintype.card JY))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U)) ((CBaseY) V))
        (.tensor (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd (fun t => (CBaseY) (sc t).U))
          ((CBaseY) V)) := by
  unfold FrameChain.adjoinedLift at hX ⊢
  convert hX using 2
  exact kron_one_conj_regroup _ Gm (cellWordEquiv Y (NY) R' X E V)

end CellD

end RNatCell

end SymPlGH.Evaluation.Odd.Record
