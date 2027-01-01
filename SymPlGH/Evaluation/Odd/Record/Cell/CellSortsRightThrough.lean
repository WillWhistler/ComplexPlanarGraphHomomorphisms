module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The lift commutes with the right actions of the bundle elements at the codes with the sub-codes (Section 15)

See Section 15.

* `adjoinedLift_comm_rightThrough_sortsLeftD`: at the codes of the cell with the comparison codes on their sub-codes
  (`sortsLeftD`), for coordinates ranking the comparison codes positively and the extra word of a list of letters, the
  lift commutes with the right actions through the words of the elements independent of the pairs of positive rank
  (`adjoinedLift_comm_rightThrough_bundle` with `sortsLeftD_pairRightCarriedOn_rank`, `sortsLeftD_relMixOpened`,
  `sortsLeftD_relPassYOld`, `sortsLeftD_relPassY` and the rank-sorted numbering, `Coords.newEnum_lt_iff`).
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
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CBaseY Notation.NYD


variable {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The lift commutes with the right actions through the words of the elements independent of the pairs of positive
rank** at the codes with the sub-codes (Section 15), for coordinates ranking the comparison codes positively, the
extra word of a list of letters `l`, and any carrier `Q` of the labels of the pairs of positive rank passed by the
crossings with its codes. -/
theorem adjoinedLift_comm_rightThrough_sortsLeftD (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (l : List Bool)
    {Jp : Matrix (Fin k' × Fine.wordTy (YB) (wireBase Y l)) (Fin k' × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    {Gm : Matrix (Cd.frameCode.H × Fine.wordTy (YB) (wireBase Y l)) (Cd.frameCode.H × Fine.wordTy (YB) (wireBase Y l))
      ℂ}
    (hG : FullPowerRep Cd.fullMul (Cd.framePass ((X.adjoinWireWordCarrier R' E false
      (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y (NYD) R' X E l).symm)) R'.ι Jp Gm)
    {Z : Type} [Fintype Z] [DecidableEq Z] (Q : S.outer.Carrier Z)
    (ε : Z ≃ S.outer.Tup (pairSorts (Fintype.card {a // ¬ Cd.RankZero a})))
    (hQ : ∀ r (x x' : S.outer.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      Opened.cableBlocks (fun j => S.outer.cross (pairSorts (Fintype.card {a // ¬ Cd.RankZero a}) j) r) (ε C) (ε A)
        x' x)
    (v : S.outer.Tup (adjoinedSort S.outer Y.O (Fintype.card {a // Cd.RankZero a})) → ℂ) :
    (FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY)
        (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
        (Y.sortsCoordsD hper sc kc Dd) Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        FrameChain.rightThrough S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (fun t => (CBaseY) (sc t).U)
          (wireBase Y l) (adjoinedTailConst S.outer Y.O Cd.card_rankZero_add.symm v) =
      FrameChain.rightThrough S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (fun t => (CBaseY) (sc t).U)
          (wireBase Y l) (adjoinedTailConst S.outer Y.O Cd.card_rankZero_add.symm v) *
        (FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY)
          (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
          (Y.sortsCoordsD hper sc kc Dd) Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm :=
  FrameChain.adjoinedLift_comm_rightThrough_bundle S.outer (NYD).G (NYD).mixed Cd Y.O (PcY)
    (fun t => (CBaseY) (sc t).U) (wireBase Y l) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
    (Y.sortsCoordsD hper sc kc Dd) Gm (Y.sortsRelD hper sc kc Dd)
    (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso) (Y.sortsLeftD_relMixOpened hper sc kc Dd L)
    (Y.sortsLeftD_pairRightCarriedOn_rank hper sc kc Dd L Cd hrank) hG
    (Y.sortsLeftD_relPassYOld hper sc kc Dd L R' X E l) (Y.sortsLeftD_relPassY hper sc kc Dd L R' X E l)
    Cd.card_rankZero_add.symm
    (fun jj hjj => (Cd.newEnum_lt_iff _).mp (by simpa [FrameChain.newPoint] using hjj)) Q ε hQ v

end RNatCell

end SymPlGH.Evaluation.Odd.Record
