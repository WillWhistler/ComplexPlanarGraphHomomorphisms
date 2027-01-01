module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRelPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassYOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairCarriedOn
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right relations of the pairs at the codes of the cell with the comparison codes on their sub-codes (Section 15)

See Section 15.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), with the relative units
`sortsRelD` and the coordinates `sortsCoordsD`:

* `sortsLeftD_relRightOn`, `sortsLeftD_relRightOn_of`, `sortsLeftD_relRightOn_rank`: the right multiplication by the
  image of a point of the pair (`RelRight`) at the bundle codes, the grade and the centre (`CellWordCode.relRight`);
* `sortsLeftD_relCrossBack` (`RelCrossBack`) at all codes: `relCrossBack_generic` with the cables natural for the
  relative units (`sortsLeftD_cable_rel`);
* `sortsLeftD_passW_rel`: the relative units are natural for the half-passages of the codes through the left carriers
  of the kept grades of the letters; at a comparison sort the half-passage of the sub-code is the compressed
  half-passage of the code, which keeps the range of the sub-code (`passNatural_compress_keep`);
* `sortsLeftD_relPassYOld` (`RelPassYOld`), `sortsLeftD_relPassY` (`RelPassY`): the passages of the extra word of a
  list of letters, the latter the naturality of `vᴴ relB` at the comparison codes;
* `sortsLeftD_pairRightCarriedOn`, `sortsLeftD_pairRightCarriedOn_rank`: **the functions of the pairs of the bundle
  codes act from the right through the presentation** (`FrameChain.pairRightCarriedOn`).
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

/-- **`RelRight` at the bundle codes of the cell** (Section 15): at the grade and the centre the codes of
`sortsLeftD` are those of the cell, whose relative units satisfy `RelRight` (`CellWordCode.relRight`). -/
theorem sortsLeftD_relRightOn :
    Codes.FrameChain.RelRightOn S.outer (NYD).G (PcY) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (Y.sortsRelD hper sc kc Dd)
      (fun t => t = .grade ∨ t = .centre) := by
  rintro t (rfl | rfl) p
  · exact (sc .grade).K.relRight p
  · exact (sc .centre).K.relRight p

/-- `RelRight` at every predicate on the codes contained in the grade and the centre. -/
theorem sortsLeftD_relRightOn_of {B : RNatSort → Prop} (hB : ∀ t, B t → t = .grade ∨ t = .centre) :
    Codes.FrameChain.RelRightOn S.outer (NYD).G (PcY) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (Y.sortsRelD hper sc kc Dd) B :=
  fun t ht => sortsLeftD_relRightOn Y hper sc kc Dd L t (hB t ht)

/-- The new codes of rank `0` of coordinates ranking the comparison codes positively are the grade and the centre. -/
theorem rank_zero_bundle (Cd : (NYD).family.Coords) (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) :
    ∀ t, Cd.rank (Sum.inr t) = 0 → t = .grade ∨ t = .centre := fun t ht => by
  cases t with
  | grade => exact Or.inl rfl
  | centre => exact Or.inr rfl
  | comp j => exact absurd ht (hrank j)

/-- **(F2), new codes, backwards, at the codes with the sub-codes** (`RelCrossBack`), at all codes. -/
theorem sortsLeftD_relCrossBack :
    Codes.FrameChain.RelCrossBack S.outer (NYD).G (PcY) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (Y.sortsRelD hper sc kc Dd) := by
  intro t' t
  cases t' <;>
    exact relCrossBack_generic _ _ _ ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) _).embIso) (L.natE t _)
      (((cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).cable_laws _).iso) (source_unitary Y (sc _).U)
      (Y.sortsLeftD_cable_rel hper sc kc Dd t ((AlphY).rword (sc _).U)) (openedPassPair_kept Y (sc _).U)

/-- **The relative units of the codes with the sub-codes are natural for their half-passages through the left carriers
of the kept grades of the letters** (Lemma 15.17): at the grade and the centre those of the codes of the cell;
at a comparison sort the half-passage of the sub-code is the compressed half-passage of the code, which keeps the range
of the sub-code, and the relative unit is read through `v`. -/
theorem sortsLeftD_passW_rel (b : Bool) (t : RNatSort) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (((NYD).passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))).pass t)
      (Y.sortsRelD hper sc kc Dd t) := by
  cases t with
  | grade =>
      exact MatrixPassNatural.smul (sc .grade).K.b
        (cellLeftOpenedCode_passW_relR Y (sc .grade).K (sc .grade).Pw hper (sc .grade).Hd b)
  | centre =>
      exact MatrixPassNatural.smul (sc .centre).K.b
        (cellLeftOpenedCode_passW_relR Y (sc .centre).K (sc .centre).Pw hper (sc .centre).Hd b)
  | comp j =>
    have h := MatrixPassNatural.smul (sc (.comp j)).K.b
      (cellLeftOpenedCode_passW_relR Y (sc (.comp j)).K (sc (.comp j)).Pw hper (sc (.comp j)).Hd b)
    have k := toOpened_passW_keep ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j)
      (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))
    have r := passNatural_compress_keep _ _ _ (Y.diagDg hper sc kc Dd j).v (Y.diagDg hper sc kc Dd j).v_iso k h
    have e := subCode_passW ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep Y.xfer
      (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))
    rw [cabCompress_eq] at e
    show MatrixPassNatural _ ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)).passW
      (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))) _
    erw [e]
    exact r

variable {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The old codes pass the extra word of a list of letters as its base word** at the codes with the sub-codes
(`RelPassYOld`). -/
theorem sortsLeftD_relPassYOld (l : List Bool) :
    Codes.FrameChain.RelPassYOld S.outer (NYD).G (NYD).mixed (PcY) (wireBase Y l)
      ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv
        (wireEquiv Y (NYD) R' X E l).symm) :=
  relPassYOld_cell Y (NYD) R' X E l

/-- **The relative units of the codes with the sub-codes pass the extra word of a list of letters as the pairs of
points pass its base word** (`RelPassY`; at a comparison sort the naturality of `vᴴ relB`). -/
theorem sortsLeftD_relPassY (l : List Bool) :
    Codes.FrameChain.RelPassY S.outer (NYD).G (NYD).mixed (PcY) (Y.sortsRelD hper sc kc Dd) (wireBase Y l)
      ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv
        (wireEquiv Y (NYD) R' X E l).symm) :=
  relPassY_cell_of_passW Y (NYD) R' X E (Y.sortsRelD hper sc kc Dd) (Y.sortsLeftD_passW_rel hper sc kc Dd L) l

/-- **The functions of the pairs of the codes in the grade and the centre act from the right through the presentation**
at the codes with the sub-codes (Lemma 15.16, right half, `PairRightCarriedOn`). -/
theorem sortsLeftD_pairRightCarriedOn (Cd' : (S.outer.toFrob.sum (NYD).G (NYD).mixed).Coords) {B : RNatSort → Prop}
    (hB : ∀ t, B t → t = .grade ∨ t = .centre) :
    Codes.FrameChain.PairRightCarriedOn S.outer (NYD).G (NYD).mixed Cd' Y.O (PcY) (fun t => (CBaseY) (sc t).U)
      (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.sortsCoordsD hper sc kc Dd)
      (Y.sortsRelD hper sc kc Dd) B :=
  Codes.FrameChain.pairRightCarriedOn (M := (NYD).mixed) (C := Cd') (O := Y.O)
    (hR := Y.sortsLeftD_relRightOn_of hper sc kc Dd L hB) (hCB := Y.sortsLeftD_relCrossBack hper sc kc Dd L)
    (hP := fun t => by cases t <;> exact Matrix.one_mul _)

/-- **`PairRightCarriedOn` at the new codes of rank `0`** of coordinates ranking the comparison codes positively. -/
theorem sortsLeftD_pairRightCarriedOn_rank (Cd' : (NYD).family.Coords)
    (hrank : ∀ j, Cd'.rank (Sum.inr (.comp j)) ≠ 0) :
    Codes.FrameChain.PairRightCarriedOn S.outer (NYD).G (NYD).mixed Cd' Y.O (PcY) (fun t => (CBaseY) (sc t).U)
      (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.sortsCoordsD hper sc kc Dd)
      (Y.sortsRelD hper sc kc Dd) (fun t => Cd'.rank (Sum.inr t) = 0) :=
  Y.sortsLeftD_pairRightCarriedOn hper sc kc Dd L Cd' (rank_zero_bundle Y hper sc kc Dd L Cd' hrank)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
