module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left relation of the pairs at the bundle codes of the cell (Section 15)

See Section 15.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), with the relative units
`sortsRelD`, the left multiplication by the image of a point of the pair is the point projection beside the identity of
the base word (`RelLeft`) at the bundle codes, the grade and the centre:

* `sortsLeftD_relLeftOn`: `RelLeftOn` at the grade and the centre;
* `sortsLeftD_relLeftOn_of`: `RelLeftOn` at every predicate contained in the grade and the centre;
* `sortsLeftD_relLeftOn_rank`: `RelLeftOn` at the new codes of rank `0`, for coordinates ranking the comparison codes
  positively.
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
/-- **`RelLeft` at the bundle codes of the cell** (Section 15): at the grade and the centre the codes
of `sortsLeftD` are those of the cell, whose relative units satisfy `RelLeft` (`CellWordCode.relLeft`). -/
theorem sortsLeftD_relLeftOn :
    Codes.FrameChain.RelLeftOn S.outer (NYD).G (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (Y.sortsRelD hper sc kc Dd)
      (fun t => t = .grade ∨ t = .centre) := by
  rintro t (rfl | rfl) p
  · exact (sc .grade).K.relLeft p
  · exact (sc .centre).K.relLeft p

/-- `RelLeft` at every predicate on the codes contained in the grade and the centre. -/
theorem sortsLeftD_relLeftOn_of {B : RNatSort → Prop} (hB : ∀ t, B t → t = .grade ∨ t = .centre) :
    Codes.FrameChain.RelLeftOn S.outer (NYD).G (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (Y.sortsRelD hper sc kc Dd) B :=
  fun t ht => sortsLeftD_relLeftOn Y hper sc kc Dd L t (hB t ht)

/-- **`RelLeft` at the new codes of rank `0`** of coordinates ranking the comparison codes positively. -/
theorem sortsLeftD_relLeftOn_rank (Cd : (NYD).family.Coords) (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) :
    Codes.FrameChain.RelLeftOn S.outer (NYD).G (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (Y.sortsRelD hper sc kc Dd)
      (fun t => Cd.rank (Sum.inr t) = 0) :=
  sortsLeftD_relLeftOn_of Y hper sc kc Dd L fun t ht => by
    cases t with
    | grade => exact Or.inl rfl
    | centre => exact Or.inr rfl
    | comp j => exact absurd ht (hrank j)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
