module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell for the structural maps of a code (Lemma 15.16)

Lemma 15.16 (the structural maps are natural for the passages of the other neutral lifts
through `W` and `Wᵛ`), Lemmas 15.16 and 15.17.

For the codes of the cell realized on the words of their realization lists (`sortRealized`), the realized transports
of the projection, the product and the unit of a code given on a word, and of its passages through the letters `W`,
`Wᵛ`, are natural for the passages of the extra words (`CellNatural`), from the squares of their realizations with the
cut crossings of the codes at two independent slot pairs. The squares come from the naturality of the realized map
and of its slot-conjugate class for the lifts (`ConjLiftForm`, B2 at the code) and the bridge of each code from that
naturality to the square with its cut crossing (`sortRealized_bridge`), on the passive words of the lists
(`listPassive`, `kPair_cutCab_square_of_lifts`); the projection by the projection rule (`kPair_cutCab_square_idem`).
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
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (codes : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws fun t => Y.sortOpened (codes t) hper)
  {Cd : (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).charged)
    (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.NY_XsY

/-- **The bridge of a code**: the cut crossing of the realized code forms a square with every map of passive words
whose realization the word passages of the lifts of the cell carry (the conclusion of `sortRealized_bridge`). -/
abbrev CodeBridge (t : RNatSort) : Prop :=
  ∀ (T T' : PassiveWord S) (ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree),
    (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
      ((onePairRead Y).wire (XsY t).l ◁ ψ) ≫ (XsY t).cutCab T'.tree =
        (XsY t).cutCab T.tree ≫ (ψ ▷ (onePairRead Y).wire (XsY t).l)

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

variable {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
