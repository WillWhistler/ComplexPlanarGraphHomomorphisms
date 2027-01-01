module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostRel
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeWireRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport of the uncut host for the passages of the extra words (Lemma 15.16)

Lemma 15.16 (the structural maps lift naturally for the passages through `W`, `Wᵛ` and the
other neutral lifts), Lemmas 15.16 and 15.17.

For new codes realized on words of the wire (`RealizedCode`), each with the bridge from the naturality of a map of
passive words for the lifts of the cell to the square with its cut crossing (`RealizedBridge`, the conclusion of
`sortRealized_bridge`), the realized transport of a code map is natural for the passages of the extra words
(`CellNatural`):

* the projection of a code, by the projection rule (`cellNatural_e_of_bridges`);
* every actual map whose realization and slot-conjugate class are natural for the lifts of the cell (B2,
  `ConjLiftForm`; `cellNatural_of_conjLift_bridges`).

At the uncut host of the cell (`wholeHostCode`), B2 holds at its product, its unit and its passages through the letters
(`conjLift_wholeMul`, `conjLift_wholeUnit`, `conjLift_codePass`), so the projection, the product, the unit and the
passages of the uncut host are natural (`cellNatural_wholeE`, `cellNatural_wholeMul`, `cellNatural_wholeUnit`,
`cellNatural_wholePass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.LObjY Notation.AlphY Notation.EDagY Notation.EActY

/-- **The bridge of a realized code**: its cut crossing forms a square with every map of passive words whose
realization the word passages of the lifts of the cell carry (the conclusion of `sortRealized_bridge`). -/
abbrev RealizedBridge {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os) : Prop :=
  ∀ (T T' : PassiveWord S) (ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree),
    (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
      ((onePairRead Y).wire Xs.l ◁ ψ) ≫ Xs.cutCab T'.tree = Xs.cutCab T.tree ≫ (ψ ▷ (onePairRead Y).wire Xs.l)

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))

/-- **(N4) at an actual map from B2 and the bridges of the codes**: the realized transport of an actual map whose
realization and slot-conjugate class are natural for the lifts of the cell is natural for the passages of the extra
words. -/
theorem cellNatural_of_conjLift_bridges {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hC : ConjLiftForm (Y := Y) (Y.realizeWire g))
    (hbr : ∀ t, RealizedBridge Y (Xr t)) : CellNatural Y (openedNewCodes Dt L) R' X E g :=
  cellNatural_of_cutInter Y Dt L R' X E hg fun t =>
    cutInter_of_square (kPairRead Y) (Xr t) ((AlphY).rword V) ((AlphY).rword W) (Y.realizeWire_act hg)
      (Y.realizeWire_oldNatural hg)
      (kPair_cutCab_square_of_lifts Y (Xr t) (listPassive S ((AlphY).rword V)) (listPassive S ((AlphY).rword W))
        (Y.realizeWire_act hg) _ _ (listCable_hom_wire _ _) (listCable_hom_wire _ _)
        (treeCable_word _ _ (fun _ => rfl) _ rfl) (treeCable_word _ _ (fun _ => rfl) _ rfl)
        (hbr t _ _) hC.1 hC.2.2 hC.2.1)
      _ (Y.realizeWire_read g)

variable (hbr : ∀ t, RealizedBridge Y (Xr t))

include hbr

end RNatCell

end SymPlGH.Evaluation.Odd.Record
