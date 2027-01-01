module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCast
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The words of the letters `W`, `Wᵛ` of the cell and the opened words of their letters (Section 15)

Section 15 (`Q` is realised inside an independent word on `W` and `W^v` by an
actual isometric inclusion), Lemma 15.17 (the opened words), Section 15 (every physical leg is expanded by bounded
words on `V` and `V^v`; the charged carriers of the grades at their
currents).

At the cell of a support pair (`RNatCell`), over the realized alphabet of its two vacuum lifts:

* the word `wire l` of a list `l` of the letters `W`, `Wᵛ` has the realization word `l`, and its realization is the
  coherence isomorphism (`RNatCell.rword_wire`, `RNatCell.rincl_wire`), so its base word is the base word of the list
  (`cellLastBase_wire`);
* the base word of a list, in the letters `V = W_1` and `Vᵛ = W_{N-1}`, is the word of the charged base letters of
  the list, letter by letter (`wireBase_eq_chargedList`), so its coordinates are those of the opened word of the
  letters of charge `±1` of the list, `l(L, 1)` for `W` and `l(L, −1)` for `Wᵛ` (`wireCoordEquiv`); for a word over
  the alphabet of the cell they are those of the letters of charge `±1` of its realization word (`cellKeptEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.CBaseY

/-! ### The words of the letters `W`, `Wᵛ` over the alphabet of the cell -/

/-- **The realization word of the word of a list of the letters of the cell is the list** (Section 15: the letters
`W`, `Wᵛ` are realized in their one-letter words). -/
theorem rword_wire (l : List Bool) : (AlphY).rword (wire (LObjY) l) = l :=
  Record.rword_wire _ _ _ _ _ l

/-- **The realization of the word of a list of the letters of the cell is the coherence isomorphism** (Section 15). -/
theorem rincl_wire (l : List Bool) :
    (AlphY).rincl (wire (LObjY) l) = eqToHom (Record.aread_wire_rword _ _ _ _ _ l) :=
  Record.rincl_wire _ _ _ _ _ l

/-! ### The base words as words of charged base letters -/

/-- The base word of a list of the letters of the cell, letter by letter, is the word of the charged base letters of
the list: `V` for `W`, `Vᵛ` for `Wᵛ`. -/
theorem wireWord_eq_chargedList : ∀ l : List Bool, wireWord l = chargedListWord Bool (l.map wireLetter)
  | [] => rfl
  | false :: l => congrArg (Word.tensor (.letter (Sum.inl ShoreCharged.V))) (wireWord_eq_chargedList l)
  | true :: l => congrArg (Word.tensor (.letter (Sum.inl ShoreCharged.Vd))) (wireWord_eq_chargedList l)

/-- **The base word of a list of the letters of the cell is the word of its charged base letters**
(Section 15): `V = W_1` for `W`, `Vᵛ = W_{N-1}` for `Wᵛ`. -/
theorem wireBase_eq_chargedList (l : List Bool) : wireBase Y l = chargedListWord Bool (l.map wireLetter) :=
  (wireBase_eq Y l).trans (wireWord_eq_chargedList l)

/-- **The coordinates of the opened word of the letters of charge `±1` of a list of the letters of the cell are those
of its base word** (for Lemma 18.5): the coordinates of the letters `l(L, 1)` for `W` and `l(L, −1)` for `Wᵛ`, along
the identification of the base word with the word of the charged base letters. -/
def wireCoordEquiv (l : List Bool) :
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l) ≃ Fine.wordTy (YB) (wireBase Y l) :=
  (chargedListEquiv (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period) (l.map wireLetter)).trans
    (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq_chargedList Y l).symm))

/-- **The coordinates of the base word of a word over the alphabet of the cell** as those of the opened word of the
letters of charge `±1` of its realization word. -/
abbrev cellKeptEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U)) ≃
      Fine.wordTy (YB) ((CBaseY) U) :=
  wireCoordEquiv Y ((AlphY).rword U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
