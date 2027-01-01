module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.R.RNatOldFrame
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The letters of the cell at the member frame placement of the datum with the wire

Lemma 15.17 (the wire `V` of a shore and its dual; the base words of the transported
objects), Lemma 13.19 (the opening of a carrier on its pins; one physical boundary at the palette).

At the member frame placement of the datum with the wire on the left shore, a letter `W` or `Wᵛ` of the cell is placed
on the typed word of its charged letter (`l(false, 1)` for `W`, `l(false, -1)` for `Wᵛ`), which is the pin of its base
letter `V` or `Vᵛ` followed by the empty word (`chargeWord_cellWire`). So the word of a list of the letters of the cell
at the placement has the length, the shores and the currents of the palette word of its base word at the bank of the
cell (`RNatCell.len_wireLetters`, `RNatCell.palShores_wireLetters`, `RNatCell.palCurrents_wireLetters`), and its chart
is the chart of the base word read on the coordinates of the record word (`RNatCell.palChart_wireLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

/-- The shores of a word that is another followed by the empty word are those of the other. -/
theorem shores_of_eq_tensor_empty {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {w w' : Word (Letter R)}
    (hw : w = .tensor w' .empty) (h : len w = len w') : shores w' ∘ Fin.cast h = shores w := by
  subst hw
  exact shores_empty_right_cast' w'

/-- The currents of a word that is another followed by the empty word are those of the other. -/
theorem currents_of_eq_tensor_empty {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {w w' : Word (Letter R)}
    (hw : w = .tensor w' .empty) (h : len w = len w') : currents w' ∘ Fin.cast h = currents w := by
  subst hw
  exact currents_empty_right_cast' w'

namespace RNatCell

open SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Cr : CodeRanges D period N.family N.V' N.W')
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (Cr.amb t)) (shores (Cr.amb t)) (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t)
    (Cr.ambChart t))
  (ew : CodeRanges.EmptyWire D period) (positive : 0 < q)

open scoped Notation.Lpal

set_option hygiene false in
local notation "chw" => chargeWord (Lpal) period (localPalette_leftOrder_dvd D period)
  (localPalette_rightOrder_dvd D period)

set_option hygiene false in
local notation "chl" => chargeLetter (Lpal) period (localPalette_leftOrder_dvd D period)
  (localPalette_rightOrder_dvd D period)

open scoped Notation.cl

set_option hygiene false in
local notation "WFP" => Cr.adjoinWireFramePlacement full ew Cd R' X E false C positive

open scoped Notation.BFD

/-- **The base letter of a letter of the cell**: `V` for `W`, `Vᵛ` for `Wᵛ`. -/
abbrev wireLetter (b : Bool) : ShoreCharged ⊕ Bool := Sum.inl (cond b ShoreCharged.Vd ShoreCharged.V)

/-- The current of the period less one on the left shore is the charge `-1`. -/
theorem castHom_neg_one :
    ((period - 1 : ℕ) : ZMod (Lpal).leftOrder) =
      ZMod.castHom (localPalette_leftOrder_dvd D period) (ZMod (Lpal).leftOrder) (-1) := by
  have h1 : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  rw [map_neg, map_one, Nat.cast_sub h1, Nat.cast_one,
    (CharP.cast_eq_zero_iff (ZMod (Lpal).leftOrder) _ period).mpr (localPalette_leftOrder_dvd D period), zero_sub]

/-- **The typed letter of the charged letter of a letter of the cell is its base letter.** -/
theorem chargeLetter_cellWire (b : Bool) :
    chl (Charged.dletter period false (cond b Degree.negOne (-Degree.negOne))) =
      (false, baseCurrent D period false (cond b (period - 1) 1)) := by
  rw [chargeLetter_letter]
  have hn : (Degree.negOne : Degree period).charge = -1 := rfl
  cases b
  · simp only [Bool.cond_false, chargeCurrent, baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge,
      Degree.charge_neg, hn, neg_neg, map_one, Nat.cast_one]
  · simp only [Bool.cond_true, chargeCurrent, baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, hn,
      castHom_neg_one]

/-- **The word of a letter of the cell at the placement is the pin of its base letter followed by the empty word.** -/
theorem chargeWord_cellWire (b : Bool) :
    chw (X.adjoinWirePairOf E false (cl b)) =
      .tensor (baseWord (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M))
        (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (wireLetter b)) .empty := by
  rw [X.adjoinWirePairOf_cellWireLetter R' E b]
  change Word.tensor (.letter (chl _)) .empty = _
  rw [chargeLetter_cellWire]
  cases b <;> rfl

/-- **The chart of a letter of the cell at the placement is the pin chart of its base letter**, read on the
coordinates of its charged letter. -/
theorem groupChart_cellWire (b : Bool) (h : len (chw (X.adjoinWirePairOf E false (cl b))) = 1) :
    (wordPinChart (.letter (false, baseCurrent D period false (cond b (period - 1) 1)) :
        Word (Letter (Lpal)))).submatrix (fun pins => pins ∘ Fin.cast h.symm) (X.cellWireCoord R' E b) =
      LegsX.groupChart D (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false)
        (cl b) := by
  ext pins y
  cases b
  · have hc := chargeLetter_cellWire (D := D) (period := period) false
    simp only [Bool.cond_false] at hc
    rw [show LegsX.groupChart D (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false)
        (cl false) pins y = wordPinChart (.letter (chl (Charged.dletter period false
          (ExpansionTable.pairDegV period false))) : Word (Letter (Lpal))) (pins ∘ Fin.cast h.symm)
          (X.cellWireCoord R' E false y) * 1 from rfl,
      show Charged.dletter period false (ExpansionTable.pairDegV period false) =
        Charged.dletter period false (-Degree.negOne) from congrArg _ Degree.neg_negOne_eq.symm, hc, mul_one]
    rfl
  · have hc := chargeLetter_cellWire (D := D) (period := period) true
    simp only [Bool.cond_true] at hc
    rw [show LegsX.groupChart D (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false)
        (cl true) pins y = wordPinChart (.letter (chl (X.base.dual (Charged.dletter period false
          (ExpansionTable.pairDegV period false)))) : Word (Letter (Lpal))) (pins ∘ Fin.cast h.symm)
          (X.cellWireCoord R' E true y) * 1 from rfl,
      X.dual_wireLetter false,
      show Charged.dletter period false (-ExpansionTable.pairDegV period false) =
        Charged.dletter period false Degree.negOne from congrArg _ Degree.neg_one_eq, hc, mul_one]
    rfl

/-- **The word of a list of the letters of the cell at the placement has the length of the palette word of its base
word.** -/
theorem len_wireLetters : ∀ l : List Bool, len ((WFP).wordW (l.map (cl))) = (BFD).palLen (wireBase Y l)
  | [] => rfl
  | false :: l => congrArg (1 + ·) (len_wireLetters l)
  | true :: l => congrArg (1 + ·) (len_wireLetters l)

/-- **The shores of the palette word of the base word of a list of the letters of the cell are those of its word at
the placement.** -/
theorem palShores_wireLetters : ∀ l : List Bool,
    (BFD).palShores (wireBase Y l) ∘ Fin.cast (len_wireLetters Y N R' X E Cr full ew positive l) =
      shores ((WFP).wordW (l.map (cl)))
  | [] => funext fun i => i.elim0
  | false :: l => by
    change _ = shores (.tensor ((WFP).letterWord (cl false)) ((WFP).wordW (l.map (cl))))
    rw [shores_tensor, ← palShores_wireLetters l,
      ← shores_of_eq_tensor_empty (w := (WFP).letterWord (cl false)) (chargeWord_cellWire Y N R' X E false) rfl]
    exact Fine.append_comp_cast _ _ _ _
  | true :: l => by
    change _ = shores (.tensor ((WFP).letterWord (cl true)) ((WFP).wordW (l.map (cl))))
    rw [shores_tensor, ← palShores_wireLetters l,
      ← shores_of_eq_tensor_empty (w := (WFP).letterWord (cl true)) (chargeWord_cellWire Y N R' X E true) rfl]
    exact Fine.append_comp_cast _ _ _ _

/-- **The currents of the palette word of the base word of a list of the letters of the cell are those of its word at
the placement.** -/
theorem palCurrents_wireLetters : ∀ l : List Bool,
    (BFD).palCurrents (wireBase Y l) ∘ Fin.cast (len_wireLetters Y N R' X E Cr full ew positive l) =
      currents ((WFP).wordW (l.map (cl)))
  | [] => funext fun i => i.elim0
  | false :: l => by
    change _ = currents (.tensor ((WFP).letterWord (cl false)) ((WFP).wordW (l.map (cl))))
    rw [currents_tensor, ← palCurrents_wireLetters l,
      ← currents_of_eq_tensor_empty (w := (WFP).letterWord (cl false)) (chargeWord_cellWire Y N R' X E false) rfl]
    exact Fine.append_comp_cast _ _ _ _
  | true :: l => by
    change _ = currents (.tensor ((WFP).letterWord (cl true)) ((WFP).wordW (l.map (cl))))
    rw [currents_tensor, ← palCurrents_wireLetters l,
      ← currents_of_eq_tensor_empty (w := (WFP).letterWord (cl true)) (chargeWord_cellWire Y N R' X E true) rfl]
    exact Fine.append_comp_cast _ _ _ _

/-- The chart of a letter at the placement is its grouped pin chart. -/
theorem letterChart_wfp (a : Fin (X.adjoinWireDatum E false).letters) :
    (WFP).letterChart a =
      LegsX.groupChart D (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false) a :=
  rfl

/-- **The chart of the word of a list of the letters of the cell at the placement is the chart of the palette word of
its word of base letters**, read on the coordinates of the record word letter by letter. -/
theorem palChart_wireWord : ∀ (l : List Bool) (h : len ((WFP).wordW (l.map (cl))) = (BFD).palLen (wireWord l)),
    ((BFD).palChart (wireWord l)).submatrix (fun pins => pins ∘ Fin.cast h.symm) (wireWordEquiv Y N R' X E l) =
      (WFP).wordCh (l.map (cl))
  | [], _ => by
    ext pins x
    rfl
  | false :: l, h => by
    change _ = orderedProductChart ((WFP).letterChart (cl false)) ((WFP).wordCh (l.map (cl)))
    rw [← palChart_wireWord l ((wireBase_eq Y l) ▸ len_wireLetters Y N R' X E Cr full ew positive l), letterChart_wfp,
      ← groupChart_cellWire N R' X E false rfl]
    ext pins x
    rfl
  | true :: l, h => by
    change _ = orderedProductChart ((WFP).letterChart (cl true)) ((WFP).wordCh (l.map (cl)))
    rw [← palChart_wireWord l ((wireBase_eq Y l) ▸ len_wireLetters Y N R' X E Cr full ew positive l), letterChart_wfp,
      ← groupChart_cellWire N R' X E true rfl]
    ext pins x
    rfl

/-- The chart of the palette word of a word equal to the word of base letters of a list, read on the coordinates
carried along the equality. -/
theorem palChart_of_eq (l : List Bool) {w : Word (ShoreCharged ⊕ Bool)} (hw : wireWord l = w)
    (h : len ((WFP).wordW (l.map (cl))) = (BFD).palLen w) :
    ((BFD).palChart w).submatrix (fun pins => pins ∘ Fin.cast h.symm)
        ((wireWordEquiv Y N R' X E l).trans (Equiv.cast (congrArg (Fine.wordTy
          (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))) hw))) =
      (WFP).wordCh (l.map (cl)) := by
  subst hw
  exact palChart_wireWord Y N R' X E Cr full ew positive l h

/-- **The chart of the word of a list of the letters of the cell at the placement is the chart of the palette word of
its base word**, read on the coordinates of the record word. -/
theorem palChart_wireLetters (l : List Bool) :
    ((BFD).palChart (wireBase Y l)).submatrix
        (fun pins => pins ∘ Fin.cast (len_wireLetters Y N R' X E Cr full ew positive l).symm)
        (wireEquiv Y N R' X E l) = (WFP).wordCh (l.map (cl)) :=
  palChart_of_eq Y N R' X E Cr full ew positive l (wireBase_eq Y l).symm
    (len_wireLetters Y N R' X E Cr full ew positive l)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
