module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreBase
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLetters
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassages
public import SymPlGH.Evaluation.Odd.Fine.PalettePairWords
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Words of charged base letters as words of letters of charge `±1`

Section 15 (the base letters of the palette), Lemma 15.17 (the opened words),
Section 15 (the words in `V` and `V^v`), Theorem 15.11 (the charged carriers of the grades at their
currents).

A charged base letter of a kept grade, the carrier of the grade `1` or `N − 1` of a shore at the current of that grade
(Section 15), sits on the pin of the letter of charge `±1` of its shore carried at the grade, at the same current
(`ChargedBase.dLetter`, `ChargedBase.word_eq`). So the base word of a list of such letters, letter by letter
(`chargedListWord`), has for palette word the typed word of their letters (`palWord_chargedListWord`), with the
coordinates of the letters (`chargedListEquiv`) and the pin chart of the typed word (`palWordChart_chargedList`). A
member between words carries over to equal words with the charts read through the recast pins and the equivalences of
the coordinates (`bank_recastWords`), also between their openings (`openedChart_recast`); so a member between the
openings of two such base words is one between the opened words of their letters (`bank_openedCharged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-! ## Recasting words and charts -/

section Recast

variable {T₁ T₁' T₂ T₂' : Word (Letter (FramedCyclicPresentation.localPalette D period))} {I₁ I₁' I₂ I₂' : Type}
  [Fintype I₁] [Fintype I₁'] [Fintype I₂] [Fintype I₂']

/-- **A member between two words is a member between equal words**, with the charts read through the recast pins and
equivalences of the coordinates. -/
theorem bank_recastWords (h₁ : T₁ = T₁') (h₂ : T₂ = T₂') {χ₁ : Matrix (Fin (len T₁) → Fin q ⊕ Fin q) I₁ ℂ}
    {χ₁' : Matrix (Fin (len T₁') → Fin q ⊕ Fin q) I₁' ℂ} {χ₂ : Matrix (Fin (len T₂) → Fin q ⊕ Fin q) I₂ ℂ}
    {χ₂' : Matrix (Fin (len T₂') → Fin q ⊕ Fin q) I₂' ℂ} (e₁ : I₁' ≃ I₁) (e₂ : I₂' ≃ I₂)
    (c₁ : χ₁.submatrix (fun pins => pins ∘ Fin.cast (congrArg len h₁)) e₁ = χ₁')
    (c₂ : χ₂.submatrix (fun pins => pins ∘ Fin.cast (congrArg len h₂)) e₂ = χ₂') {M : Matrix I₂ I₁ ℂ}
    (h : M ∈ (Lp).currentCodeMapBank (shores T₁) (shores T₂) (currents T₁) (currents T₂) χ₁ χ₂) :
    M.submatrix e₂ e₁ ∈ (Lp).currentCodeMapBank (shores T₁') (shores T₂') (currents T₁') (currents T₂') χ₁' χ₂' := by
  subst h₁ h₂ c₁ c₂
  exact (Lp).currentCodeMapBank_recastCuts h rfl rfl rfl rfl rfl rfl e₁ e₂ rfl rfl

variable (S) in
/-- **The opening of a recast chart is the recast opening.** -/
theorem openedChart_recast (h : T₁ = T₁') {χ₁ : Matrix (Fin (len T₁) → Fin q ⊕ Fin q) I₁ ℂ}
    {χ₁' : Matrix (Fin (len T₁') → Fin q ⊕ Fin q) I₁' ℂ} (e : I₁' ≃ I₁)
    (c : χ₁.submatrix (fun pins => pins ∘ Fin.cast (congrArg len h)) e = χ₁') :
    (openedChart S T₁ χ₁).submatrix
        (fun pins => pins ∘ Fin.cast (congrArg len (congrArg (openedWord D period) h)))
        ((Equiv.refl (oneSlotPt S)).prodCongr e) =
      openedChart S T₁' χ₁' := by
  subst h c
  rfl

end Recast

/-! ## Charged base letters of the kept grades -/

variable (D period) in
/-- **The current of the carrier of a kept grade is the current of its letter** (Section 15): the grade `u` on the left
shore, the grade of `−u` on the right shore. -/
theorem baseCurrent_keptDeg (s : Bool) (m : Charged.KeptGrade period) :
    baseCurrent D period s m.1 = chargeCurrent (Lp) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) s (Charged.keptDeg period s m).charge := by
  cases s
  · show ((((m.1 : ℕ) : ZMod (Lp).leftOrder)), (0 : ZMod (Lp).rightOrder)) =
      (ZMod.castHom (localPalette_leftOrder_dvd D period) (ZMod (Lp).leftOrder)
        (Charged.keptDeg period false m).charge, 0)
    rw [← Charged.val_keptDeg period m, natCast_val_eq_castHom (localPalette_leftOrder_dvd D period)]
  · show ((0 : ZMod (Lp).leftOrder), -(((m.1 : ℕ) : ZMod (Lp).rightOrder))) =
      (0, ZMod.castHom (localPalette_rightOrder_dvd D period) (ZMod (Lp).rightOrder)
        (Charged.keptDeg period true m).charge)
    rw [← Charged.grade_keptDeg period m]
    show ((0 : ZMod (Lp).leftOrder),
      -((((-(Charged.keptDeg period true m).charge).val : ℕ) : ZMod (Lp).rightOrder))) = _
    rw [natCast_val_eq_castHom (localPalette_rightOrder_dvd D period), map_neg, neg_neg]

/-- The residue of a natural number modulo a multiple of the modulus is the residue of the number. -/
theorem natCast_mod_of_dvd {m N : ℕ} (h : m ∣ N) (n : ℕ) : ((n % N : ℕ) : ZMod m) = (n : ZMod m) := by
  rw [natCast_eq_castHom_natCast h (n % N), ZMod.natCast_mod, ← natCast_eq_castHom_natCast h n]

variable (D period) in
/-- The current of the carrier of a grade depends on the grade modulo the period. -/
theorem baseCurrent_mod (s : Bool) (n : ℕ) : baseCurrent D period s (n % period) = baseCurrent D period s n := by
  cases s
  · show ((((n % period : ℕ) : ZMod (Lp).leftOrder)), (0 : ZMod (Lp).rightOrder)) =
      (((n : ℕ) : ZMod (Lp).leftOrder), 0)
    rw [natCast_mod_of_dvd (localPalette_leftOrder_dvd D period)]
  · show ((0 : ZMod (Lp).leftOrder), -(((n % period : ℕ) : ZMod (Lp).rightOrder))) =
      (0, -((n : ℕ) : ZMod (Lp).rightOrder))
    rw [natCast_mod_of_dvd (localPalette_rightOrder_dvd D period)]

/-- **The letter of charge `±1` of a charged base letter** (Theorem 15.11): when its grade modulo the period is
kept, the letter of its shore carried at that grade. -/
def ChargedBase.dLetter (c : ChargedBase S) : Fin (Charged.dLetters period) :=
  if h : Charged.IsKeptGrade period (c.grade % period) then
    Charged.keptDLetter period c.shore ⟨c.grade % period, h⟩
  else Charged.dletter period c.shore Degree.one

/-- The letter of a charged base letter of kept grade is the kept letter of its shore and grade. -/
theorem ChargedBase.dLetter_kept (c : ChargedBase S) (h : Charged.IsKeptGrade period (c.grade % period)) :
    c.dLetter = Charged.keptDLetter period c.shore ⟨c.grade % period, h⟩ :=
  dite_eq_left h

/-- **A charged base letter of a kept grade sits on the pin of its letter, at its current** (Section 15). -/
theorem ChargedBase.word_eq (c : ChargedBase S) (h : Charged.IsKeptGrade period (c.grade % period)) :
    c.word = chargedLetterWord D period c.dLetter := by
  rw [c.dLetter_kept h]
  show Word.letter (c.shore, baseCurrent D period c.shore c.grade) =
    Word.letter (chargeLetter (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
      (Charged.dletter period c.shore (Charged.keptDeg period c.shore ⟨c.grade % period, h⟩)))
  rw [chargeLetter_letter, ← baseCurrent_keptDeg D period c.shore ⟨c.grade % period, h⟩]
  exact congrArg (fun u => Word.letter (c.shore, u)) (baseCurrent_mod D period c.shore c.grade).symm

/-! ## Lists of charged base letters -/

section Lists

variable {A B : Type} (cb : A → ChargedBase S) (fb : B → FineBase S) (dl : A → Fin (Charged.dLetters period))

variable (B) in
/-- **The base word of a list of charged base letters**, letter by letter. -/
def chargedListWord : List A → Word (A ⊕ B)
  | [] => .empty
  | a :: l => .tensor (.letter (.inl a)) (chargedListWord l)

/-- **The letters of a list of charged base letters**, for a choice of a letter of each. -/
def letterList : List A → List (Fin (Charged.dLetters period))
  | [] => []
  | a :: l => dl a :: letterList l

/-- The letter list of a list is the list mapped by the letter function. -/
theorem letterList_eq_map : ∀ l : List A, letterList dl l = l.map dl
  | [] => rfl
  | a :: l => congrArg (dl a :: ·) (letterList_eq_map l)

/-- **The coordinates of the letters of a list of charged base letters** are those of its base word. -/
def chargedListEquiv : ∀ l : List A,
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) (letterList dl l) ≃
      Fine.wordTy (baseY A fb) (chargedListWord B l)
  | [] => Equiv.refl Unit
  | _ :: l => (Equiv.refl (Fin q)).prodCongr (chargedListEquiv l)

/-- The pin chart of the typed word of the letters of a list, at the first letter and the rest. -/
theorem chargedWordChart_letterList_cons (a : A) (l : List A)
    (pins : Fin (len (keptPalWord D period (letterList dl (a :: l)))) → Fin q ⊕ Fin q) (x : Fin q)
    (y : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (letterList dl l)) :
    chargedWordChart D period (letterList dl (a :: l)) pins (x, y) =
      physicalPinChart (shorePinEmbedding (Charged.dletterEquiv period (dl a)).1)
          (fun i => pins (Fin.castAdd _ i)) x *
        chargedWordChart D period (letterList dl l) (fun j => pins (Fin.natAdd 1 j)) y :=
  rfl

/-- A charged base letter on the pin of a letter has the shore of the letter. -/
theorem ChargedBase.shore_of_word_eq {c : ChargedBase S} {d : Fin (Charged.dLetters period)}
    (h : c.word = chargedLetterWord D period d) : (Charged.dletterEquiv period d).1 = c.shore :=
  (congrArg Prod.fst (Word.letter.inj h)).symm

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The palette word of the base word of a list of charged base letters on the pins of their letters** is the typed
word of the letters. -/
theorem palWord_chargedListWord : ∀ l : List A, (∀ a ∈ l, (cb a).word = chargedLetterWord D period (dl a)) →
    (baseFrameData cb fb xfer C positive conj keep roots).palWord (chargedListWord B l) =
      keptPalWord D period (letterList dl l)
  | [], _ => rfl
  | a :: l, hw => by
    show Word.tensor (cb a).word ((baseFrameData cb fb xfer C positive conj keep roots).palWord (chargedListWord B l)) =
      Word.tensor (chargedLetterWord D period (dl a)) (keptPalWord D period (letterList dl l))
    rw [hw a List.mem_cons_self, palWord_chargedListWord l fun b hb => hw b (List.mem_cons_of_mem a hb)]

/-- The chart of the base word of a list of charged base letters, at the first letter and the rest. -/
theorem palWordChart_cons (a : A) (l : List A)
    (pins : Fin (len ((baseFrameData cb fb xfer C positive conj keep roots).palWord (chargedListWord B (a :: l)))) →
      Fin q ⊕ Fin q) (x : Fin q) (y : Fine.wordTy (baseY A fb) (chargedListWord B l)) :
    (baseFrameData cb fb xfer C positive conj keep roots).palWordChart (chargedListWord B (a :: l)) pins (x, y) =
      physicalPinChart (shorePinEmbedding (cb a).shore) (fun i => pins (Fin.castAdd _ i)) x *
        (baseFrameData cb fb xfer C positive conj keep roots).palWordChart (chargedListWord B l)
          (fun j => pins (Fin.natAdd 1 j)) y :=
  rfl

/-- **The chart of the base word of a list of charged base letters on the pins of their letters is the pin chart of
the typed word of the letters**, read through the recast pins and the coordinates of the letters. -/
theorem palWordChart_chargedList : ∀ (l : List A) (hw : ∀ a ∈ l, (cb a).word = chargedLetterWord D period (dl a)),
    ((baseFrameData cb fb xfer C positive conj keep roots).palWordChart (chargedListWord B l)).submatrix
        (fun pins => pins ∘
          Fin.cast (congrArg len (palWord_chargedListWord cb fb dl xfer C positive conj keep roots l hw)))
        (chargedListEquiv fb dl l) =
      chargedWordChart D period (letterList dl l)
  | [], _ => by
    ext pins x
    rfl
  | a :: l, hw => by
    have ih := palWordChart_chargedList l fun b hb => hw b (List.mem_cons_of_mem a hb)
    ext pins ⟨x, y⟩
    rw [chargedWordChart_letterList_cons, ← ih, ChargedBase.shore_of_word_eq (hw a List.mem_cons_self)]
    exact palWordChart_cons cb fb xfer C positive conj keep roots a l _ x _

/-- **A member between the openings of two base words of charged base letters on the pins of their letters is a member
between the opened words of the letters** (for Lemma 15.17), with the coordinates of the letters. -/
theorem bank_openedCharged {l l' : List A} (hw : ∀ a ∈ l, (cb a).word = chargedLetterWord D period (dl a))
    (hw' : ∀ a ∈ l', (cb a).word = chargedLetterWord D period (dl a))
    {M : Matrix (oneSlotPt S × Fine.wordTy (baseY A fb) (chargedListWord B l'))
      (oneSlotPt S × Fine.wordTy (baseY A fb) (chargedListWord B l)) ℂ}
    (h : M ∈ (Lp).currentCodeMapBank
      (shores (openedWord D period ((baseFrameData cb fb xfer C positive conj keep roots).palWord
        (chargedListWord B l))))
      (shores (openedWord D period ((baseFrameData cb fb xfer C positive conj keep roots).palWord
        (chargedListWord B l'))))
      (currents (openedWord D period ((baseFrameData cb fb xfer C positive conj keep roots).palWord
        (chargedListWord B l))))
      (currents (openedWord D period ((baseFrameData cb fb xfer C positive conj keep roots).palWord
        (chargedListWord B l'))))
      (openedChart S ((baseFrameData cb fb xfer C positive conj keep roots).palWord (chargedListWord B l))
        ((baseFrameData cb fb xfer C positive conj keep roots).palWordChart (chargedListWord B l)))
      (openedChart S ((baseFrameData cb fb xfer C positive conj keep roots).palWord (chargedListWord B l'))
        ((baseFrameData cb fb xfer C positive conj keep roots).palWordChart (chargedListWord B l')))) :
    M.submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (chargedListEquiv fb dl l'))
        ((Equiv.refl (oneSlotPt S)).prodCongr (chargedListEquiv fb dl l)) ∈
      (Lp).currentCodeMapBank (shores (openedKeptWord D period (letterList dl l)))
        (shores (openedKeptWord D period (letterList dl l'))) (currents (openedKeptWord D period (letterList dl l)))
        (currents (openedKeptWord D period (letterList dl l'))) (openedKeptChart S (letterList dl l))
        (openedKeptChart S (letterList dl l')) :=
  bank_recastWords
    (congrArg (openedWord D period) (palWord_chargedListWord cb fb dl xfer C positive conj keep roots l hw))
    (congrArg (openedWord D period) (palWord_chargedListWord cb fb dl xfer C positive conj keep roots l' hw'))
    _ _
    (openedChart_recast S (palWord_chargedListWord cb fb dl xfer C positive conj keep roots l hw) _
      (palWordChart_chargedList cb fb dl xfer C positive conj keep roots l hw))
    (openedChart_recast S (palWord_chargedListWord cb fb dl xfer C positive conj keep roots l' hw') _
      (palWordChart_chargedList cb fb dl xfer C positive conj keep roots l' hw')) h

end Lists

/-! ## The letters `W` and `Wᵛ` of the cell -/

section Wire

/-- **The charged base letter of a letter of the cell**: `V = W_1` for `W`, `Vᵛ = W_(N−1)` for `Wᵛ`. -/
def wireLetter : Bool → ShoreCharged
  | false => .V
  | true => .Vd

variable (period) in
/-- **The letter of charge `±1` of a charged base letter of the shores**: `l(L, 1)` for `V`, `l(L, −1)` for `Vᵛ`
(and `l(L, 1)` for the letters of the other grades, which carry no letter of the expanded datum). -/
def shoreDLetter : ShoreCharged → Fin (Charged.dLetters period)
  | .Vd => Charged.dletter period false Degree.negOne
  | _ => Charged.dletter period false Degree.one

/-- The letters of the letters of the cell have charge `±1`. -/
theorem isKeptD_shoreDLetter_wire (b : Bool) : Charged.IsKeptD period (shoreDLetter period (wireLetter b)) := by
  cases b
  · exact Charged.isKeptD_one period false
  · exact Charged.isKeptD_negOne period false

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite S.charts) (cR1 cRv : ChargedBase S)

/-- **`V` and `Vᵛ` sit on the pins of `l(L, 1)` and `l(L, −1)`**, at their currents (Section 15). -/
theorem shoreCharged_wire_word (b : Bool) :
    (shoreCharged M cR1 cRv (wireLetter b)).word = chargedLetterWord D period (shoreDLetter period (wireLetter b)) := by
  cases b
  · show Word.letter (false, baseCurrent D period false 1) =
      Word.letter (chargeLetter (Lp) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) (Charged.dletter period false Degree.one))
    rw [chargeLetter_letter, Degree.charge_one]
    show Word.letter (false, ((((1 : ℕ) : ZMod (Lp).leftOrder)), (0 : ZMod (Lp).rightOrder))) =
      Word.letter (false, (ZMod.castHom (localPalette_leftOrder_dvd D period) (ZMod (Lp).leftOrder) 1, 0))
    rw [map_one, Nat.cast_one]
  · show Word.letter (false, baseCurrent D period false (period - 1)) =
      Word.letter (chargeLetter (Lp) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) (Charged.dletter period false Degree.negOne))
    rw [chargeLetter_letter, Degree.charge_negOne]
    show Word.letter (false, ((((period - 1 : ℕ) : ZMod (Lp).leftOrder)), (0 : ZMod (Lp).rightOrder))) =
      Word.letter (false, (ZMod.castHom (localPalette_leftOrder_dvd D period) (ZMod (Lp).leftOrder) (-1), 0))
    rw [natCast_eq_castHom_natCast (localPalette_leftOrder_dvd D period) (period - 1), natCast_pred_eq_neg_one]

/-- The letters of a word in the letters of the cell sit on the pins of their letters of charge `±1`. -/
theorem shoreCharged_wire_words (l : List Bool) :
    ∀ a ∈ l.map wireLetter, (shoreCharged M cR1 cRv a).word = chargedLetterWord D period (shoreDLetter period a) := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact shoreCharged_wire_word M cR1 cRv b

variable (period) in
/-- **The letters of charge `±1` of a word in the letters `W`, `Wᵛ` of the cell**: `l(L, 1)` for `W`, `l(L, −1)`
for `Wᵛ`. -/
abbrev wireKept (l : List Bool) : List (Fin (Charged.dLetters period)) :=
  letterList (shoreDLetter period) (l.map wireLetter)

/-- The letters of a word in the letters of the cell have charge `±1`. -/
theorem wireKept_kept (l : List Bool) : ∀ x ∈ wireKept period l, Charged.IsKeptD period x := by
  intro x hx
  rw [wireKept, letterList_eq_map, List.map_map] at hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  exact isKeptD_shoreDLetter_wire b

variable (fR : FineBase S) {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **A member between the openings of the base words of two words in the letters of the cell is a member between the
opened words of their letters of charge `±1`** (for Lemma 15.17): `W ↦ l(L, 1)`, `Wᵛ ↦ l(L, −1)`. -/
theorem bank_wireKept {l l' : List Bool}
    {Mx : Matrix (oneSlotPt S × Fine.wordTy (baseY ShoreCharged (shoreFine M xfer fR))
        (chargedListWord Bool (l'.map wireLetter)))
      (oneSlotPt S × Fine.wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (chargedListWord Bool (l.map wireLetter)))
      ℂ}
    (h : Mx ∈ (Lp).currentCodeMapBank
      (shores (openedWord D period ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj
        keep roots).palWord (chargedListWord Bool (l.map wireLetter)))))
      (shores (openedWord D period ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj
        keep roots).palWord (chargedListWord Bool (l'.map wireLetter)))))
      (currents (openedWord D period ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive
        conj keep roots).palWord (chargedListWord Bool (l.map wireLetter)))))
      (currents (openedWord D period ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive
        conj keep roots).palWord (chargedListWord Bool (l'.map wireLetter)))))
      (openedChart S ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj keep
          roots).palWord (chargedListWord Bool (l.map wireLetter)))
        ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj keep roots).palWordChart
          (chargedListWord Bool (l.map wireLetter))))
      (openedChart S ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj keep
          roots).palWord (chargedListWord Bool (l'.map wireLetter)))
        ((baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj keep roots).palWordChart
          (chargedListWord Bool (l'.map wireLetter))))) :
    Mx.submatrix ((Equiv.refl (oneSlotPt S)).prodCongr
          (chargedListEquiv (shoreFine M xfer fR) (shoreDLetter period) (l'.map wireLetter)))
        ((Equiv.refl (oneSlotPt S)).prodCongr
          (chargedListEquiv (shoreFine M xfer fR) (shoreDLetter period) (l.map wireLetter))) ∈
      (Lp).currentCodeMapBank (shores (openedKeptWord D period (wireKept period l)))
        (shores (openedKeptWord D period (wireKept period l'))) (currents (openedKeptWord D period (wireKept period l)))
        (currents (openedKeptWord D period (wireKept period l'))) (openedKeptChart S (wireKept period l))
        (openedKeptChart S (wireKept period l')) :=
  bank_openedCharged (shoreCharged M cR1 cRv) (shoreFine M xfer fR) (shoreDLetter period) xfer C positive conj keep
    roots (shoreCharged_wire_words M cR1 cRv l) (shoreCharged_wire_words M cR1 cRv l') h

end Wire

end SymPlGH.Evaluation.Odd.Record
