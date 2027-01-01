module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberPassage
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageField

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of a reference with its block through a word, as a member

Lemma 13.19 (a word is passed by successive passages; cabling), Lemma 13.25 (the tensor rule);
Lemma 15.19.

At a placement of the member frame of a merged frame (`LinePlacement.placement`), a word of letters is placed on the
concatenated words of its letters at the ordered product of the letter charts, read on the coordinates of the word
(`LinePlacement.lettersWordChart`). When the passages of a carrier (the lines of a sort, or the frame) through the
letters are members, its passages through the words built from them by successive passage are members
(`LinePlacement.wordPass_mem`, `LinePlacement.lettersWordPass`: the literal exchange through the empty word, the
successive passage through a product). A reference with its block then passes
a word by a member when the passage of the frame through the word is a member (`LinePlacement.placement_passage_mem`,
on the coordinates `lineBlockPassMat`); the passage of a merged frame through its words is this passage
(`mergedPassPB_eq_line`, since `Passage.cable` is `lineLetterCable`), so the fields `passage` and `passageInv` of the
members of a merged frame hold at the placement (`LinePlacement.placement_passage`,
`LinePlacement.placement_passageInv`).

At the placement of a code family, the passages are those of the word carriers (`wordCarrier`), whose frame passage is
the cable of the passages through the codes of the slots: `SlotPlacementData.placement_passage`,
`SlotPlacementData.placement_passageInv`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **The cable of a passage of a merged frame is `lineLetterCable`** of its frame passage and line passage. -/
theorem MergedFrame.Passage.cable_eq_line {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {MF : MergedFrame σ slots k} {Y : Type} [Fintype Y] [DecidableEq Y] (Pa : MF.Passage Y) :
    ∀ p, Pa.cable p = lineLetterCable Pa.framePass Pa.linePass p
  | 0 => rfl
  | p + 1 => by
    funext y' t' x' t x y
    simp only [MergedFrame.Passage.cable, lineLetterCable, MergedFrame.Passage.cable_eq_line Pa p]

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP)

/-- **The passage `cp` of the lines of a sort through a carrier**, on the line coordinates. -/
def objPassAt {Y : Type} (cp : Y → P → P → Y → ℂ) (s : D.sorts) : Matrix (Y × Lc.LineX s) (Lc.LineX s × Y) ℂ :=
  fun a b => cp a.1 (Lc.linePt a.2) (Lc.linePt b.1) b.2

end LineCoords

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The chart of a word of letters on the coordinates of the word**: the ordered product of the letter charts. -/
def lettersWordChart (w : List (Fin D.letters)) :
    Matrix (Fin (len (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))) → Fin qP ⊕ Fin qP)
      (WordIdx D.letterDim w) ℂ :=
  (Lp.placement.tupleChart ((MMF).toPhysical.lettersWord w)).submatrix id ((MMF).wordIdxEquiv w).symm

/-- The chart of a word of letters is an isometry. -/
theorem lettersWordChart_iso (w : List (Fin D.letters)) :
    (Lp.lettersWordChart MF slotOf typed hslot Mem w)ᴴ * Lp.lettersWordChart MF slotOf typed hslot Mem w = 1 :=
  isometry_submatrix _ _ (Lp.placement.tupleChart_iso _)

/-- The chart of a word of letters, read through the word index equivalence, is the tuple chart of
the letters word. -/
theorem lettersWordChart_apply (w : List (Fin D.letters)) (z) (y : Index (MMF).dim ((MMF).toPhysical.lettersWord w)) :
    Lp.lettersWordChart MF slotOf typed hslot Mem w z ((MMF).wordIdxEquiv w y) =
      Lp.placement.tupleChart ((MMF).toPhysical.lettersWord w) z y := by
  change Lp.placement.tupleChart ((MMF).toPhysical.lettersWord w) z
    (((MMF).wordIdxEquiv w).symm ((MMF).wordIdxEquiv w y)) = _
  rw [Equiv.symm_apply_apply]

/-- The chart of `a :: w` is the ordered product of the letter chart of `a` and the chart of `w`. -/
theorem lettersWordChart_cons (a : Fin D.letters) (w : List (Fin D.letters)) :
    Lp.lettersWordChart MF slotOf typed hslot Mem (a :: w) =
      orderedProductChart (Lp.letterChart a) (Lp.lettersWordChart MF slotOf typed hslot Mem w) := by
  ext z x
  rfl

/-- The identity of a word of letters is a member at its chart. -/
theorem lettersWordChart_wire : ∀ w : List (Fin D.letters),
    (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ∈ Rp.currentCodeMapBank
      (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
      (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
      (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
      (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
      (Lp.lettersWordChart MF slotOf typed hslot Mem w) (Lp.lettersWordChart MF slotOf typed hslot Mem w)
  | [] => Lp.emptyWire
  | a :: w => by
    have pair := Rp.currentCodeMapBank_parallel (Lp.letterWire a) (lettersWordChart_wire w)
    rw [Matrix.one_kronecker_one] at pair
    have h := Rp.currentCodeMapBank_recastCuts
      (u' := shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w))))
      (v' := shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w))))
      (p' := currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w))))
      (q' := currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w))))
      (A' := Lp.lettersWordChart MF slotOf typed hslot Mem (a :: w))
      (B' := Lp.lettersWordChart MF slotOf typed hslot Mem (a :: w)) pair rfl rfl
      (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
      (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
    rwa [Matrix.submatrix_one_equiv] at h

/-- **The passage of a carrier through a word is a member** (Lemma 13.19), for passages through the words built from
the passages `Ca` through the letters, members at the letter charts, by successive passage: the literal exchange
through the empty word, `successiveCarrierPassage` through a product. -/
theorem wordPass_mem {X : Type} [Fintype X] [DecidableEq X] {Xw : Word (Letter Rp)}
    {χX : Matrix (Fin (len Xw) → Fin qP ⊕ Fin qP) X ℂ} (isoX : χXᴴ * χX = 1)
    (wireX : (1 : Matrix X X ℂ) ∈ Rp.currentCodeMapBank (shores Xw) (shores Xw) (currents Xw) (currents Xw) χX χX)
    (Ca : ∀ a : Fin D.letters, Matrix (Fin (D.letterDim a) × X) (X × Fin (D.letterDim a)) ℂ)
    (hCa : ∀ a, Ca a ∈ Rp.currentCodeMapBank (Fin.append (shores Xw) (shores (Lp.letterWord a)))
      (Fin.append (shores (Lp.letterWord a)) (shores Xw)) (Fin.append (currents Xw) (currents (Lp.letterWord a)))
      (Fin.append (currents (Lp.letterWord a)) (currents Xw)) (orderedProductChart χX (Lp.letterChart a))
      (orderedProductChart (Lp.letterChart a) χX))
    (Cw : ∀ w : List (Fin D.letters), Matrix (WordIdx D.letterDim w × X) (X × WordIdx D.letterDim w) ℂ)
    (hnil : Cw [] = SymPlGH.CopyPartition.coordinateCodeExchange (D := X) (X := Unit))
    (hcons : ∀ a w, Cw (a :: w) = SymPlGH.CopyPartition.successiveCarrierPassage (Ca a) (Cw w)) :
    ∀ w : List (Fin D.letters), Cw w ∈ Rp.currentCodeMapBank
      (Fin.append (shores Xw) (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))) (shores Xw))
      (Fin.append (currents Xw) (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))) (currents Xw))
      (orderedProductChart χX (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) χX)
  | [] => by
    rw [hnil]
    exact bank_unitPass _ _ wireX
  | a :: w => by
    have h := Rp.currentCodeMapBank_successiveCarrierPassage isoX (Lp.letterIso a)
      (Lp.lettersWordChart_iso MF slotOf typed hslot Mem w) (hCa a)
      (wordPass_mem isoX wireX Ca hCa Cw hnil hcons w) (Lp.letterWire a)
      (Lp.lettersWordChart_wire MF slotOf typed hslot Mem w)
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores Xw)
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w)))))
      (v' := Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w))))
        (shores Xw))
      (p' := Fin.append (currents Xw)
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w)))))
      (q' := Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord (a :: w))))
        (currents Xw))
      (A' := orderedProductChart χX (Lp.lettersWordChart MF slotOf typed hslot Mem (a :: w)))
      (B' := orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem (a :: w)) χX) h rfl rfl
      (congrArg (Fin.append (shores Xw)) (shores_tensor _ _).symm)
      (congrArg (fun x => Fin.append x (shores Xw)) (shores_tensor _ _).symm)
      (congrArg (Fin.append (currents Xw)) (currents_tensor _ _).symm)
      (congrArg (fun x => Fin.append x (currents Xw)) (currents_tensor _ _).symm)
      (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
    rw [hcons]
    exact r

/-- **The passage of the lines of a sort through a word is a member** (Lemma 13.19), for passages through the
words built from the passages `Ca` through the letters, members at the letter charts, by successive passage. -/
theorem lettersWordPass
    (Ca : ∀ (a : Fin D.letters) s, Matrix (Fin (D.letterDim a) × Lp.LineX s) (Lp.LineX s × Fin (D.letterDim a)) ℂ)
    (hCa : ∀ a s, Ca a s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.letterWord a)))
      (Fin.append (shores (Lp.letterWord a)) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.letterWord a)))
      (Fin.append (currents (Lp.letterWord a)) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.letterChart a))
      (orderedProductChart (Lp.letterChart a) (Lp.lineChart s)))
    (Cw : ∀ (w : List (Fin D.letters)) s,
      Matrix (WordIdx D.letterDim w × Lp.LineX s) (Lp.LineX s × WordIdx D.letterDim w) ℂ)
    (hnil : ∀ s, Cw [] s = SymPlGH.CopyPartition.coordinateCodeExchange (D := Lp.LineX s) (X := Unit))
    (hcons : ∀ a w s, Cw (a :: w) s = SymPlGH.CopyPartition.successiveCarrierPassage (Ca a s) (Cw w s))
    (w : List (Fin D.letters)) (s : D.sorts) : Cw w s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s))
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s))
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) (Lp.lineChart s)) :=
  Lp.wordPass_mem MF slotOf typed hslot Mem (Lp.lineIso s) (Lp.lineWire s) (fun a => Ca a s) (fun a => hCa a s)
    (fun w => Cw w s) (hnil s) (fun a w => hcons a w s) w

/-- **The passage of a reference with its block through a word is a member** (Lemma 13.19), as a member of the
bank at the charts of the two words, when the lines and the frame pass the word by members. -/
theorem placement_passage_mem (w : List (Fin D.letters))
    (FP : Matrix (WordIdx D.letterDim w × MF.T) (MF.T × WordIdx D.letterDim w) ℂ)
    (cp : WordIdx D.letterDim w → MF.P → MF.P → WordIdx D.letterDim w → ℂ)
    (cpM : ∀ s, Matrix (WordIdx D.letterDim w × Lp.LineX s) (Lp.LineX s × WordIdx D.letterDim w) ℂ)
    (hcp : ∀ s a b, cpM s a b = cp a.1 (Lp.linePt a.2) (Lp.linePt b.1) b.2)
    (passL : ∀ s, cpM s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s))
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s))
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) (Lp.lineChart s)))
    (passF : FP ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord)
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord)
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) Lp.frameChart))
    {p : ℕ} (τ : Fin p → D.sorts) :
    (Matrix.of fun a b => lineBlockPassMat D MF.sortP MF.T FP cp τ ((MMF).wordIdxEquiv w a.1, a.2)
        (b.1, (MMF).wordIdxEquiv w b.2) :
      Matrix (Index (MMF).dim ((MMF).toPhysical.lettersWord w) ×
          Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)))
        (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)) ×
          Index (MMF).dim ((MMF).toPhysical.lettersWord w)) ℂ) ∈ Rp.currentCodeMapBank
      (shores (Lp.placement.realization.realize
        (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))))
      (shores (Lp.placement.realization.realize
        (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))))
      (currents (Lp.placement.realization.realize
        (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))))
      (currents (Lp.placement.realization.realize
        (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))))
      (Lp.placement.tupleChart (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w)))
      (Lp.placement.tupleChart (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))) := by
  have M := Lp.blockPass_mem (Lp.lettersWordChart_iso MF slotOf typed hslot Mem w)
    (Lp.lettersWordChart_wire MF slotOf typed hslot Mem w) cpM passL cp hcp FP passF τ
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.placement.realization.realize
      (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))))
    (v' := shores (Lp.placement.realization.realize
      (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))))
    (p' := currents (Lp.placement.realization.realize
      (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))))
    (q' := currents (Lp.placement.realization.realize
      (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))))
    (A' := Lp.placement.tupleChart (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w)))
    (B' := Lp.placement.tupleChart (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩))))
    M rfl rfl (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm
    (currents_tensor _ _).symm ((Equiv.refl _).prodCongr ((MMF).wordIdxEquiv w))
    (((MMF).wordIdxEquiv w).prodCongr (Equiv.refl _))
    (by
      ext z ⟨i, y⟩
      show _ * Lp.lettersWordChart MF slotOf typed hslot Mem w _ ((MMF).wordIdxEquiv w y) = _
      exact (congrArg (_ * ·) (Lp.lettersWordChart_apply MF slotOf typed hslot Mem w _ y)).trans rfl)
    (by
      ext z ⟨y, i⟩
      show Lp.lettersWordChart MF slotOf typed hslot Mem w _ ((MMF).wordIdxEquiv w y) * _ = _
      exact (congrArg (· * _) (Lp.lettersWordChart_apply MF slotOf typed hslot Mem w _ y)).trans rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨y', a'⟩ ⟨a, y⟩
  rfl

/-- **The passage of a merged frame through a word is the passage on the coordinates** with the frame passage and
the line passage of its passage through the word. -/
theorem mergedPassPB_eq_line (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))
    (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    mergedPassPB D MF slotOf typed hslot Mem Wp w τ =
      Matrix.of fun a b => lineBlockPassMat D MF.sortP MF.T (Wp w).framePass (Wp w).linePass τ
        ((MMF).wordIdxEquiv w a.1, a.2) (b.1, (MMF).wordIdxEquiv w b.2) := by
  ext a b
  simp only [mergedPassPB, mergedPassMat, lineBlockPassMat, Matrix.of_apply, MergedFrame.Passage.cable_eq_line]

variable (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

/-- **The passage of a reference with its block through a word is a member** (Lemma 13.19): the field `passage` of
the members of a merged frame at the placement, when its line and frame passages through the words are members. -/
theorem placement_passage
    (passL : ∀ w s, Lp.objPassAt (Wp w).linePass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s))
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s))
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) (Lp.lineChart s)))
    (passF : ∀ w, (Wp w).framePass ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord)
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord)
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) Lp.frameChart))
    (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    lineBankMem D MF.sortP MF.T Lp.placement (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))
      (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (mergedPassPB D MF slotOf typed hslot Mem Wp w τ) := by
  rw [mergedPassPB_eq_line]
  exact lineBankMem_of_mem _ (Lp.placement_passage_mem MF slotOf typed hslot Mem w (Wp w).framePass
    (Wp w).linePass (Lp.objPassAt (Wp w).linePass) (fun _ _ _ => rfl) (passL w) (passF w) τ)

/-- **The passage back through a word is a member** when the bank is closed under adjoints: the field `passageInv`
of the members of a merged frame at the placement. -/
theorem placement_passageInv (adj : Rp.AdjointClosed)
    (passL : ∀ w s, Lp.objPassAt (Wp w).linePass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s))
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s))
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) (Lp.lineChart s)))
    (passF : ∀ w, (Wp w).framePass ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord)
        (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord)
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w)))
        (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.lettersWordChart MF slotOf typed hslot Mem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Mem w) Lp.frameChart))
    (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    lineBankMem D MF.sortP MF.T Lp.placement (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))
      (mergedPassGen D MF slotOf typed hslot Mem Wp w τ)ᴴ :=
  lineBankMem_conjTranspose _ adj (Lp.placement_passage MF slotOf typed hslot Mem Wp passL passF w τ)

end LinePlacement

/-! ## The passage through a word at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

namespace SlotPlacementData

/-- **The chart of a word of letters on the coordinates of the word**: the ordered product of the letter charts. -/
def lettersWordChart (w : List (Fin D.letters)) :
    Matrix (Fin (len ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w))) → Fin qP ⊕ Fin qP)
      (WordIdx D.letterDim w) ℂ :=
  ((S.placement sort).tupleChart ((MF).toPhysical.lettersWord w)).submatrix id ((MF).wordIdxEquiv w).symm

/-- The chart of a word of letters is an isometry. -/
theorem lettersWordChart_iso (w : List (Fin D.letters)) :
    (S.lettersWordChart sort R full slotOf typed hslot Mem w)ᴴ *
      S.lettersWordChart sort R full slotOf typed hslot Mem w = 1 :=
  (S.toLine sort).lettersWordChart_iso (R.toMergedFrame full) slotOf typed hslot Mem w

/-- The chart of a word of letters, read through the word index equivalence, is the tuple chart of
the letters word. -/
theorem lettersWordChart_apply (w : List (Fin D.letters)) (z) (y : Index (MF).dim ((MF).toPhysical.lettersWord w)) :
    S.lettersWordChart sort R full slotOf typed hslot Mem w z ((MF).wordIdxEquiv w y) =
      (S.placement sort).tupleChart ((MF).toPhysical.lettersWord w) z y :=
  (S.toLine sort).lettersWordChart_apply (R.toMergedFrame full) slotOf typed hslot Mem w z y

/-- The chart of `a :: w` is the ordered product of the letter chart of `a` and the chart of `w`. -/
theorem lettersWordChart_cons (a : Fin D.letters) (w : List (Fin D.letters)) :
    S.lettersWordChart sort R full slotOf typed hslot Mem (a :: w) =
      orderedProductChart (S.letterChart a) (S.lettersWordChart sort R full slotOf typed hslot Mem w) :=
  (S.toLine sort).lettersWordChart_cons (R.toMergedFrame full) slotOf typed hslot Mem a w

/-- The identity of a word of letters is a member at its chart. -/
theorem lettersWordChart_wire (w : List (Fin D.letters)) :
    (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ∈ Rp.currentCodeMapBank
      (shores ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w)))
      (shores ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w)))
      (currents ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w)))
      (currents ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w)))
      (S.lettersWordChart sort R full slotOf typed hslot Mem w)
      (S.lettersWordChart sort R full slotOf typed hslot Mem w) :=
  (S.toLine sort).lettersWordChart_wire (R.toMergedFrame full) slotOf typed hslot Mem w

variable (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
  (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
  (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
  (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
  (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))

include hP in
/-- **The passage of a code through a word is a member** (Lemma 13.19): the literal exchange through the empty
word, the successive passage through the letters. -/
theorem lettersWordPass (w : List (Fin D.letters)) (s : D.sorts) :
    (wordCarrier D F P w).pass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s))
        (shores ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w))))
      (Fin.append (shores ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w)))
        (shores (S.codeWord s)))
      (Fin.append (currents (S.codeWord s))
        (currents ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w))))
      (Fin.append (currents ((S.placement sort).realization.realize ((MF).toPhysical.lettersWord w)))
        (currents (S.codeWord s)))
      (orderedProductChart (S.codeChart s) (S.lettersWordChart sort R full slotOf typed hslot Mem w))
      (orderedProductChart (S.lettersWordChart sort R full slotOf typed hslot Mem w) (S.codeChart s)) :=
  (S.toLine sort).lettersWordPass (R.toMergedFrame full) slotOf typed hslot Mem (fun a s => (P a).pass s) hP
    (fun w s => (wordCarrier D F P w).pass s) (fun _ => rfl) (fun _ _ _ => rfl) w s

include hP in
/-- **The passage of a reference with its block through a word is a member** (Lemma 13.19), as a member of the
bank at the charts of the two words. -/
theorem placement_passage_mem (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    slotPassPB D F R full slotOf P typed hslot Mem w τ ∈ Rp.currentCodeMapBank
      (shores ((S.placement sort).realization.realize
        (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w))))
      (shores ((S.placement sort).realization.realize
        (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))))
      (currents ((S.placement sort).realization.realize
        (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w))))
      (currents ((S.placement sort).realization.realize
        (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))))
      ((S.placement sort).tupleChart (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w)))
      ((S.placement sort).tupleChart (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))) := by
  have e : slotPassPB D F R full slotOf P typed hslot Mem w τ =
      Matrix.of fun a b => lineBlockPassMat D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort)
        (F.framePassage (wordCarrier D F P w) sort) (pointPass (wordCarrier D F P w)) τ
        ((MF).wordIdxEquiv w a.1, a.2) (b.1, (MF).wordIdxEquiv w b.2) := by
    ext a b
    exact congrFun (congrFun (blockPassMat_eq (wordCarrier D F P w) sort τ) ((MF).wordIdxEquiv w a.1, a.2))
      (b.1, (MF).wordIdxEquiv w b.2)
  rw [e]
  exact (S.toLine sort).placement_passage_mem (R.toMergedFrame full) slotOf typed hslot Mem w
    (F.framePassage (wordCarrier D F P w) sort) (pointPass (wordCarrier D F P w))
    (fun s => (wordCarrier D F P w).pass s)
    (fun s a b => (pointPass_same (wordCarrier D F P w) s a.2 b.1 a.1 b.2).symm)
    (S.lettersWordPass sort R full slotOf typed hslot Mem P hP w)
    (currentCodeMapBank_frameCable (S.lettersWordChart_iso sort R full slotOf typed hslot Mem w)
      (S.lettersWordChart_wire sort R full slotOf typed hslot Mem w) (fun i => S.codeWord (sort i))
      (fun i => S.codeChart (sort i)) (fun i => S.codeIso (sort i)) (fun i => S.codeWire (sort i))
      (fun i => (wordCarrier D F P w).pass (sort i))
      (fun i => S.lettersWordPass sort R full slotOf typed hslot Mem P hP w (sort i))) τ

include hP in
/-- **The passage of a reference with its block through a word is a member** (Lemma 13.19): the field `passage`
of `SlotMembers` at the placement. -/
theorem placement_passage (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w))
      (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (slotPassPB D F R full slotOf P typed hslot Mem w τ) :=
  bankMem_of_mem _ (S.placement_passage_mem sort R full slotOf typed hslot Mem P hP w τ)

include hP in
/-- **The passage back through a word is a member** when the bank is closed under adjoints: the field
`passageInv` of `SlotMembers` at the placement. -/
theorem placement_passageInv (adj : Rp.AdjointClosed) (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w))
      (slotPassGen D F R full slotOf P typed hslot Mem w τ)ᴴ :=
  bankMem_of_mem _ (adj (S.placement_passage_mem sort R full slotOf typed hslot Mem P hP w τ))

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
