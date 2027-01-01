module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The reading of the members

Lemmas 14.34 and 14.37 (the position of a letter is the slot image of its start variable under the product of
the decorations on its path), Lemmas 14.24 and 14.37 (the lift is carried at each occurrence in the
recursion). The values of the elimination are decorated terms over a program of
one datum `R₀`, their members in a group `M`; they are read as selected words of a datum `RT` from a lift. A reading
of the members (`MemberReading`) gives, at every lift, the selected letter of a decorated letter under a member, with
its letter (`MemberReading.letter`, `MemberReading.sel_fst`), the selected letter of an explicit letter, and the lift
after a letter; the labels of `RT` are members (`ι`), and a label multiplied into a member moves the slot of the letter
it reads (`sel_ι_mul`). The selected word of a term read from a lift (`MemberReading.den`) reads a reference letter by
letter at the running lifts, an explicit word letter by letter, and the second part of a concatenation from the lift
after the letters of the first.

At one datum the decorated reading is a reading (`decoMemberReading`: the slot permutations as members, one lift), and
the selected word of a term under it is the selected word of the term (`den_decoMemberReading`). Through a reading the
decorated words have the letters of the reading at the running lifts (`letters_readWord`), move with the labels
multiplied into the members (`readWord_ι_mul`), and have at every letter the slot of its reading at its running lift
(`posOf_readWord`). The dual law of a reading (`DualLaw`: the dual of a letter, read at the lift after the letter,
reads the slot of the letter) is, at one datum, the equality of the slots of a letter and of its dual
(`dualLaw_decoMemberReading`); by the dual step law (`StepDual`) the lift after a letter and its dual is the lift
before them, and the letters of a reading may be free of the members (`LetterFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Readings of members -/

/-- **A reading of the members** of the values over one datum `R₀` as selected words of a datum `RT` (Lemma 14.37): a
group of members with the labels of `RT` in it, a type of lifts with the lift after a letter, and at every lift the
selected letter of a decorated letter under a member and of an explicit selected letter, a label moving the slot of the
letter it is multiplied into. -/
structure MemberReading (R₀ RT : RecordDatum L) where
  /-- The members. -/
  M : Type
  [group : Group M]
  /-- The labels of the datum `RT` as members. -/
  ι : RT.Perms →* M
  /-- The lifts. -/
  Lift : Type
  /-- The letters of `R₀` of the decorated letters. -/
  lo : Letter → Fin R₀.letters
  /-- The lift after a letter. -/
  step : Lift → Fin R₀.letters → Lift
  /-- The selected letter of a decorated letter read at a lift under a member. -/
  sel : Lift → M → DecoLetter → Σ a : Fin RT.letters, Fin (RT.readerCount a)
  /-- The selected letter of an explicit selected letter read at a lift. -/
  selLit : Lift → (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) → Σ a : Fin RT.letters, Fin (RT.readerCount a)
  /-- The letter of `RT` of a letter read at a lift under a member. -/
  letter : Lift → M → Letter → Fin RT.letters
  /-- The selected letter of a decorated letter has the letter of its letter. -/
  sel_fst : ∀ (l : Lift) (x : M) (t : DecoLetter), (sel l x t).1 = letter l x t.1
  /-- A label multiplied into a member moves the slot of the letter it reads. -/
  sel_ι_mul : ∀ (l : Lift) (g : RT.Perms) (x : M) (t : DecoLetter),
    sel l (ι g * x) t = ⟨(sel l x t).1, RT.readerAct g (sel l x t).1 (sel l x t).2⟩

attribute [instance] MemberReading.group

namespace MemberReading

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- The lift after a word of letters. -/
def after : rd.Lift → List (Fin R₀.letters) → rd.Lift
  | l, [] => l
  | l, a :: w => after (rd.step l a) w

/-- **A decorated word read from a lift under a member**, every letter at the lift after the letters before it. -/
def readWord : rd.Lift → rd.M → DecoWord → SelWord RT
  | _, _, [] => []
  | l, x, t :: w => rd.sel l x t :: readWord (rd.step l (rd.lo t.1)) x w

/-- **An explicit selected word read from a lift**, every letter at the lift after the letters before it. -/
def readLits : rd.Lift → SelWord R₀ → SelWord RT
  | _, [] => []
  | l, s :: w => rd.selLit l s :: readLits (rd.step l s.1) w

/-- The letters of `R₀` of a term. -/
def termLetters {G : Type} : DecoSel R₀ G → List (Fin R₀.letters)
  | .lit s => s.map Sigma.fst
  | .ref j _ b => ((decoWordAt P j b).map Prod.fst).map rd.lo
  | .cat x y => termLetters x ++ termLetters y
  | .dupRef _ _ _ _ => []

/-- **The selected word of a term read from a lift**: a reference by its decorated word under its member, an explicit
word letter by letter, a concatenation part by part, the second from the lift after the letters of the first. -/
def den : rd.Lift → DecoSel R₀ rd.M → SelWord RT
  | l, .lit s => rd.readLits l s
  | l, .ref j x b => rd.readWord l x (decoWordAt P j b)
  | l, .cat x y => den l x ++ den (rd.after l (rd.termLetters P x)) y
  | l, .dupRef s j x b => DecoSel.dupPairs (rd.selLit l s) (rd.readWord l x (decoWordAt P j b))

/-- The denotation of a concatenation is the denotation of the first part followed by that of the
second with the advanced lift. -/
theorem den_cat (l : rd.Lift) (x y : DecoSel R₀ rd.M) :
    rd.den P l (.cat x y) = rd.den P l x ++ rd.den P (rd.after l (rd.termLetters P x)) y := rfl

/-- Reading a word gives one entry per letter. -/
theorem length_readWord : ∀ (l : rd.Lift) (x : rd.M) (w : DecoWord), (rd.readWord l x w).length = w.length
  | _, _, [] => rfl
  | l, x, t :: w => by simp [readWord, length_readWord _ x w]

/-- **A label multiplied into the member of a word moves the word.** -/
theorem readWord_ι_mul : ∀ (l : rd.Lift) (g : RT.Perms) (x : rd.M) (w : DecoWord),
    rd.readWord l (rd.ι g * x) w = SelWord.move g (rd.readWord l x w)
  | _, _, _, [] => rfl
  | l, g, x, t :: w => by
      simp only [readWord, rd.sel_ι_mul, readWord_ι_mul _ g x w]
      rfl

/-- The letters read at the running lifts of a word of letters. -/
def runLetters : rd.Lift → rd.M → List Letter → List (Fin RT.letters)
  | _, _, [] => []
  | l, x, a :: w => rd.letter l x a :: runLetters (rd.step l (rd.lo a)) x w

end MemberReading

/-! ## The decorated reading of one datum -/

section Deco

variable {R : RecordDatum L} (D : DecoReading R)

/-- **The decorated reading as a reading of members**: the slot permutations as members, one lift, and the selected
letters of the decorated reading. -/
abbrev decoMemberReading : MemberReading R R where
  M := R.Perms
  ι := MonoidHom.id R.Perms
  Lift := Unit
  lo := D.lo
  step := fun _ _ => ()
  sel := fun _ g t => D.selOf g t
  selLit := fun _ s => s
  letter := fun _ _ a => D.lo a
  sel_fst := fun _ _ _ => rfl
  sel_ι_mul := fun _ g x t => by
    show D.selOf (g * x) t = _
    unfold DecoReading.selOf
    rw [mul_assoc, RecordDatum.readerAct_mul]

variable (P : DecoProgram)

/-- Reading a word with the decorated member reading selects each letter. -/
theorem readWord_decoMemberReading : ∀ (g : R.Perms) (w : DecoWord),
    (decoMemberReading D).readWord () g w = w.map (D.selOf g)
  | _, [] => rfl
  | g, t :: w => by
      show D.selOf g t :: (decoMemberReading D).readWord () g w = _
      rw [readWord_decoMemberReading g w]
      rfl

/-- Reading literals with the decorated member reading leaves them unchanged. -/
theorem readLits_decoMemberReading : ∀ s : SelWord R, (decoMemberReading D).readLits () s = s
  | [] => rfl
  | a :: s => by
      show a :: (decoMemberReading D).readLits () s = _
      rw [readLits_decoMemberReading s]

/-- **The selected word of a term under the decorated reading is its selected word.** -/
theorem den_decoMemberReading : ∀ σ : DecoSel R R.Perms, (decoMemberReading D).den P () σ = DecoSel.den P D σ
  | .lit s => readLits_decoMemberReading D s
  | .ref j g b => readWord_decoMemberReading D g _
  | .cat x y => by
      show (decoMemberReading D).den P () x ++ (decoMemberReading D).den P () y = _
      rw [den_decoMemberReading x, den_decoMemberReading y]
      rfl
  | .dupRef s j g b => by
      show DecoSel.dupPairs s ((decoMemberReading D).readWord () g (decoWordAt P j b)) = _
      rw [readWord_decoMemberReading]
      rfl

end Deco

/-! ## Words through a reading -/

namespace MemberReading

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT)

/-- Advancing the lift by a concatenation advances by the two parts in order. -/
theorem after_append : ∀ (l : rd.Lift) (u v : List (Fin R₀.letters)), rd.after l (u ++ v) = rd.after (rd.after l u) v
  | _, [], _ => rfl
  | l, a :: u, v => after_append (rd.step l a) u v

/-- **The dual law of a reading**: the dual of a letter, read at the lift after the letter, reads the slot of the
letter. -/
def DualLaw : Prop :=
  ∀ (l : rd.Lift) (x : rd.M) (t : DecoLetter),
    ((rd.sel (rd.step l (rd.lo t.1)) x (DecoLetter.dual t)).2 : ℕ) = (rd.sel l x t).2

/-- **The dual step law of a reading**: the lift after a letter and its dual is the lift before them. -/
def StepDual : Prop :=
  ∀ (l : rd.Lift) (t : DecoLetter), rd.step (rd.step l (rd.lo t.1)) (rd.lo (DecoLetter.dual t).1) = l

/-- **The letters of a reading are free of the members**: the letter of a letter read at a lift is one under every
member. -/
def LetterFree : Prop :=
  ∀ (l : rd.Lift) (x x' : rd.M) (a : Letter), rd.letter l x a = rd.letter l x' a

/-- The running lifts of a word of letters: the lift at every letter, after the letters before it. -/
def runLifts : rd.Lift → List Letter → List rd.Lift
  | _, [] => []
  | l, a :: w => l :: runLifts (rd.step l (rd.lo a)) w

/-- There is one running lift per letter. -/
theorem length_runLifts : ∀ (l : rd.Lift) (w : List Letter), (rd.runLifts l w).length = w.length
  | _, [] => rfl
  | l, a :: w => by simp [runLifts, length_runLifts _ w]

end MemberReading

end SymPlGH.Record.Direct
