module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLayerCodes
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapWitness

/-!
# The coded layers of the steps of the prefix witness of a type Q record

See Lemmas 17.26 and 17.27.

The code of an atom of a step (`QCode`) is a flag for the reflected atom and a labelled atom, a coupon or the cup of
a letter, with its labelled references. From the slots and labelled atoms of the layers of a prefix state:

* **the copies** read the first or the second tuple (`qWhichAtom`), the atoms of a copy standing right of other wires
  carry the label references of these wires first (`qPrependAtom`);
* **the rotation** of a copy by the legs of a word (`qRotCodes`) puts the nested cups of the letters first and their
  caps last (`qRotCaps`); the cup of a letter carries the label references of the wires left of it and those of its
  two legs (`qCupAtom`);
* **the reflection** reverses the coded layers and exchanges reflected and plain atoms (`qFlipCodes`);
* the comparison (`qCmpCodes`): the first copy; the second copy rotated by the legs of `L`; the reflection of the
  second copy rotated by the legs of `L U`; the reflection of the first copy; the test of a prefix (`qTestCodes`), the
  prefix and its reflection; the last comparison (`qLastCmpCodes`), the copy reading the second tuple and the reflected
  copy reading the first; the last test (`qLastTestCodes`), the closed expression itself.

For the compiled expression the tables of the codes (`qCodeWords`, `qCodeInW`, `qCodeOffs`, `qCodeBits`) are those of
the coupons with readers and of the cups of the letters, exchanged for reflected atoms; the Q templates of the coded
layers (`qTmpl`) give the steps of the prefix witness (`qStepsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

/-! ## Codes of copies, rotations and reflections -/

section Generic

variable {nA nL nC : ℕ}

/-- A labelled atom of a step: a coupon or the cup of a letter, with its labelled references. -/
abbrev QCodeAtom (nA nL nC : ℕ) := Fin (nA + nL) × TagRefsL nC

/-- **The code of an atom of a step**: whether it is reflected, and its labelled atom. -/
abbrev QCode (nA nL nC : ℕ) := Bool × QCodeAtom nA nL nC

/-- A leg of a word: the strand count, the letter and the label reference of its position. -/
abbrev QLeg (nL nC : ℕ) := ℕ × Fin nL × LabRef nC

/-- A labelled coupon as a labelled atom of a step. -/
def qLiftAtom (a : Fin nA × TagRefsL nC) : QCodeAtom nA nL nC := (Fin.castAdd nL a.1, a.2)

/-- The copy of a labelled atom reading the first or the second tuple. -/
def qWhichAtom (b : Bool) (a : Fin nA × TagRefsL nC) : Fin nA × TagRefsL nC := (a.1, whichRefsL b a.2)

/-- A labelled atom with the label references of wires put before those of the wires to its left. -/
def qPrependAtom (ctx : List (LabRef nC)) (a : Fin nA × TagRefsL nC) : Fin nA × TagRefsL nC :=
  (a.1, (a.2.1, ctx ++ a.2.2.1, a.2.2.2))

/-- The tag references of an atom without readers. -/
def qNoRefs : TagRefs := ((false, 0), (false, 0), (false, 0))

/-- **The cup of a letter** with the label references `ctx` of the wires to its left and those of its two legs, the
bent letter and the letter. -/
def qCupAtom (ctx : List (LabRef nC)) (c : Fin nL) (r : LabRef nC) : QCodeAtom nA nL nC :=
  (Fin.natAdd nA c, (qNoRefs, ctx, [revLab r, r]))

/-- **The reflection of coded layers**: reversed, with reflected and plain atoms exchanged. -/
def qFlipCodes {X : Type} (L : List (ℕ × (Bool × X))) : List (ℕ × (Bool × X)) :=
  L.reverse.map fun l => (l.1, (!l.2.1, l.2.2))

/-- **The caps of a rotation by legs**: every leg at the strands of the legs after it, its cup with the label
references `ctx` and those of the bent legs after it to its left. -/
def qRotCaps (ctx : List (LabRef nC)) (legs : List (QLeg nL nC)) : List (ℕ × QCodeAtom nA nL nC) :=
  tailsMap (fun rest (g : QLeg nL nC) =>
    ((rest.map Prod.fst).sum, qCupAtom (ctx ++ bentLabs (rest.map fun h => h.2.2)) g.2.1 g.2.2)) legs

/-- **The rotation of coded layers by legs**: the cups, the layers moved by the strands of the legs, the caps. -/
def qRotCodes (ctx : List (LabRef nC)) (legs : List (QLeg nL nC)) (Lc : List (ℕ × QCode nA nL nC)) :
    List (ℕ × QCode nA nL nC) :=
  (qRotCaps ctx legs).reverse.map (fun p => (p.1, (false, p.2))) ++ shiftSlots (legs.map Prod.fst).sum Lc ++
    (qRotCaps ctx legs).map fun p => (p.1, (true, p.2))

/-- A leg reading the first or the second tuple. -/
def qWhichLeg (b : Bool) (g : QLeg nL nC) : QLeg nL nC := (g.1, g.2.1, whichLabRef b g.2.2)

/-- The coded layers of a copy of a prefix state with its atoms changed by `f`. -/
def qCopyCodes (f : Fin nA × TagRefsL nC → Fin nA × TagRefsL nC) (P : List (ℕ × (Fin nA × TagRefsL nC))) :
    List (ℕ × QCode nA nL nC) :=
  P.map fun p => (p.1, (false, qLiftAtom (f p.2)))

/-- **The coded layers of the comparison** of a prefix state on `L U R` with the legs of `L` and of `U`: the first
copy; the second copy rotated by the legs of `L` beside the first `L`, its atoms with the first `L` and its bent `L` to
their left; the reflection of the second copy rotated by the legs of `L U` beside the first `L` and the second `U`; the
reflection of the first copy. -/
def qCmpCodes (P : List (ℕ × (Fin nA × TagRefsL nC))) (legsL legsU : List (QLeg nL nC)) :
    List (ℕ × QCode nA nL nC) :=
  qCopyCodes (qWhichAtom false) P ++
    shiftSlots (legsL.map Prod.fst).sum (qRotCodes ((legsL.map fun g => g.2.2).map (whichLabRef false))
      (legsL.map (qWhichLeg true))
      (qCopyCodes (fun a => qPrependAtom ((legsL.map fun g => g.2.2).map (whichLabRef false) ++
        bentLabs ((legsL.map fun g => g.2.2).map (whichLabRef true))) (qWhichAtom true a)) P)) ++
    shiftSlots ((legsL.map Prod.fst).sum + (legsU.map Prod.fst).sum) (qFlipCodes
      (qRotCodes ((legsL.map fun g => g.2.2).map (whichLabRef false) ++
          (legsU.map fun g => g.2.2).map (whichLabRef true))
        ((legsL ++ legsU).map (qWhichLeg true))
        (qCopyCodes (fun a => qPrependAtom ((legsL.map fun g => g.2.2).map (whichLabRef false) ++
          (legsU.map fun g => g.2.2).map (whichLabRef true) ++
          bentLabs (((legsL ++ legsU).map fun g => g.2.2).map (whichLabRef true))) (qWhichAtom true a)) P))) ++
    qFlipCodes (qCopyCodes (qWhichAtom false) P)

/-- **The coded layers of the test of a prefix state**: the state and its reflection. -/
def qTestCodes (P : List (ℕ × (Fin nA × TagRefsL nC))) : List (ℕ × QCode nA nL nC) :=
  qCopyCodes id P ++ qFlipCodes (qCopyCodes id P)

/-- **The coded layers of the last comparison**: the copy reading the second tuple and the reflected copy reading the
first. -/
def qLastCmpCodes (P : List (ℕ × (Fin nA × TagRefsL nC))) : List (ℕ × QCode nA nL nC) :=
  qCopyCodes (qWhichAtom true) P ++ qFlipCodes (qCopyCodes (qWhichAtom false) P)

/-- **The coded layers of the last test**: the closed expression. -/
def qLastTestCodes (P : List (ℕ × (Fin nA × TagRefsL nC))) : List (ℕ × QCode nA nL nC) :=
  qCopyCodes id P

end Generic

/-! ## The tables and templates of the codes of the compiled expression -/

section Compiled

open Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters]

/-- The dual of a letter of the compiled expression. -/
def qDualLetter (a : Fin T.letters) : Fin T.letters :=
  open Classical in if h : ∃ x, ρ.letter x = a then ρ.letter (CompiledLetter.dualL h.choose) else a

/-- The dual of the letter of `x` is the letter of the dual of `x`. -/
theorem qDualLetter_letter (x : CompiledLetter N) : qDualLetter ρ (ρ.letter x) = ρ.letter (CompiledLetter.dualL x) := by
  have h : ∃ y, ρ.letter y = ρ.letter x := ⟨x, rfl⟩
  have hx : h.choose = x := ρ.letter_injective h.choose_spec
  unfold qDualLetter
  rw [dite_eq_left_of_eq_true (eq_true h), hx]

/-- **The words of a code**: the input and output words of a coupon with readers or of the cup of a letter, exchanged
for a reflected atom. -/
def qCodeWords (c : Bool × Fin ((withReaders T.signature).coupons + T.letters)) :
    List (Fin T.letters) × List (Fin T.letters) :=
  let w := Fin.addCases (motive := fun _ => List (Fin T.letters) × List (Fin T.letters))
    (fun k => ((withReaders T.signature).input k, (withReaders T.signature).output k))
    (fun a => ([], [qDualLetter ρ a, a])) c.2
  if c.1 then (w.2, w.1) else w

variable (s nb : Fin T.letters → ℕ)

/-- The number of input strands of a code. -/
def qCodeInW (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : ℕ :=
  strandLen s (qCodeWords ρ (o.1, o.2.1)).1

/-- The offsets of the output bits of a code on its output strands. -/
def qCodeOffs (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : List (List ℕ) :=
  perStrand nb s (qCodeWords ρ (o.1, o.2.1)).2 (bitIdx nb (qCodeWords ρ (o.1, o.2.1)).2)

/-- The number of output bits of a code. -/
def qCodeBits (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : ℕ :=
  LabelProp.wordBits nb (qCodeWords ρ (o.1, o.2.1)).2

/-- The common bound of the tables of the codes. -/
def qCodeBound : ℕ :=
  Finset.univ.sup fun c : Bool × Fin ((withReaders T.signature).coupons + T.letters) =>
    strandLen s (qCodeWords ρ c).1 + LabelProp.wordBits nb (qCodeWords ρ c).2 +
      (perStrand nb s (qCodeWords ρ c).2 (bitIdx nb (qCodeWords ρ c).2)).length

/-- The code tables are bounded. -/
theorem qCodeTables_bounded : TablesBounded (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) (qCodeBound ρ s nb) := by
  have hle : ∀ c : Bool × Fin ((withReaders T.signature).coupons + T.letters),
      strandLen s (qCodeWords ρ c).1 + LabelProp.wordBits nb (qCodeWords ρ c).2 +
        (perStrand nb s (qCodeWords ρ c).2 (bitIdx nb (qCodeWords ρ c).2)).length ≤ qCodeBound ρ s nb := fun c =>
    Finset.le_sup (f := fun c : Bool × Fin ((withReaders T.signature).coupons + T.letters) =>
      strandLen s (qCodeWords ρ c).1 + LabelProp.wordBits nb (qCodeWords ρ c).2 +
        (perStrand nb s (qCodeWords ρ c).2 (bitIdx nb (qCodeWords ρ c).2)).length) (Finset.mem_univ c)
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_, fun o l hl => ?_⟩
  · have := hle (o.1, o.2.1); unfold qCodeInW; omega
  · have := hle (o.1, o.2.1); unfold qCodeBits; omega
  · have := hle (o.1, o.2.1); unfold qCodeOffs; omega
  · obtain ⟨h1, h2⟩ := mem_perStrand nb s _ _ l hl
    refine ⟨by have := hle (o.1, o.2.1); omega, fun y hy => ?_⟩
    obtain ⟨b, rfl⟩ := h2 y hy
    exact bitIdx_lt nb _ b

variable {m R : ℕ} (qT : Bool × Fin ((withReaders T.signature).coupons + T.letters) → List (LocalEntry m R × Bool))

/-- **The flagged entries of a code**: the flagged local entries of its kind placed with its labelled atom. -/
def qAtomQC (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    List (RefEntryL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N) × Bool) :=
  (qT (o.1, o.2.1)).map fun tb => (placeEntryL o.2 tb.1, tb.2)

/-- **The Q template of coded layers of the compiled expression.** -/
def qTmpl (codes : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))) :
    QTemplateL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))) :=
  qTemplateOfCodes (qAtomQC qT) (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) codes

/-- The label reference of a missing position. -/
def qNoLab : LabRef (1 + 2 * N) := (false, (false, 0), ⟨0, by omega⟩, false)

/-- **The legs of a word** with the label references of its positions. -/
def qLegsOf (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N))) : List (QLeg T.letters (1 + 2 * N)) :=
  (w.map ρ.letter).mapIdx fun k a => (s a, a, ls.getD k qNoLab)

/-- **The coded layers of the comparison of a group**: of the prefix state before it on `L U R`, `U` the input of its
role. -/
def qStepCmpCodes (groups : List (Group N W)) (j : ℕ) :
    List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :=
  match groups[j]? with
  | some g => qCmpCodes (qPrefixSlots ρ s groups j)
      ((qLegsOf ρ s (prefixStateL ρ (stdConfig ρ.words) groups j).1
        (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take g.posOf)
      (((qLegsOf ρ s (prefixStateL ρ (stdConfig ρ.words) groups j).1
        (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take g.role.input.length)
  | none => []

/-- **The steps of the prefix witness of a Q record**: the comparison of every group, the test of the prefix through
it, the empty first comparison, the last comparison and the last test of all the groups. -/
def qStepsOf (groups : List (Group N W)) :
    List (QCapStepL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))) :=
  qCapSteps ρ groups (fun j => qTmpl ρ s nb qT (qStepCmpCodes ρ s groups j))
    (fun j => qTmpl ρ s nb qT (qTestCodes (qPrefixSlots ρ s groups (j + 1)))) (qTmpl ρ s nb qT [])
    (qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s groups groups.length)))
    (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length)))

end Compiled

end SymPlGH.Evaluation.Ordinary.TypedRecord
