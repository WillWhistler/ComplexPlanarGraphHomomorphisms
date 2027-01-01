module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayers
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplateProgram
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerSwapPrograms

/-!
# Programs printing the witness steps

Costed programs for the template constructions of the witness (`rotateT`, `compareT`, `testT`, the
layout `startBlocksT`/`capsT`, `witnessStepsT`). Folds whose step adds to the state at most a fixed
multiple of the entry and of a fixed part of the state have a quadratic envelope
(`additive_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open Strand

/-- Bits of a template with references. -/
abbrev rlBits (m R : ℕ) : BitEncoding (List (RefEntry m R)) := listBitEncoding (refEntryBits m R)

/-! ## An additive envelope -/

section Envelope

variable {C X E : Type} (cb : BitEncoding C) (xb : BitEncoding X) (eb : BitEncoding E)
  (step : (C × X) × E → C × X) (a : ℕ)

/-- The size of the entries plus their number. -/
def entriesWeight (consumed : List E) : ℕ := (consumed.map fun e => eb.size e + 1).sum

end Envelope

/-! ## Entry programs -/

section Entries

variable {m R : ℕ} [NeZero R] (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

abbrev WitnessPrograms.TB (m R : ℕ) := refEntryBits m R
open WitnessPrograms
abbrev WitnessPrograms.FB (R : ℕ) := prodBitEncoding boolBitEncoding
  (prodBitEncoding (prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)) (finBitEncoding R))

/-- Assemble an entry from its parts. -/
def mkEntry {X : Type} {xb : BitEncoding X} (kind : Program X (Fin 4) xb (finBitEncoding 4))
    (slot : Program X ℕ xb natBitEncoding) (letter : Program X (Fin m) xb (finBitEncoding m))
    (shift : Program X (ZMod 2) xb zBits) (tabbed : Program X Bool xb boolBitEncoding)
    (refs : Program X TagRefs xb (prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)))
    (κ : Program X (Fin R) xb (finBitEncoding R)) :
    Program X (RefEntry m R) xb (TB m R) :=
  (kind.fanout (slot.fanout (letter.fanout shift))).fanout (tabbed.fanout (refs.fanout κ))

/-- The entry constructor program assembles its components. -/
@[simp] theorem mkEntry_run {X : Type} {xb : BitEncoding X} (kind : Program X (Fin 4) xb (finBitEncoding 4))
    (slot : Program X ℕ xb natBitEncoding) (letter : Program X (Fin m) xb (finBitEncoding m))
    (shift : Program X (ZMod 2) xb zBits) (tabbed : Program X Bool xb boolBitEncoding)
    (refs : Program X TagRefs xb (prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)))
    (κ : Program X (Fin R) xb (finBitEncoding R)) (x : X) :
    (mkEntry kind slot letter shift tabbed refs κ).run x =
      ((kind.run x, slot.run x, letter.run x, shift.run x), (tabbed.run x, refs.run x, κ.run x)) := rfl

/-- The parts of an entry. -/
def eKind : Program (RefEntry m R) (Fin 4) (TB m R) (finBitEncoding 4) :=
  (projectFirst _ _).comp (projectFirst (moveCodeBits m) (FB R))
/-- The projection of a reference entry to its slot. -/
def eSlot : Program (RefEntry m R) ℕ (TB m R) natBitEncoding :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst (moveCodeBits m) (FB R)))
/-- The projection of a reference entry to its letter. -/
def eLetter : Program (RefEntry m R) (Fin m) (TB m R) (finBitEncoding m) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst (moveCodeBits m) (FB R))))
/-- The projection of a reference entry to its parity shift. -/
def eShift : Program (RefEntry m R) (ZMod 2) (TB m R) zBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst (moveCodeBits m) (FB R))))
/-- The projection of a reference entry to its table flag. -/
def eTab : Program (RefEntry m R) Bool (TB m R) boolBitEncoding :=
  (projectFirst _ _).comp (projectSecond (moveCodeBits m) (FB R))
/-- The projection of a reference entry to its tag references. -/
def eRefs : Program (RefEntry m R) TagRefs (TB m R) (prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond (moveCodeBits m) (FB R)))
/-- The projection of a reference entry to its `κ` index. -/
def eKappa : Program (RefEntry m R) (Fin R) (TB m R) (finBitEncoding R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond (moveCodeBits m) (FB R)))

/-- `shiftE`. -/
def shiftEProg : Program (ℕ × RefEntry m R) (RefEntry m R) (prodBitEncoding natBitEncoding (TB m R)) (TB m R) := by
  let k := projectFirst natBitEncoding (TB m R)
  let e := projectSecond natBitEncoding (TB m R)
  exact mkEntry (eKind.comp e) (add.comp (k.fanout (eSlot.comp e))) (eLetter.comp e) (eShift.comp e) (eTab.comp e)
    (eRefs.comp e) (eKappa.comp e)

/-- `mirrorE`. -/
def mirrorEProg : Program (RefEntry m R) (RefEntry m R) (TB m R) (TB m R) := by
  let eKind : Program (RefEntry m R) (Fin 4) (TB m R) (finBitEncoding 4) := eKind
  let eLetter : Program (RefEntry m R) (Fin m) (TB m R) (finBitEncoding m) := eLetter
  let eKappa : Program (RefEntry m R) (Fin R) (TB m R) (finBitEncoding R) := eKappa
  let kind := (ofFiniteDomain (finBitEncoding 4) (finBitEncoding 4)
    (fun k : Fin 4 => if k = 2 then (3 : Fin 4) else if k = 3 then (2 : Fin 4) else k)).comp eKind
  let letter := (ofFiniteDomain (prodBitEncoding (finBitEncoding 4) (finBitEncoding m)) (finBitEncoding m)
    (fun p : Fin 4 × Fin m => if p.1 = 1 then adjLetter p.2 else if p.1 = 2 ∨ p.1 = 3 then conjLetter p.2 else p.2)).comp
      (eKind.fanout eLetter)
  let κ := (ofFiniteDomain (prodBitEncoding (finBitEncoding 4) (finBitEncoding R)) (finBitEncoding R)
    (fun p : Fin 4 × Fin R => if p.1 = 1 then adjTab p.2 else if p.1 = 2 ∨ p.1 = 3 then conjTab p.2 else p.2)).comp
      (eKind.fanout eKappa)
  exact mkEntry kind eSlot letter eShift eTab eRefs κ

end Entries

/-! ## Template programs -/

section Templates

variable {m R : ℕ} [NeZero R] [NeZero m] (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m)
  (adjTab conjTab : Fin R → Fin R)

abbrev WitnessPrograms.TL (m R : ℕ) := listBitEncoding (refEntryBits m R)
open WitnessPrograms

/-- `S.map (shiftE k)`. -/
def shiftTProg : Program (ℕ × List (RefEntry m R)) (List (RefEntry m R))
    (prodBitEncoding natBitEncoding (TL m R)) (TL m R) := retainedWordRow shiftEProg

/-- `mirrorT`. -/
def mirrorTProg : Program (List (RefEntry m R)) (List (RefEntry m R)) (TL m R) (TL m R) :=
  (reverseFramedList (refEntryBits m R)).comp (mapFramedList (mirrorEProg adjLetter conjLetter adjTab conjTab))

/-- The references of an entry, all read from the tuple `b`. -/
def whichRefsProg (b : Bool) : Program (RefEntry m R) TagRefs (TB m R)
    (prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)) := by
  let rs := eRefs (m := m) (R := R)
  let r1 := (projectFirst _ _).comp rs
  let r2 := (projectFirst _ _).comp ((projectSecond _ _).comp rs)
  let r3 := (projectSecond _ _).comp ((projectSecond _ _).comp rs)
  let w := fun (r : Program (RefEntry m R) TagRef (TB m R) tagRefBits) =>
    (constant (TB m R) boolBitEncoding b).fanout ((projectSecond boolBitEncoding natBitEncoding).comp r)
  exact (w r1).fanout ((w r2).fanout (w r3))

/-- `whichE b` on a template. -/
def whichTProg (b : Bool) : Program (List (RefEntry m R)) (List (RefEntry m R)) (TL m R) (TL m R) :=
  mapFramedList (mkEntry eKind eSlot eLetter eShift eTab (whichRefsProg b) eKappa)

/-- An identity cup (`kind = 2`) or cap (`kind = 3`) at a slot. -/
def idEntryProg {X : Type} {xb : BitEncoding X} (kind : Fin 4) (slot : Program X ℕ xb natBitEncoding) :
    Program X (RefEntry m R) xb (refEntryBits m R) :=
  mkEntry (constant _ _ kind) slot (constant _ _ idLetter) (constant _ zBits 0) (constant _ _ false)
    (constant _ _ ((false, 0), (false, 0), (false, 0))) (constant _ _ 0)

/-- `0, 1, …, k - 1`, read off a list of length at least `k`. -/
def rangeProg : Program (ℕ × List (RefEntry m R)) (List ℕ) (prodBitEncoding natBitEncoding (TL m R)) natsBits :=
  (takeFramedList natBitEncoding).comp ((projectFirst _ _).fanout ((indicesProgram (refEntryBits m R)).comp
    ((appendFramedList (refEntryBits m R)).comp (((projectSecond natBitEncoding (TL m R))).fanout
      ((appendFramedList (refEntryBits m R)).comp ((projectSecond natBitEncoding (TL m R)).fanout
        ((consFramedList (refEntryBits m R)).comp ((idEntryProg idLetter 2 (constant _ _ 0)).fanout
          ((singletonFramedList (refEntryBits m R)).comp (idEntryProg idLetter 2 (constant _ _ 0)))))))))))

/-- `rotateT`, for a rotation by at most `2 |S| + 2`. -/
def rotateTProg : Program (ℕ × List (RefEntry m R)) (List (RefEntry m R))
    (prodBitEncoding natBitEncoding (TL m R)) (TL m R) := by
  let I := prodBitEncoding natBitEncoding (TL m R)
  let k := projectFirst natBitEncoding (TL m R)
  let rg := rangeProg (R := R) idLetter
  let cups := (mapFramedList (idEntryProg (R := R) (xb := natBitEncoding) idLetter 2 (Program.identity _))).comp rg
  let capC : Program (ℕ × ℕ) (RefEntry m R) (prodBitEncoding natBitEncoding natBitEncoding) (refEntryBits m R) :=
    idEntryProg (R := R) idLetter 3 (subtract.comp ((subtract.comp ((projectFirst _ _).fanout (constant _ natBitEncoding 1))).fanout
      (projectSecond _ _)))
  let caps := (retainedWordRow capC).comp (k.fanout rg)
  let sh : Program _ _ I (TL m R) := shiftTProg
  exact (appendFramedList (refEntryBits m R)).comp (((appendFramedList (refEntryBits m R)).comp (cups.fanout sh)).fanout caps)

/-- `testT`. -/
def testTProg : Program (List (RefEntry m R)) (List (RefEntry m R)) (TL m R) (TL m R) :=
  (appendFramedList (refEntryBits m R)).comp ((Program.identity _).fanout (mirrorTProg adjLetter conjLetter adjTab conjTab))

/-- `compareT`, for a pair of legs `i, i + 1` with `i ≤ 2 |S|`. -/
def compareTProg : Program (ℕ × List (RefEntry m R)) (List (RefEntry m R))
    (prodBitEncoding natBitEncoding (TL m R)) (TL m R) := by
  let I := prodBitEncoding natBitEncoding (TL m R)
  let i := projectFirst natBitEncoding (TL m R)
  let S := projectSecond natBitEncoding (TL m R)
  let Sz := (whichTProg (m := m) (R := R) false).comp S
  let Sw := (whichTProg (m := m) (R := R) true).comp S
  let i2 := add.comp (i.fanout (constant I natBitEncoding 2))
  let r1 := (rotateTProg idLetter).comp (i.fanout Sw)
  let r2 := (rotateTProg idLetter).comp (i2.fanout Sw)
  let p2 := (shiftTProg (m := m) (R := R)).comp (i.fanout r1)
  let p3 := (shiftTProg (m := m) (R := R)).comp (i2.fanout ((mirrorTProg adjLetter conjLetter adjTab conjTab).comp r2))
  let p4 := (mirrorTProg adjLetter conjLetter adjTab conjTab).comp Sz
  let app := fun (x y : Program _ (List (RefEntry m R)) I (TL m R)) => (appendFramedList (refEntryBits m R)).comp (x.fanout y)
  exact app (app (app Sz p2) p3) p4

end Templates

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
