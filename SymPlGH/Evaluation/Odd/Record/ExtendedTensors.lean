module

public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Evaluation.Odd.Record.DatumReading
public import SymPlGH.Evaluation.Odd.Record.CodeLegs

/-!
# The extended alphabet of a record datum with code legs

Lemmas 13.27 and 13.28 (on the free legs code COPY, symmetric exchanges and
counit are used), Theorem 15.22 (whole finite type of the collection), Lemma 15.19.

Beside the tensors of the record datum (`DatumTensors`), the numerical family of the record uses a
code letter `κ` of dimension `q`, whose basis vectors are opened points (copy indices, Lemma 13.19: the
slots of all sorts in one global numbering, the copy indices of the fused code of the frame),
with its copy and counit; the crossings of a leg past a leg and past a letter, read on the point basis
as the flip of the factors (Lemma 17.24 Routing: the code passages transport copy indices unchanged); the
root vector of the reading; the labelled resolution `R ⊗ R → (R ⊗ R) ⊗ κ^w` of the code legs
(`RecordCodeLegs`); and for every letter `a`, read by an action of a code `s` (`ActStates`,
Lemma 13.19), the action `D_s ⊗ Y_a → Y_a` of the points of `s` on the letter, with `D_s` the point line of
the code (its `ptsOf s` points), and the legged slot-image state
`I → R ⊗ (κ^{w_a} ⊗ D_s)`, the sum of the images `z_(i,x)` of the points against the point tuples of the
reader blocks and the point line. The point line runs from the state into the action and crosses
nothing. The readers are the diagrams of
the legged states, the actions and the product (ActionReaderDiagram.lean); the coproduct and the inverse
passages are adjoints of diagrams. These form one typed alphabet (`extAlphabet`), read in
`ℂ` through the complex embedding.

* `ExtFiniteType`: typed diagrams of the extended alphabet lie on finitely many projective
  rays between every two words;
* `extFiniteType_of_realization`: a typed realization in the local palette gives it at a
  cyclic presentation with finite raw type;
* `extFiniteType_of_bank`: so does a placement of the letters on typed words of the palette
  (`BankLetters`) in which every tensor is a bank member at the charts of its two words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.FramedCyclicPresentation (localPalette)

variable {L : ExactFieldPresentation}

/-- The letters of the extended alphabet: `none` the code letter (copy indices), `some none` the
reference, `some (some (.inl a))` the letter `a` of the datum, `some (some (.inr s))` the point line
of the code `s` (its points). -/
abbrev ExtLetter (n : ℕ) (C : Type) := Option (Option (Fin n ⊕ C))

namespace RecordCodeLegs

/-- **The opened actions of the readers** (Lemma 13.19, opened points): for every letter `a`, the code `srt a` of its
sort, the images `z a i x` of the points `x` (numbered in `Fin q`, below the number `ptsOf` of points of the code) at
the reader slots `i`, as vectors of the reference, and the reader projections `act a x` of the action of the points on
the letter. The reader at the slot `i` is
`∑ₓ R(z a i x) ⊗ act a x`, the sum over the points of `srt a`. -/
structure ActStates {R : RecordDatum L} {laws : R.Laws} {q : ℕ} (K : RecordCodeLegs R laws q) where
  srt : Fin R.letters → K.CodeSort
  z : ∀ a, Fin (R.readerCount a) → Fin q → R.Reg → L.K
  act : ∀ a, Fin q → Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K

variable {R : RecordDatum L} {laws : R.Laws} {q : ℕ} (K : RecordCodeLegs R laws q) (Z : K.ActStates)

/-- The dimensions of the extended letters. -/
def extDim (K : RecordCodeLegs R laws q) : ExtLetter R.letters K.CodeSort → ℕ
  | none => q
  | some none => R.rdim
  | some (some (.inl a)) => R.letterDim a
  | some (some (.inr s)) => K.ptsOf s

section Words

variable {C : Type}

/-- The code letter. -/
abbrev kappa : Word (ExtLetter R.letters C) := .letter none

/-- The reference letter. -/
abbrev eref : Word (ExtLetter R.letters C) := .letter (some none)

/-- The letter `a` of the datum. -/
abbrev elet (a : Fin R.letters) : Word (ExtLetter R.letters C) := .letter (some (some (.inl a)))

/-- The point line of the code `s`. -/
abbrev pline (s : C) : Word (ExtLetter R.letters C) := .letter (some (some (.inr s)))

/-- A word of the datum as a word of the extended alphabet. -/
def liftWord : Word (Option (Fin R.letters)) → Word (ExtLetter R.letters C)
  | .empty => .empty
  | .letter l => .letter (some (l.map Sum.inl))
  | .tensor X Y => .tensor (liftWord X) (liftWord Y)

/-- The word `κ^k` of `k` code letters. -/
def codeWord : ℕ → Word (ExtLetter R.letters C)
  | 0 => .empty
  | k + 1 => .tensor (.letter none) (codeWord k)

end Words

/-- The coordinates of a lifted word are those of the word. -/
def liftIndex : ∀ W : Word (Option (Fin R.letters)),
    Index K.extDim (liftWord W) ≃ Index R.tensors.dim W
  | .empty => Equiv.refl _
  | .letter none => Equiv.refl _
  | .letter (some _) => Equiv.refl _
  | .tensor X Y => Equiv.prodCongr (liftIndex X) (liftIndex Y)

/-- The coordinates of `κ^k` are the leg values. -/
def codeIndex : ∀ k : ℕ, Index K.extDim (codeWord (R := R) k) ≃ (Fin k → Fin q)
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun i => i.elim0 }
  | k + 1 => (Equiv.prodCongr (Equiv.refl _) (codeIndex k)).trans (Fin.consEquiv fun _ => Fin q)

/-- **The tensors of the extended alphabet.** -/
inductive ExtGen (K : RecordCodeLegs R laws q) :
    Word (ExtLetter R.letters K.CodeSort) → Word (ExtLetter R.letters K.CodeSort) → Type
  /-- A tensor of the record datum. -/
  | base {X Y : Word (Option (Fin R.letters))} (g : R.tensors.Gen X Y) : ExtGen K (liftWord X) (liftWord Y)
  /-- The root vector `h` of the reading. -/
  | root : ExtGen K .empty eref
  /-- The copy of the code letter. -/
  | copy : ExtGen K kappa (.tensor kappa kappa)
  /-- The counit of the code letter. -/
  | counit : ExtGen K kappa .empty
  /-- The crossing of a leg past a leg. -/
  | crossKK : ExtGen K (.tensor kappa kappa) (.tensor kappa kappa)
  /-- The crossing of a leg past a letter. -/
  | crossKY (a : Fin R.letters) : ExtGen K (.tensor kappa (elet a)) (.tensor (elet a) kappa)
  /-- The labelled resolution. -/
  | res : ExtGen K (.tensor eref eref) (.tensor (.tensor eref eref) (codeWord K.resWord.length))
  /-- The action of the points of the code `s` on a letter, read on the point line. -/
  | act (a : Fin R.letters) (s : K.CodeSort) : ExtGen K (.tensor (pline s) (elet a)) (elet a)
  /-- The legged slot-image state of a letter, with the point line of the code `s`. -/
  | slotsAct (a : Fin R.letters) (s : K.CodeSort) :
      ExtGen K .empty (.tensor eref (.tensor (codeWord (K.rdWord a).length) (pline s)))

/-- The reading of the extended tensors in `ℂ`. -/
def extRead : ∀ {X Y : Word (ExtLetter R.letters K.CodeSort)}, ExtGen K X Y → Mat K.extDim X Y
  | _, _, .base (X := X) (Y := Y) g =>
      (R.tensorReading.read g).submatrix (K.liftIndex Y) (K.liftIndex X)
  | _, _, .root => fun i _ => L.complexEmbedding (R.root i)
  | _, _, .copy => fun p i => if p.1 = i ∧ p.2 = i then 1 else 0
  | _, _, .counit => fun _ _ => 1
  | _, _, .crossKK => fun p i => if p.1 = i.2 ∧ p.2 = i.1 then 1 else 0
  | _, _, .crossKY _ => fun p i => if p.1 = i.2 ∧ p.2 = i.1 then 1 else 0
  | _, _, .res => fun p i => L.complexEmbedding (K.res (K.codeIndex K.resWord.length p.2) p.1 i)
  | _, _, .act a s => fun y' p =>
      L.complexEmbedding (Z.act a (Fin.castLE (K.ptsOf_le s) (show Fin (K.ptsOf s) from p.1)) y' p.2)
  | _, _, .slotsAct a s => fun p _ => ∑ j, if K.codeIndex (K.rdWord a).length p.2.1 = K.rdBlock a j then
      L.complexEmbedding (Z.z a j (Fin.castLE (K.ptsOf_le s) (show Fin (K.ptsOf s) from p.2.2)) p.1)
    else 0

variable {q' period : ℕ} {P : Presentation q' q'} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}

end RecordCodeLegs

end SymPlGH.Evaluation.Odd.Record
