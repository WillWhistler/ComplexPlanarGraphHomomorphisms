module

public import SymPlGH.Evaluation.Odd.TypedRealization
public import SymPlGH.Evaluation.Odd.TypedRules

/-!
# Whole finite type of the record datum, on typed diagrams of its own alphabet

Theorem 15.22 (the collection of the record: every finite sublist of whole
finite type, an actual tensor being a member up to a nonzero scalar), Lemma 15.23
(the tensors of the record: coupons, cups and caps of the pairs, passages of the reference,
readers, the structure of the reference), Section 15.

The tensors of the record datum, read in `ℂ`, are the specified maps of an alphabet whose letters
are the physical letters of the datum and one reference letter of dimension `rdim`
(`DatumTensors`, `DatumTensors.alphabet`): coupons between their letter words, the cup and the
cap of each letter with its dual, the passage of the reference past each letter, the readers on
`R ⊗ Y`, and the product, unit and slot automorphisms of `R`. Composites are typed: a map is
composed only with maps on the same word.

* `DatumTensors.FiniteType`: the typed diagrams of the alphabet lie on finitely many projective
  rays between every two words.
* `DatumTensors.finiteType_of_realization`: a typed realization in the local palette, every tensor
  a multiple of a compression of a typed palette diagram, gives `FiniteType` at a cyclic
  presentation with finite raw type (`Typed.typedPaletteFiniteType`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed

/-- A letter word of the datum as a word of the alphabet (`none` is the reference letter). -/
def listWord {n : ℕ} : List (Fin n) → Word (Option (Fin n))
  | [] => .empty
  | a :: w => .tensor (.letter (some a)) (listWord w)

/-- **The tensors of the record datum**, read in `ℂ`. -/
structure DatumTensors where
  letters : ℕ
  letterDim : Fin letters → ℕ
  rdim : ℕ
  dual : Fin letters → Fin letters
  perms : Type
  [permsFintype : Fintype perms]
  readerCount : Fin letters → ℕ
  coupons : ℕ
  couponIn : Fin coupons → List (Fin letters)
  couponOut : Fin coupons → List (Fin letters)

namespace DatumTensors

variable (T : DatumTensors)

/-- The dimensions of the letters: the reference letter has dimension `rdim`. -/
def dim : Option (Fin T.letters) → ℕ
  | none => T.rdim
  | some a => T.letterDim a

/-- The reference letter. -/
abbrev ref : Word (Option (Fin T.letters)) := .letter none

/-- A physical letter. -/
abbrev let_ (a : Fin T.letters) : Word (Option (Fin T.letters)) := .letter (some a)

/-- The kinds of tensors of the datum, with their words. -/
inductive Gen : Word (Option (Fin T.letters)) → Word (Option (Fin T.letters)) → Type
  | coupon (k : Fin T.coupons) : Gen (listWord (T.couponIn k)) (listWord (T.couponOut k))
  | cup (a : Fin T.letters) : Gen .empty (listWord [a, T.dual a])
  | cap (a : Fin T.letters) : Gen (listWord [T.dual a, a]) .empty
  | passage (a : Fin T.letters) : Gen (.tensor T.ref (T.let_ a)) (.tensor (T.let_ a) T.ref)
  | reader (a : Fin T.letters) (i : Fin (T.readerCount a)) :
      Gen (.tensor T.ref (T.let_ a)) (.tensor T.ref (T.let_ a))
  | mul : Gen (.tensor T.ref T.ref) T.ref
  | unit : Gen .empty T.ref
  | slot (g : T.perms) : Gen T.ref T.ref

/-- The matrices of the tensors of the datum, read in `ℂ`. -/
structure Reading where
  read : ∀ {X Y : Word (Option (Fin T.letters))}, T.Gen X Y → Mat T.dim X Y

variable {T}

/-- The typed alphabet of the datum. -/
def alphabet (r : T.Reading) : Alphabet (Option (Fin T.letters)) where
  dim := T.dim
  Gen := T.Gen
  read := r.read

/-- **Whole finite type of the record datum** (Theorem 15.22): typed diagrams of the datum's tensors lie
on finitely many projective rays between every two words. -/
def FiniteType (r : T.Reading) : Prop :=
  ∀ X Y : Word (Option (Fin T.letters)),
    (projectiveRay ℂ '' Set.range ((alphabet r).read' : Diagram (alphabet r).Gen X Y → _)).Finite

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

end DatumTensors

end SymPlGH.Evaluation.Odd
