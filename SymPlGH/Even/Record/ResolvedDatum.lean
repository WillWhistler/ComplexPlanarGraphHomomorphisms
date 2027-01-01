module

public import SymPlGH.Evaluation.Frames.ResolvedFrame
public import SymPlGH.Evaluation.Odd.Record.ComplexReaders

/-!
# The record datum on a resolved frame

Section 13 (the reference `K`, its passages through the letters, the slot permutations and the
resolution `π_g`), Section 15 (the readers), Section 15 (the root and the reading),
Section 15 (the letters), Section 15 (cups and caps).

The record datum (`ComplexRecordData`) on a resolved frame `Fr` with passages `Lt` through given letters: the
reference, the slot action and the passages are those of the frame, the readers, coupons, cups, caps, root and reading
are given (`ResolvedRecordInputs`). The laws of the datum split as in Section 13:

* `FrameAlgebraLaws`, `ReaderLaws`, `EvenTableLaws`: the laws of the frame algebra, of the readers, and of the cups,
  caps, root and reading of a record datum;
* `ResolvedFrame.frameAlgebraLaws`: a datum whose product and unit are those of a resolved frame has the laws of the
  frame algebra;
* `resolvedReferenceLaws`: the datum on a resolved frame has the laws of its reference and its passages;
* `resolvedData_laws`: the datum on a resolved frame has all its laws when its readers and its table have theirs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

/-- **The laws of the frame algebra** of a record datum: associativity, units, special, Frobenius
Section 13. -/
structure FrameAlgebraLaws (C : ComplexRecordData) : Prop where
  mul_assoc : ∀ i a b c, ∑ t, C.mul i (t, c) * C.mul t (a, b) = ∑ t, C.mul i (a, t) * C.mul t (b, c)
  unit_mul : ∀ i b, ∑ a, C.unit a * C.mul i (a, b) = if i = b then 1 else 0
  mul_unit : ∀ i a, ∑ b, C.unit b * C.mul i (a, b) = if i = a then 1 else 0
  special : C.mul * C.comul = 1
  frobenius : ∀ i j a b, ∑ t, C.mul i (a, t) * C.comul (t, j) b =
    ∑ t, C.comul (i, j) t * C.mul t (a, b)

/-- **The reader laws** of a record datum Lemmas 13.19 and 15.17. -/
structure ReaderLaws (C : ComplexRecordData) : Prop where
  reader_left : ∀ a i p a₀ b₀ y, ∑ t, C.reader a i p (t, y) * C.mul t (a₀, b₀) =
    ∑ s, ∑ y₁, C.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * C.reader a i (s, y₁) (b₀, y)
  reader_right : ∀ a i, C.reader a i * C.rightAct a = C.rightAct a * (C.reader a i ⊗ₖ 1)
  reader_herm : ∀ a i, (C.reader a i)ᴴ = C.reader a i
  reader_orth : ∀ a i j, C.reader a i * C.reader a j = if i = j then C.reader a i else 0
  reader_sum : ∀ a, ∑ i, C.reader a i = 1
  reader_slotAction : ∀ a i (g : SlotPerm C.slots),
    (C.slotAction g ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)) * C.reader a i =
      C.reader a (g (C.letterSort a) i) *
        (C.slotAction g ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ))

/-- **The laws of the cups, caps, root and reading** of a record datum (Section 15). -/
structure EvenTableLaws (C : ComplexRecordData) : Prop where
  cup_natural : ∀ a (p : Fin C.rdim × Unit) (q : WordIdx C.letterDim [a, C.dual a] × Fin C.rdim),
    ∑ x, wordC C.passage [a, C.dual a] q (p.1, x) * C.cup a x p.2 =
      ∑ y, C.cup a q.1 y * wordC C.passage [] (y, q.2) p
  cap_natural : ∀ a (p : Fin C.rdim × WordIdx C.letterDim [C.dual a, a]) (q : Unit × Fin C.rdim),
    ∑ x, wordC C.passage [] q (p.1, x) * C.cap a x p.2 =
      ∑ y, C.cap a q.1 y * wordC C.passage [C.dual a, a] (y, q.2) p
  root_central : C.IsCentral C.root
  root_idem : C.prod C.root C.root = C.root
  reading_mul : ∀ z z', C.IsCentral z → C.IsCentral z' →
    ∑ i, C.reading i * C.prod z z' i = (∑ i, C.reading i * z i) * (∑ i, C.reading i * z' i)
  reading_unit : ∑ i, C.reading i * C.unit i = 1
  reading_star : ∀ z, C.IsCentral z →
    ∑ i, C.reading i * C.star z i = starRingEnd ℂ (∑ i, C.reading i * z i)
  reading_root : ∑ i, C.reading i * C.root i = 1

/-- **The data of a record datum on a resolved frame besides the frame and the passages** (for
Lemma 15.17): the sort of each letter, its readers at the slots of its sort, the coupons with their words, the cups
and caps of the letters with their duals, the root and the reading. -/
structure ResolvedRecordInputs {σ : Type} [Fintype σ] [DecidableEq σ] (slots : σ → ℕ) (k letters : ℕ)
    (dim : Fin letters → ℕ) (dual : Fin letters → Fin letters) where
  letterSort : Fin letters → σ
  reader : (a : Fin letters) → Fin (slots (letterSort a)) →
    Matrix (Fin k × Fin (dim a)) (Fin k × Fin (dim a)) ℂ
  coupons : ℕ
  couponIn : Fin coupons → List (Fin letters)
  couponOut : Fin coupons → List (Fin letters)
  coupon : (c : Fin coupons) → Matrix (WordIdx dim (couponOut c)) (WordIdx dim (couponIn c)) ℂ
  cup : (a : Fin letters) → Matrix (WordIdx dim [a, dual a]) (WordIdx dim []) ℂ
  cap : (a : Fin letters) → Matrix (WordIdx dim []) (WordIdx dim [dual a, a]) ℂ
  root : Fin k → ℂ
  reading : Fin k → ℂ

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k letters : ℕ} {dim : Fin letters → ℕ}
  {dual : Fin letters → Fin letters}

/-- **The record datum on a resolved frame** (for Lemma 15.17): the reference, the slot action and the passages of the
frame, and the given readers, coupons, cups, caps, root and reading. -/
def resolvedData (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr letters dim)
    (I : ResolvedRecordInputs slots k letters dim dual) : ComplexRecordData where
  sorts := σ
  slots := slots
  rdim := k
  mul := Fr.mul
  unit := Fr.unit
  slotAction := Fr.α
  letters := letters
  letterDim := dim
  dual := dual
  letterSort := I.letterSort
  passage := Lt.pass
  reader := I.reader
  coupons := I.coupons
  couponIn := I.couponIn
  couponOut := I.couponOut
  coupon := I.coupon
  cup := I.cup
  cap := I.cap
  root := I.root
  reading := I.reading

variable (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr letters dim)
  (I : ResolvedRecordInputs slots k letters dim dual)

/-- **The reference and passage laws of the datum on a resolved frame** (Section 13). -/
theorem resolvedReferenceLaws : (resolvedData Fr Lt I).ReferenceLaws where
  mul_assoc := Fr.mul_assoc
  unit_mul := Fr.unit_mul
  mul_unit := Fr.mul_unit
  special := Fr.special
  frobenius := Fr.frobenius
  slotAction_mul_hom := Fr.α_mul_hom
  passage_unitary_left := Lt.unitary_left
  passage_unitary_right := Lt.unitary_right
  passage_mul := Lt.pass_mul
  passage_unit := Lt.pass_unit
  passage_slotAction := Lt.pass_slotAction

/-- **The laws of the datum on a resolved frame** (Sections 13 and 15): the reference, slot and passage
laws from the frame, the reader and table laws as stated. -/
theorem resolvedData_laws (readers : ReaderLaws (resolvedData Fr Lt I))
    (table : EvenTableLaws (resolvedData Fr Lt I)) : (resolvedData Fr Lt I).Laws where
  mul_assoc := Fr.mul_assoc
  unit_mul := Fr.unit_mul
  mul_unit := Fr.mul_unit
  special := Fr.special
  frobenius := Fr.frobenius
  slotAction_one := Fr.α_one
  slotAction_mul := Fr.α_mul
  slotAction_unitary := Fr.α_unitary
  slotAction_mul_hom := Fr.α_mul_hom
  slotAction_unit := Fr.α_unit
  pi_orth := Fr.pi_orth
  pi_complete := Fr.pi_complete
  passage_unitary_left := Lt.unitary_left
  passage_unitary_right := Lt.unitary_right
  passage_mul := Lt.pass_mul
  passage_unit := Lt.pass_unit
  passage_slotAction := Lt.pass_slotAction
  reader_left := readers.reader_left
  reader_right := readers.reader_right
  reader_herm := readers.reader_herm
  reader_orth := readers.reader_orth
  reader_sum := readers.reader_sum
  reader_slotAction := readers.reader_slotAction
  cup_natural := table.cup_natural
  cap_natural := table.cap_natural
  root_central := table.root_central
  root_idem := table.root_idem
  reading_mul := table.reading_mul
  reading_unit := table.reading_unit
  reading_star := table.reading_star
  reading_root := table.reading_root

end SymPlGH.Even.Record
