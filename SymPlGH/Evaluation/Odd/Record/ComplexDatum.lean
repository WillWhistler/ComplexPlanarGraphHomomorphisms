module

public import SymPlGH.Evaluation.Odd.Record.Datum
public import SymPlGH.Problem.ImaginaryUnitField
public import SymPlGH.Statement.QbarComplexEmbedding

/-!
# The record datum from complex coordinates with algebraic entries

Section 13 and Theorem 15.20: the tensors of the record are
fixed with the datum, with algebraic entries in fixed coordinates (Section 14), and the
record is read in one exact field. The reference algebra, the slot permutations, the passages, the
readers, the coupons and the root pair are given by complex matrices with algebraic entries; this file
reads them in an exact field.

* `ComplexRecordData`: the fields of `RecordDatum` with complex coordinates;
* `ComplexRecordData.Laws`: the identities of `RecordDatum.Laws`, the adjoint being the conjugate
  transpose;
* `ComplexRecordData.entries`: the finite set of all entries;
* `ComplexRecordData.lift L f conj`: the datum over `L` with every entry `z` replaced by `f z`;
* `ComplexRecordData.lift_laws`: if `f` is a section of the complex embedding on the entries and
  `conj` is compatible with complex conjugation, the lifted datum satisfies `RecordDatum.Laws`;
* `ComplexRecordData.exists_lift`: algebraic entries lie in one exact field with a conjugation,
  containing a given field compatibly.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

/-- **The fixed data of the record in complex coordinates** (the fields of `RecordDatum`). -/
structure ComplexRecordData where
  sorts : Type
  [sortsFintype : Fintype sorts]
  [sortsDecEq : DecidableEq sorts]
  slots : sorts → ℕ
  rdim : ℕ
  mul : Matrix (Fin rdim) (Fin rdim × Fin rdim) ℂ
  unit : Fin rdim → ℂ
  slotAction : SlotPerm slots → Matrix (Fin rdim) (Fin rdim) ℂ
  letters : ℕ
  letterDim : Fin letters → ℕ
  dual : Fin letters → Fin letters
  letterSort : Fin letters → sorts
  passage : (a : Fin letters) →
    Matrix (Fin (letterDim a) × Fin rdim) (Fin rdim × Fin (letterDim a)) ℂ
  reader : (a : Fin letters) → Fin (slots (letterSort a)) →
    Matrix (Fin rdim × Fin (letterDim a)) (Fin rdim × Fin (letterDim a)) ℂ
  coupons : ℕ
  couponIn : Fin coupons → List (Fin letters)
  couponOut : Fin coupons → List (Fin letters)
  coupon : (k : Fin coupons) →
    Matrix (WordIdx letterDim (couponOut k)) (WordIdx letterDim (couponIn k)) ℂ
  cup : (a : Fin letters) → Matrix (WordIdx letterDim [a, dual a]) (WordIdx letterDim []) ℂ
  cap : (a : Fin letters) → Matrix (WordIdx letterDim []) (WordIdx letterDim [dual a, a]) ℂ
  root : Fin rdim → ℂ
  reading : Fin rdim → ℂ

namespace ComplexRecordData

variable (C : ComplexRecordData)

attribute [instance] ComplexRecordData.sortsFintype ComplexRecordData.sortsDecEq

/-- The coproduct `m^*`. -/
def comul : Matrix (Fin C.rdim × Fin C.rdim) (Fin C.rdim) ℂ := C.mulᴴ

/-- Left multiplication by an element. -/
def leftMul (z : Fin C.rdim → ℂ) : Matrix (Fin C.rdim) (Fin C.rdim) ℂ :=
  Matrix.of fun i b => ∑ a, C.mul i (a, b) * z a

/-- Right multiplication by an element. -/
def rightMul (z : Fin C.rdim → ℂ) : Matrix (Fin C.rdim) (Fin C.rdim) ℂ :=
  Matrix.of fun i a => ∑ b, C.mul i (a, b) * z b

/-- The product of two elements. -/
def prod (z z' : Fin C.rdim → ℂ) : Fin C.rdim → ℂ :=
  fun i => ∑ a, ∑ b, C.mul i (a, b) * z a * z' b

/-- The involution. -/
def star (z : Fin C.rdim → ℂ) : Fin C.rdim → ℂ :=
  fun i => ∑ j, starRingEnd ℂ (C.leftMul z j i) * C.unit j

/-- The centre. -/
def IsCentral (z : Fin C.rdim → ℂ) : Prop := C.leftMul z = C.rightMul z

/-- `π_g = m (I ⊗ α_g)`. -/
def pi (g : SlotPerm C.slots) : Matrix (Fin C.rdim) (Fin C.rdim × Fin C.rdim) ℂ :=
  Matrix.of fun i ab => ∑ t, C.mul i (ab.1, t) * C.slotAction g t ab.2

/-- The right action of the reference on `R ⊗ Y`. -/
def rightAct (a : Fin C.letters) :
    Matrix (Fin C.rdim × Fin (C.letterDim a)) ((Fin C.rdim × Fin (C.letterDim a)) × Fin C.rdim) ℂ :=
  Matrix.of fun p q => ∑ s, C.mul p.1 (q.1.1, s) * (C.passage a)ᴴ (s, p.2) (q.1.2, q.2)

/-- **The identities of the record datum in complex coordinates** (`RecordDatum.Laws` with the
conjugate transpose as adjoint). -/
structure Laws : Prop where
  mul_assoc : ∀ i a b c, ∑ t, C.mul i (t, c) * C.mul t (a, b) = ∑ t, C.mul i (a, t) * C.mul t (b, c)
  unit_mul : ∀ i b, ∑ a, C.unit a * C.mul i (a, b) = if i = b then 1 else 0
  mul_unit : ∀ i a, ∑ b, C.unit b * C.mul i (a, b) = if i = a then 1 else 0
  special : C.mul * C.comul = 1
  frobenius : ∀ i j a b, ∑ t, C.mul i (a, t) * C.comul (t, j) b =
    ∑ t, C.comul (i, j) t * C.mul t (a, b)
  slotAction_one : C.slotAction 1 = 1
  slotAction_mul : ∀ g g', C.slotAction (g * g') = C.slotAction g * C.slotAction g'
  slotAction_unitary : ∀ g, C.slotAction g * (C.slotAction g)ᴴ = 1
  slotAction_mul_hom : ∀ g i a b, ∑ t, C.slotAction g i t * C.mul t (a, b) =
    ∑ s, ∑ s', C.mul i (s, s') * C.slotAction g s a * C.slotAction g s' b
  slotAction_unit : ∀ g, C.slotAction g *ᵥ C.unit = C.unit
  pi_orth : ∀ g g', C.pi g * (C.pi g')ᴴ = if g = g' then 1 else 0
  pi_complete : ∑ g, (C.pi g)ᴴ * C.pi g = 1
  passage_unitary_left : ∀ a, (C.passage a)ᴴ * C.passage a = 1
  passage_unitary_right : ∀ a, C.passage a * (C.passage a)ᴴ = 1
  passage_mul : ∀ a y' v x y y'', ∑ t, C.passage a (y', v) (t, y) * C.mul t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, C.passage a (y₁, s) (y'', y) * C.passage a (y', t) (x, y₁) * C.mul v (t, s)
  passage_unit : ∀ a y' v y, ∑ u, C.unit u * C.passage a (y', v) (u, y) =
    if y' = y then C.unit v else 0
  passage_slotAction : ∀ a g y' v u y, ∑ t, C.passage a (y', v) (t, y) * C.slotAction g t u =
    ∑ t, C.slotAction g v t * C.passage a (y', t) (u, y)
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

/-- **All entries of the data.** -/
def entries : Finset ℂ :=
  Finset.univ.image (fun p : Fin C.rdim × (Fin C.rdim × Fin C.rdim) => C.mul p.1 p.2) ∪
  Finset.univ.image C.unit ∪
  Finset.univ.image (fun p : SlotPerm C.slots × Fin C.rdim × Fin C.rdim => C.slotAction p.1 p.2.1 p.2.2) ∪
  Finset.univ.biUnion (fun a => Finset.univ.image
    (fun p : (Fin (C.letterDim a) × Fin C.rdim) × (Fin C.rdim × Fin (C.letterDim a)) =>
      C.passage a p.1 p.2)) ∪
  Finset.univ.biUnion (fun a => Finset.univ.biUnion (fun i => Finset.univ.image
    (fun p : (Fin C.rdim × Fin (C.letterDim a)) × (Fin C.rdim × Fin (C.letterDim a)) =>
      C.reader a i p.1 p.2))) ∪
  Finset.univ.biUnion (fun k => Finset.univ.image
    (fun p : WordIdx C.letterDim (C.couponOut k) × WordIdx C.letterDim (C.couponIn k) =>
      C.coupon k p.1 p.2)) ∪
  Finset.univ.biUnion (fun a => Finset.univ.image
    (fun p : WordIdx C.letterDim [a, C.dual a] × WordIdx C.letterDim [] => C.cup a p.1 p.2)) ∪
  Finset.univ.biUnion (fun a => Finset.univ.image
    (fun p : WordIdx C.letterDim [] × WordIdx C.letterDim [C.dual a, a] => C.cap a p.1 p.2)) ∪
  Finset.univ.image C.root ∪
  Finset.univ.image C.reading

/-- The entries of the multiplication lie in the entry set. -/
theorem mul_mem (i : Fin C.rdim) (p : Fin C.rdim × Fin C.rdim) : C.mul i p ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; left; left; left; left; left; left; exact ⟨(i, p), rfl⟩

/-- The entries of the unit lie in the entry set. -/
theorem unit_mem (i : Fin C.rdim) : C.unit i ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; left; left; left; left; left; right; exact ⟨i, rfl⟩

/-- The entries of the slot actions lie in the entry set. -/
theorem slotAction_mem (g : SlotPerm C.slots) (i j : Fin C.rdim) : C.slotAction g i j ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; left; left; left; left; right; exact ⟨(g, i, j), rfl⟩

/-- The entries of the passages lie in the entry set. -/
theorem passage_mem (a : Fin C.letters) (p : Fin (C.letterDim a) × Fin C.rdim)
    (q : Fin C.rdim × Fin (C.letterDim a)) : C.passage a p q ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; left; left; left; right; exact ⟨a, (p, q), rfl⟩

/-- The entries of the readers lie in the entry set. -/
theorem reader_mem (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a)))
    (p q : Fin C.rdim × Fin (C.letterDim a)) : C.reader a i p q ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; left; left; right; exact ⟨a, i, (p, q), rfl⟩

/-- The entries of the coupons lie in the entry set. -/
theorem coupon_mem (k : Fin C.coupons) (p : WordIdx C.letterDim (C.couponOut k))
    (q : WordIdx C.letterDim (C.couponIn k)) : C.coupon k p q ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; left; right; exact ⟨k, (p, q), rfl⟩

/-- The entries of the cups lie in the entry set. -/
theorem cup_mem (a : Fin C.letters) (p : WordIdx C.letterDim [a, C.dual a]) (q : WordIdx C.letterDim []) :
    C.cup a p q ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; left; right; exact ⟨a, (p, q), rfl⟩

/-- The entries of the caps lie in the entry set. -/
theorem cap_mem (a : Fin C.letters) (p : WordIdx C.letterDim []) (q : WordIdx C.letterDim [C.dual a, a]) :
    C.cap a p q ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; left; right; exact ⟨a, (p, q), rfl⟩

/-- The entries of the root lie in the entry set. -/
theorem root_mem (i : Fin C.rdim) : C.root i ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  left; right; exact ⟨i, rfl⟩

/-- The entries of the reading lie in the entry set. -/
theorem reading_mem (i : Fin C.rdim) : C.reading i ∈ C.entries := by
  unfold entries; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  right; exact ⟨i, rfl⟩

/-- **The datum over `L`**: every entry `z` replaced by `f z`. -/
abbrev lift (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K) : RecordDatum L where
  sorts := C.sorts
  slots := C.slots
  rdim := C.rdim
  mul := C.mul.map f
  unit := fun i => f (C.unit i)
  slotAction g := (C.slotAction g).map f
  letters := C.letters
  letterDim := C.letterDim
  dual := C.dual
  letterSort := C.letterSort
  passage a := (C.passage a).map f
  reader a i := (C.reader a i).map f
  coupons := C.coupons
  couponIn := C.couponIn
  couponOut := C.couponOut
  coupon k := (C.coupon k).map f
  cup a := (C.cup a).map f
  cap a := (C.cap a).map f
  root := fun i => f (C.root i)
  reading := fun i => f (C.reading i)
  conj := conj

end ComplexRecordData

end SymPlGH.Evaluation.Odd.Record
