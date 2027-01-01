module

public import SymPlGH.Evaluation.Frames.CompressedPassageProduct
public import SymPlGH.Evaluation.Odd.Record.LetterCompression
public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLift

/-!
# The even record datum in complex coordinates

Sections 14, 13 and 15 (pieces of letters by isometries).

The even record datum is read on:

* the code family `F` of the record frame (`BankFactors.codeFamily`), its frame on the slots `sort`,
  and orthonormal coordinates `ι` of the regular range, with the compressed product `compMulOf`,
  the unit `ιᴴ η` and the slot action `α` (Section 13);
* a family of pieces of letters (`EvenLetterFamily`): each piece is the range of an isometry `V_x`
  into an old letter `Y_x` passed by the codes (a carrier of `F`), whose projection commutes with
  every code block (the reader is natural for the family, Lemma 13.23);
* the coupons, cups and caps of the pieces, the readers, the root and the reading.

The passage of the reference through a piece is the cable of the code passages through its letter,
compressed to the regular range and to the piece (`evenComplexData_passage`). Its four laws
(`passage_unitary_left`, `passage_unitary_right`, `passage_unit`, `passage_mul`) are proved from the
carrier, the regular range and the cut (`EvenLetterFamily.passage_unitary`,
`EvenLetterFamily.passage_unit`, `EvenLetterFamily.passage_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **Pieces of letters passed by the code family** (for Lemma 13.23): each piece is the
range of an isometry into an old letter carried by the family, whose projection commutes with every
code block of the letter. -/
structure EvenLetterFamily where
  /-- The number of pieces. -/
  letters : ℕ
  /-- The dimension of the old letter of each piece. -/
  oldDim : Fin letters → ℕ
  /-- The passages of the codes through the old letter. -/
  carrier : ∀ x, F.Carrier (Fin (oldDim x))
  /-- The dimension of each piece. -/
  dim : Fin letters → ℕ
  /-- The isometry of the piece into its old letter. -/
  embed : ∀ x, Matrix (Fin (oldDim x)) (Fin (dim x)) ℂ
  iso : ∀ x, (embed x)ᴴ * embed x = 1
  /-- The projection of the piece commutes with every code block (the reader is natural for the
  family). -/
  cut_commute : ∀ x s a b, passageBlock ((carrier x).pass s) a b * (embed x * (embed x)ᴴ) =
    (embed x * (embed x)ᴴ) * passageBlock ((carrier x).pass s) a b
  /-- The dual piece. -/
  dual : Fin letters → Fin letters

namespace EvenLetterFamily

variable {F} (Λ : EvenLetterFamily F) {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)

/-- **The passage of the reference through a piece**: the cable of the code passages through its
letter, compressed to the regular range and to the piece. -/
def passage (x : Fin Λ.letters) : Matrix (Fin (Λ.dim x) × Fin k) (Fin k × Fin (Λ.dim x)) ℂ :=
  letterCompress (F.compPass (Λ.carrier x) sort ι) (Λ.embed x)

/-- The cable blocks commute with the projection of the embedding. -/
theorem cableBlocks_commute (x : Fin Λ.letters) :
    ∀ (a c : F.Tup sort), cableBlocks (fun i => (Λ.carrier x).pass (sort i)) a c *
      (Λ.embed x * (Λ.embed x)ᴴ) = (Λ.embed x * (Λ.embed x)ᴴ) *
        cableBlocks (fun i => (Λ.carrier x).pass (sort i)) a c := by
  intro a c
  have h : Commute (Λ.embed x * (Λ.embed x)ᴴ)
      (List.ofFn fun i => passageBlock ((Λ.carrier x).pass (sort i)) (a i) (c i)).prod := by
    apply Commute.list_prod_right
    intro M hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact (Λ.cut_commute x (sort i) (a i) (c i)).symm
  exact h.eq.symm

/-- The projection of the piece commutes with the cable through its letter. -/
theorem cablePass_commute (x : Fin Λ.letters) :
    F.framePassage (Λ.carrier x) sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (Λ.embed x * (Λ.embed x)ᴴ)) =
      ((Λ.embed x * (Λ.embed x)ᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * F.framePassage (Λ.carrier x) sort := by
  ext ⟨y, a⟩ ⟨c, y₂⟩
  have h := congrFun₂ (Λ.cableBlocks_commute sort x a c) y y₂
  simp only [Matrix.mul_apply] at h
  simpa [CodeFamily.framePassage, cablePass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h

/-- The projection of the piece commutes with the compressed passage through its letter. -/
theorem compPass_commute (x : Fin Λ.letters) :
    F.compPass (Λ.carrier x) sort ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (Λ.embed x * (Λ.embed x)ᴴ)) =
      ((Λ.embed x * (Λ.embed x)ᴴ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass (Λ.carrier x) sort ι := by
  set Θ := Λ.embed x * (Λ.embed x)ᴴ
  have hB : (ι ⊗ₖ (1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Θ) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Θ) * (ι ⊗ₖ (1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hA : ((1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ) ⊗ₖ ιᴴ) * (Θ ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) =
      (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ) ⊗ₖ ιᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  simp only [CodeFamily.compPass, Matrix.mul_assoc]
  rw [hB, ← Matrix.mul_assoc (F.framePassage (Λ.carrier x) sort), Λ.cablePass_commute sort x]
  simp only [← Matrix.mul_assoc]
  rw [hA]

variable {sort ι}

/-- **The passage through a piece is unitary** (Lemma 13.19), when the regular range commutes with
the cable (Lemma 13.28). -/
theorem passage_unitary (iso : ιᴴ * ι = 1)
    (regular : ∀ x, F.framePassage (Λ.carrier x) sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ)) =
      ((1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage (Λ.carrier x) sort)
    (x : Fin Λ.letters) :
    (Λ.passage sort ι x)ᴴ * Λ.passage sort ι x = 1 ∧ Λ.passage sort ι x * (Λ.passage sort ι x)ᴴ = 1 :=
  letterCompress_unitary (Λ.iso x) (F.compPass_unitary (Λ.carrier x) sort ι iso (regular x))
    (Λ.compPass_commute sort ι x)

/-- **The unit law of the passage through a piece** (Lemma 13.19), when the regular range
commutes with the cable. -/
theorem passage_unit (iso : ιᴴ * ι = 1)
    (regular : ∀ x, F.framePassage (Λ.carrier x) sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ)) =
      ((1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage (Λ.carrier x) sort)
    (x : Fin Λ.letters)
    (j' : Fin (Λ.dim x)) (v : Fin k) (j : Fin (Λ.dim x)) :
    ∑ u, (ιᴴ *ᵥ F.frameUnit sort) u * Λ.passage sort ι x (j', v) (u, j) =
      if j' = j then (ιᴴ *ᵥ F.frameUnit sort) v else 0 :=
  letterCompress_unit (Λ.iso x) _ (F.compPass_unit (Λ.carrier x) sort ι iso (regular x)) j' v j

/-- **The product law of the passage through a piece** (Lemma 13.19), in the form of
`RecordDatum.Laws.passage_mul`. -/
theorem passage_mul (iso : ιᴴ * ι = 1)
    (regular : ∀ x, F.framePassage (Λ.carrier x) sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ)) =
      ((1 : Matrix (Fin (Λ.oldDim x)) (Fin (Λ.oldDim x)) ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage (Λ.carrier x) sort)
    (mulIn : ∀ c x z, ∑ t, ι c t * F.compMulOf sort ι t (x, z) =
      ∑ e, ∑ f, F.frameMul sort c (e, f) * ι e x * ι f z)
    (x : Fin Λ.letters) (j' : Fin (Λ.dim x)) (v y : Fin k) (j : Fin (Λ.dim x)) (z : Fin k) :
    ∑ t, Λ.passage sort ι x (j', v) (t, j) * F.compMulOf sort ι t (y, z) =
      ∑ j₁, ∑ s, ∑ t, Λ.passage sort ι x (j₁, s) (z, j) * Λ.passage sort ι x (j', t) (y, j₁) *
        F.compMulOf sort ι v (t, s) :=
  letterCompress_mul (Λ.iso x) _ (fun y' v y yy z => F.compPass_mul (Λ.carrier x) sort ι iso (regular x) mulIn
    y' v y yy z) (Λ.compPass_commute sort ι x) j' v y j z

/-- **The slot action passes the pieces** (Lemma 13.27, rule 2 at a passage), from the same law for
the compressed passage through the letter. -/
theorem passage_slotAction (α : Matrix (Fin k) (Fin k) ℂ)
    (cα : ∀ x y' v u y, ∑ t, F.compPass (Λ.carrier x) sort ι (y', v) (t, y) * α t u =
      ∑ t, α v t * F.compPass (Λ.carrier x) sort ι (y', t) (u, y))
    (x : Fin Λ.letters) (j' : Fin (Λ.dim x)) (v u : Fin k) (j : Fin (Λ.dim x)) :
    ∑ t, Λ.passage sort ι x (j', v) (t, j) * α t u = ∑ t, α v t * Λ.passage sort ι x (j', t) (u, j) :=
  letterCompress_intertwine α (cα x) j' v u j

end EvenLetterFamily

/-- **The data of the even record besides the reference and the passages**: the slot counts and
action, the sorts of the pieces, their readers, the coupons, cups and caps, the root and the
reading (Sections 14 and 15). -/
structure EvenRecordInputs (Λ : EvenLetterFamily F) (k : ℕ) where
  slots : σ → ℕ
  slotAction : SlotPerm slots → Matrix (Fin k) (Fin k) ℂ
  letterSort : Fin Λ.letters → σ
  reader : (x : Fin Λ.letters) → Fin (slots (letterSort x)) →
    Matrix (Fin k × Fin (Λ.dim x)) (Fin k × Fin (Λ.dim x)) ℂ
  coupons : ℕ
  couponIn : Fin coupons → List (Fin Λ.letters)
  couponOut : Fin coupons → List (Fin Λ.letters)
  coupon : (c : Fin coupons) → Matrix (WordIdx Λ.dim (couponOut c)) (WordIdx Λ.dim (couponIn c)) ℂ
  cup : (x : Fin Λ.letters) → Matrix (WordIdx Λ.dim [x, Λ.dual x]) (WordIdx Λ.dim []) ℂ
  cap : (x : Fin Λ.letters) → Matrix (WordIdx Λ.dim []) (WordIdx Λ.dim [Λ.dual x, x]) ℂ
  root : Fin k → ℂ
  reading : Fin k → ℂ

variable {F}

/-- **The even record datum in complex coordinates** (for Lemma 13.23): the compressed frame
algebra on the regular range, the passages through the pieces as compressed cables, and the given
slot action, readers, coupons, cups, caps and root pair. -/
def evenComplexData (Λ : EvenLetterFamily F) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (I : EvenRecordInputs F Λ k) : ComplexRecordData where
  sorts := σ
  slots := I.slots
  rdim := k
  mul := F.compMulOf sort ι
  unit := ιᴴ *ᵥ F.frameUnit sort
  slotAction := I.slotAction
  letters := Λ.letters
  letterDim := Λ.dim
  dual := Λ.dual
  letterSort := I.letterSort
  passage := Λ.passage sort ι
  reader := I.reader
  coupons := I.coupons
  couponIn := I.couponIn
  couponOut := I.couponOut
  coupon := I.coupon
  cup := I.cup
  cap := I.cap
  root := I.root
  reading := I.reading

/-- **The laws of the record datum other than those of the passages** (Sections 13 and 15). -/
structure RecordRestLaws (C : ComplexRecordData) : Prop where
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

end SymPlGH.Even.Record
