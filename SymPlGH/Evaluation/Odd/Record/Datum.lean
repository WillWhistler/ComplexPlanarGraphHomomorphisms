module

public import SymPlGH.Evaluation.Odd.Record.Words
public import SymPlGH.Evaluation.Frames.Resolution
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# The fixed data of the odd record

Section 13 (the regular summand `R = O A` of the frame, a special dagger
Frobenius algebra; the passages `c_Y` with the laws; the slot permutations `α_g` and the
resolution `π_g = m(I ⊗ α_g): E → L_g` of the outer bimodule `E = R ⊗ R`, with
`π_g π_h^* = [g = h] I` and `∑_g π_g^* π_g = I`; a passage keeps the list), Theorem 15.20,
Lemma 13.27 (readers and slot transport), Theorem 15.1 (the minimal available projection `h`, the simple block `α`
under `h` and its central
character `ζ_α`), Section 15 (cups and caps of a pair), Lemma 15.7 (vertex expansion).

All tensors are matrices over the record field `L`, in coordinates of finite index types:
the regular summand `R` has coordinates `Fin rdim`, a letter `a` has coordinates
`Fin (letterDim a)`, a word has `WordIdx letterDim w`. No basis of `R` is assumed copyable: `R`
is an arbitrary special Frobenius algebra given by its product `m`, unit `η` and coproduct
`m^*`. The adjoint is the conjugate transpose for a conjugation of `L` compatible with its
complex embedding.

* The slot permutations: `G = ∏_s Perm([n_s])` (`Frames.SlotPerm`) acting on `R` by the unitary
  algebra automorphisms `α_g`; `π_g = m (I ⊗ α_g)` (`RecordDatum.pi`).
* The passage `c_a : R ⊗ Y_a → Y_a ⊗ R` through each letter, with entries
  `passage a (y', v) (u, y)`; the passage through a word is the successive passage
  (`Record.wordC`).
* The readers of each letter: bimodule projections `Θ_i` on `F(Y) = R ⊗ Y`, one for each copy
  `i` of the sort of the letter (Lemmas 13.19 and 15.17).
* The coupons of the expanded diagram (completed cofreely at the leaves, Lemma 13.27), the cups
  and caps of the letters with their duals.
* The root: the minimal available projection `h ∈ Z(R)` and the central character `ζ_α`.

`RecordDatum.Laws` collects the identities the text proves for these tensors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- **The readers of a letter with their slot legs** (Lemmas 15.17 and 13.27): the readers of a letter are the tuples
of slots of the sorts of a list `w` of distinct sorts (`legs`, a bijection), and the slot permutations act on them
coordinatewise. A letter read at the slots of one sort has the one-element list. -/
structure ReaderSystem {σ : Type} [Fintype σ] [DecidableEq σ] (slots : σ → ℕ) (s₀ : σ) where
  n : ℕ
  /-- The sorts of the legs, distinct. -/
  w : List σ
  w_nodup : w.Nodup
  legs : Fin n → (t : Fin w.length) → Fin (slots (w.get t))
  legs_injective : Function.Injective legs
  legs_surjective : Function.Surjective legs
  act : SlotPerm slots →* Equiv.Perm (Fin n)
  legs_act : ∀ g i t, legs (act g i) t = g (w.get t) (legs i t)
  /-- The principal slot of a reader: its slot of the sort `s₀` of the letter. -/
  principal : Fin n → Fin (slots s₀)
  principal_act : ∀ g i, principal (act g i) = g s₀ (principal i)

/-- The readers at the slots of one sort. -/
abbrev ReaderSystem.ofSort {σ : Type} [Fintype σ] [DecidableEq σ] (slots : σ → ℕ) (s : σ) : ReaderSystem slots s where
  n := slots s
  w := [s]
  w_nodup := List.nodup_singleton s
  legs i t := match t with | ⟨0, _⟩ => i
  legs_injective _ _ h := congrFun h ⟨0, Nat.zero_lt_one⟩
  legs_surjective l := ⟨l ⟨0, Nat.zero_lt_one⟩, funext fun t => match t with | ⟨0, _⟩ => rfl⟩
  act := Pi.evalMonoidHom (fun s => Equiv.Perm (Fin (slots s))) s
  legs_act _ _ t := match t with | ⟨0, _⟩ => rfl
  principal i := i
  principal_act _ _ := rfl

/-- **The fixed data of the odd record** (Sections 13 and 15, Lemmas 13.27 and 15.7), with
coordinates in `L`. -/
structure RecordDatum (L : ExactFieldPresentation) where
  /-- The sorts of the slots (Section 13). -/
  sorts : Type
  [sortsFintype : Fintype sorts]
  [sortsDecEq : DecidableEq sorts]
  /-- The number of slots of each sort. -/
  slots : sorts → ℕ
  /-- The dimension of the regular summand `R`. -/
  rdim : ℕ
  /-- The product of `R`. -/
  mul : Matrix (Fin rdim) (Fin rdim × Fin rdim) L.K
  /-- The unit of `R`. -/
  unit : Fin rdim → L.K
  /-- The slot permutations acting on `R` Lemma 13.27. -/
  slotAction : SlotPerm slots → Matrix (Fin rdim) (Fin rdim) L.K
  /-- The physical letter types (the pairs of Section 15, each dual pair its own type, and
  the vertex legs of Lemma 15.7). -/
  letters : ℕ
  /-- Their dimensions. -/
  letterDim : Fin letters → ℕ
  /-- The dual letter of each letter. -/
  dual : Fin letters → Fin letters
  /-- The sort of the slots read on each letter. -/
  letterSort : Fin letters → sorts
  /-- The readers of each letter with the slot permutations on them: the slots of its sort with the permutation of
  its sort, unless the readers are indexed by tuples of slots of several sorts (Lemma 15.17: the pieces of a fused
  letter at a coarse slot and a junction), permuted coordinatewise. -/
  readerSys : (a : Fin letters) → ReaderSystem slots (letterSort a) := fun a => ReaderSystem.ofSort slots (letterSort a)
  /-- The passage `c_a : R ⊗ Y_a → Y_a ⊗ R`, at `((y', v), (u, y))`. -/
  passage : (a : Fin letters) →
    Matrix (Fin (letterDim a) × Fin rdim) (Fin rdim × Fin (letterDim a)) L.K
  /-- The readers `Θ_i` of each letter on `F(Y) = R ⊗ Y`, one for each slot of its sort. -/
  reader : (a : Fin letters) → Fin (readerSys a).n →
    Matrix (Fin rdim × Fin (letterDim a)) (Fin rdim × Fin (letterDim a)) L.K
  /-- The number of coupon types. -/
  coupons : ℕ
  /-- The input letter word of each coupon type. -/
  couponIn : Fin coupons → List (Fin letters)
  /-- The output letter word of each coupon type. -/
  couponOut : Fin coupons → List (Fin letters)
  /-- The coordinates of each coupon. -/
  coupon : (k : Fin coupons) →
    Matrix (WordIdx letterDim (couponOut k)) (WordIdx letterDim (couponIn k)) L.K
  /-- The cup of each letter with its dual: the unit into the word `a a^v` (Section 15). -/
  cup : (a : Fin letters) → Matrix (WordIdx letterDim [a, dual a]) (WordIdx letterDim []) L.K
  /-- The cap of each letter with its dual: the word `a^v a` into the unit (Section 15). -/
  cap : (a : Fin letters) → Matrix (WordIdx letterDim []) (WordIdx letterDim [dual a, a]) L.K
  /-- The minimal available projection `h`, an element of `R`. -/
  root : Fin rdim → L.K
  /-- The central character `ζ_α`, a functional on `R`. -/
  reading : Fin rdim → L.K
  /-- A conjugation of `L`, compatible with its complex embedding. -/
  conj : L.K →+* L.K

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

attribute [instance] RecordDatum.sortsFintype RecordDatum.sortsDecEq

/-- The coordinates of `R`. -/
abbrev Reg := Fin R.rdim

/-- The slot permutations. -/
abbrev Perms := SlotPerm R.slots

/-- The number of readers of a letter. -/
abbrev readerCount (a : Fin R.letters) : ℕ := (R.readerSys a).n

/-- The slot permutations on the readers of a letter. -/
abbrev readerAct (g : R.Perms) (a : Fin R.letters) : Equiv.Perm (Fin (R.readerCount a)) := (R.readerSys a).act g

/-- The principal slot of a reader: its slot of the sort of the letter. -/
abbrev readerSlot (a : Fin R.letters) (i : Fin (R.readerCount a)) : Fin (R.slots (R.letterSort a)) :=
  (R.readerSys a).principal i

/-- The slot of a moved reader is the moved slot. -/
theorem readerSlot_act (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.readerSlot a (R.readerAct g a i) = g (R.letterSort a) (R.readerSlot a i) :=
  (R.readerSys a).principal_act g i

/-- The identity acts trivially on the readers. -/
@[simp] theorem readerAct_one (a : Fin R.letters) (i : Fin (R.readerCount a)) : R.readerAct 1 a i = i := by
  simp [readerAct]

/-- The action on the readers is multiplicative. -/
theorem readerAct_mul (g g' : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.readerAct (g * g') a i = R.readerAct g a (R.readerAct g' a i) := by
  simp [readerAct, Equiv.Perm.mul_apply]

/-- Acting by `g⁻¹` after `g` gives back the reader. -/
theorem readerAct_inv_apply (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.readerAct g⁻¹ a (R.readerAct g a i) = i := by
  rw [← readerAct_mul, inv_mul_cancel, readerAct_one]

/-- The conjugate transpose of a matrix over `L`. -/
def adj {m n : Type} (M : Matrix m n L.K) : Matrix n m L.K := M.transpose.map R.conj

/-- The coproduct `m^*`. -/
def comul : Matrix (R.Reg × R.Reg) R.Reg L.K := R.adj R.mul

/-- Left multiplication by an element of `R`. -/
def leftMul (z : R.Reg → L.K) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun i b => ∑ a, R.mul i (a, b) * z a

/-- Right multiplication by an element of `R`. -/
def rightMul (z : R.Reg → L.K) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun i a => ∑ b, R.mul i (a, b) * z b

/-- The product of two elements of `R`. -/
def prod (z z' : R.Reg → L.K) : R.Reg → L.K :=
  fun i => ∑ a, ∑ b, R.mul i (a, b) * z a * z' b

/-- The involution of `R` (the adjoint of left multiplication applied to the unit). -/
def star (z : R.Reg → L.K) : R.Reg → L.K :=
  fun i => ∑ j, R.conj (R.leftMul z j i) * R.unit j

/-- The centre of `R`. -/
def IsCentral (z : R.Reg → L.K) : Prop := R.leftMul z = R.rightMul z

/-- **`π_g = m (I ⊗ α_g) : E → L_g`** (Lemma 13.27). -/
def pi (g : R.Perms) : Matrix R.Reg (R.Reg × R.Reg) L.K :=
  Matrix.of fun i ab => ∑ t, R.mul i (ab.1, t) * R.slotAction g t ab.2

/-- The right action `r_Y = (m ⊗ I)(I ⊗ c_Y^{-1})` of `R` on `F(Y) = R ⊗ Y`, at
`((i, y'), ((a, y), b))`. -/
def rightAct (a : Fin R.letters) :
    Matrix (R.Reg × Fin (R.letterDim a)) ((R.Reg × Fin (R.letterDim a)) × R.Reg) L.K :=
  Matrix.of fun p q => ∑ s, R.mul p.1 (q.1.1, s) * R.adj (R.passage a) (s, p.2) (q.1.2, q.2)

/-- **The identities of the datum.**
* `R` is a special Frobenius algebra (Section 13): associative, unital, `m m^* = I`, Frobenius
  law.
* The slot permutations act on `R` by unitary algebra automorphisms, as a group action
  Lemma 13.27.
* `π_g π_h^* = [g = h] I` and `∑_g π_g^* π_g = I` on `E = R ⊗ R` Lemma 13.27.
* Each passage is unitary, satisfies the product law and the unit law of Lemma 13.19, and
  intertwines the slot permutations (Lemma 13.27).
* Each reader is a bimodule projection on `F(Y)` (left and right `R`-linear, self-adjoint,
  idempotent), the readers of a letter are orthogonal and sum to the identity (Lemmas 13.19 and 15.17), and the
  slot permutations carry the reader of slot `i` to the
  reader of slot `g_s(i)` (Lemma 13.27: `α_g γ_i = γ_{g_s(i)}`).
* The cups and caps pass the reference (Section 15).
* `h` is a central idempotent, `ζ_α` is a character of the centre preserving the involution,
  with `ζ_α(h) = 1` (Section 15). -/
structure Laws : Prop where
  conj_embedding : ∀ z, L.complexEmbedding (R.conj z) = starRingEnd ℂ (L.complexEmbedding z)
  mul_assoc : ∀ i a b c, ∑ t, R.mul i (t, c) * R.mul t (a, b) = ∑ t, R.mul i (a, t) * R.mul t (b, c)
  unit_mul : ∀ i b, ∑ a, R.unit a * R.mul i (a, b) = if i = b then 1 else 0
  mul_unit : ∀ i a, ∑ b, R.unit b * R.mul i (a, b) = if i = a then 1 else 0
  special : R.mul * R.comul = 1
  frobenius : ∀ i j a b, ∑ t, R.mul i (a, t) * R.comul (t, j) b =
    ∑ t, R.comul (i, j) t * R.mul t (a, b)
  slotAction_one : R.slotAction 1 = 1
  slotAction_mul : ∀ g g', R.slotAction (g * g') = R.slotAction g * R.slotAction g'
  slotAction_unitary : ∀ g, R.slotAction g * R.adj (R.slotAction g) = 1
  slotAction_mul_hom : ∀ g i a b, ∑ t, R.slotAction g i t * R.mul t (a, b) =
    ∑ s, ∑ s', R.mul i (s, s') * R.slotAction g s a * R.slotAction g s' b
  slotAction_unit : ∀ g, R.slotAction g *ᵥ R.unit = R.unit
  pi_orth : ∀ g g', R.pi g * R.adj (R.pi g') = if g = g' then 1 else 0
  pi_complete : ∑ g, R.adj (R.pi g) * R.pi g = 1
  passage_unitary_left : ∀ a, R.adj (R.passage a) * R.passage a = 1
  passage_unitary_right : ∀ a, R.passage a * R.adj (R.passage a) = 1
  passage_mul : ∀ a y' v x y y'', ∑ t, R.passage a (y', v) (t, y) * R.mul t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, R.passage a (y₁, s) (y'', y) * R.passage a (y', t) (x, y₁) * R.mul v (t, s)
  passage_unit : ∀ a y' v y, ∑ u, R.unit u * R.passage a (y', v) (u, y) =
    if y' = y then R.unit v else 0
  passage_slotAction : ∀ a g y' v u y, ∑ t, R.passage a (y', v) (t, y) * R.slotAction g t u =
    ∑ t, R.slotAction g v t * R.passage a (y', t) (u, y)
  reader_left : ∀ a i p a₀ b₀ y, ∑ t, R.reader a i p (t, y) * R.mul t (a₀, b₀) =
    ∑ s, ∑ y₁, R.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * R.reader a i (s, y₁) (b₀, y)
  reader_right : ∀ a i, R.reader a i * R.rightAct a = R.rightAct a * (R.reader a i ⊗ₖ 1)
  reader_herm : ∀ a i, R.adj (R.reader a i) = R.reader a i
  reader_orth : ∀ a i j, R.reader a i * R.reader a j = if i = j then R.reader a i else 0
  reader_sum : ∀ a, ∑ i, R.reader a i = 1
  reader_slotAction : ∀ a i (g : R.Perms),
    (R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) * R.reader a i =
      R.reader a (R.readerAct g a i) *
        (R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
  cup_natural : ∀ a (p : R.Reg × Unit) (q : WordIdx R.letterDim [a, R.dual a] × R.Reg),
    ∑ x, wordC R.passage [a, R.dual a] q (p.1, x) * R.cup a x p.2 =
      ∑ y, R.cup a q.1 y * wordC R.passage [] (y, q.2) p
  cap_natural : ∀ a (p : R.Reg × WordIdx R.letterDim [R.dual a, a]) (q : Unit × R.Reg),
    ∑ x, wordC R.passage [] q (p.1, x) * R.cap a x p.2 =
      ∑ y, R.cap a q.1 y * wordC R.passage [R.dual a, a] (y, q.2) p
  root_central : R.IsCentral R.root
  root_idem : R.prod R.root R.root = R.root
  reading_mul : ∀ z z', R.IsCentral z → R.IsCentral z' →
    ∑ i, R.reading i * R.prod z z' i = (∑ i, R.reading i * z i) * (∑ i, R.reading i * z' i)
  reading_unit : ∑ i, R.reading i * R.unit i = 1
  reading_star : ∀ z, R.IsCentral z →
    ∑ i, R.reading i * R.star z i = R.conj (∑ i, R.reading i * z i)
  reading_root : ∑ i, R.reading i * R.root i = 1

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
