module

public import SymPlGH.Evaluation.Ordinary.Record.Physical
public import SymPlGH.Evaluation.Ordinary.LabelledFibre

/-!
# The labelled fibre in Kronecker coordinates

Lemma 17.27 (the averaged trace `[D] = tr(D)/|J₀|`), Lemma 17.16.

A labelled super fibre `Φ` gives every word `W` the coordinates `Φ.Idx W a b` at the labels
`a, b ∈ J₀`; all labels together form the total fibre `TotW Φ W = Σ (a, b), Φ.Idx W a b`, and a
generated map acts block-diagonally (`BD`). A letter `x` of a plane expression gets the
coordinates of its total fibre, `Fin (pdim x)`; a list of letters then has the Kronecker
coordinates `WordIdx pdim w`, in which the relative tensor product over `k^{J₀}` is the subspace
of tuples with matching intermediate labels. `kron w : Matrix (WordIdx pdim w) (TotW (ofList w))`
embeds the total fibre of the word of `w` into these coordinates, by the tensor structure `J`.

* `kron_gram`: the embedding is an isometry for a nonempty list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

/-- `Φ.Idx W a b` is finite. -/
instance fibreIdxFintype (W : Word L) (a b : J₀) : Fintype (Φ.Idx W a b) := Φ.idxFintype W a b

/-- Equality on `Φ.Idx W a b` is decidable. -/
instance fibreIdxDecEq (W : Word L) (a b : J₀) : DecidableEq (Φ.Idx W a b) := Φ.idxDecEq W a b

/-- The total fibre of a word: all labels together. -/
abbrev TotW (W : Word L) := Σ p : J₀ × J₀, Φ.Idx W p.1 p.2

/-- A family of label blocks as one block-diagonal matrix on total fibres. -/
abbrev BD {A B : J₀ → J₀ → Type} (M : ∀ a b, Matrix (A a b) (B a b) ℂ) :
    Matrix (Σ p : J₀ × J₀, A p.1 p.2) (Σ p : J₀ × J₀, B p.1 p.2) ℂ :=
  blockDiagonal' fun p => M p.1 p.2

variable {n : ℕ} (σ : Fin n → L)

/-- The Kronecker dimension of a letter: the size of its total fibre. -/
def pdim (x : Fin n) : ℕ := Fintype.card (TotW Φ (.letter (σ x)))

/-- The total fibre of a letter numbered. -/
def totEquiv (x : Fin n) : TotW Φ (.letter (σ x)) ≃ Fin (pdim Φ σ x) := Fintype.equivFin _

/-- The pieces of a relative tensor product: the middle label and the two coordinates. -/
abbrev RelIdx (X Y : Word L) (a c : J₀) := Σ b : J₀, Φ.Idx X a b × Φ.Idx Y b c

/-- The Kronecker letter of a fibre coordinate at labels `(a, b)`: a column of zeros and one
one. -/
def letterCol (x : Fin n) (a b : J₀) : Matrix (Fin (pdim Φ σ x)) (Φ.Idx (.letter (σ x)) a b) ℂ :=
  fun t i => if t = totEquiv Φ σ x ⟨(a, b), i⟩ then 1 else 0

/-- **The Kronecker embedding of the total fibre of a list** (Lemma 17.27): on `x :: w`, the
relative tensor product of the letter column and the embedding of `w`, after `J*`. -/
def kron : ∀ w : List (Fin n), Matrix (WordIdx (pdim Φ σ) w) (TotW Φ (ofList σ w)) ℂ
  | [] => fun _ _ => 1
  | x :: w => Matrix.of (fun (ts : Fin (pdim Φ σ x) × WordIdx (pdim Φ σ) w)
      (q : Σ p : J₀ × J₀, RelIdx Φ (.letter (σ x)) (ofList σ w) p.1 p.2) =>
        letterCol Φ σ x q.1.1 q.2.1 ts.1 q.2.2.1 * kron w ts.2 ⟨(q.2.1, q.1.2), q.2.2.2⟩) *
      (BD fun a c => Φ.J (.letter (σ x)) (ofList σ w) a c)ᴴ

/-- The letter columns are orthonormal. -/
theorem letterCol_gram (x : Fin n) (a b a' b' : J₀) (i : Φ.Idx (.letter (σ x)) a b)
    (i' : Φ.Idx (.letter (σ x)) a' b') :
    ∑ t, star (letterCol Φ σ x a b t i) * letterCol Φ σ x a' b' t i' =
      if (⟨(a, b), i⟩ : TotW Φ (.letter (σ x))) = ⟨(a', b'), i'⟩ then 1 else 0 := by
  simp only [letterCol]
  rw [Finset.sum_eq_single (totEquiv Φ σ x ⟨(a, b), i⟩)]
  · simp only [↓reduceIte, star_one, one_mul]
    by_cases h : (⟨(a, b), i⟩ : TotW Φ (.letter (σ x))) = ⟨(a', b'), i'⟩
    · simp [h]
    · have h' : totEquiv Φ σ x ⟨(a, b), i⟩ ≠ totEquiv Φ σ x ⟨(a', b'), i'⟩ :=
        fun e => h ((totEquiv Φ σ x).injective e)
      simp [h, h']
  · intro t _ ht
    simp [ht]
  · simp

/-- The unit fibre at two labels is a single point when they agree and empty otherwise. -/
theorem unit_eq_of_idx {a c : J₀} (e : Φ.Idx .empty a c) : a = c := by
  by_contra h
  have := Φ.unit_dim a c
  simp only [h, ↓reduceIte] at this
  exact (Fintype.card_eq_zero_iff.mp this).false e

/-- The fibre of the empty word has at most one index. -/
theorem unit_subsingleton (a c : J₀) : Subsingleton (Φ.Idx .empty a c) := by
  refine ⟨fun e e' => ?_⟩
  obtain rfl := unit_eq_of_idx Φ e
  have := Φ.unit_dim a a
  simp only [↓reduceIte] at this
  exact Fintype.card_le_one_iff.mp this.le e e'

/-- The relative tensor product of the letter column of `x` and the embedding of `w`, before
`J*`. -/
def kronRel (x : Fin n) (w : List (Fin n)) :
    Matrix (Fin (pdim Φ σ x) × WordIdx (pdim Φ σ) w)
      (Σ p : J₀ × J₀, RelIdx Φ (.letter (σ x)) (ofList σ w) p.1 p.2) ℂ :=
  Matrix.of fun ts q => letterCol Φ σ x q.1.1 q.2.1 ts.1 q.2.2.1 * kron Φ σ w ts.2 ⟨(q.2.1, q.1.2), q.2.2.2⟩

/-- The Kronecker embedding of `x :: w` is the relative embedding composed with the adjoint tensor
    isometry. -/
theorem kron_cons (x : Fin n) (w : List (Fin n)) :
    kron Φ σ (x :: w) = kronRel Φ σ x w * (BD fun a c => Φ.J (.letter (σ x)) (ofList σ w) a c)ᴴ :=
  rfl

/-- `J` as a block-diagonal unitary on total fibres. -/
theorem bdJ_mul_conjTranspose (X Y : Word L) :
    (BD fun a c => Φ.J X Y a c) * (BD fun a c => Φ.J X Y a c)ᴴ = 1 := by
  unfold BD
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  have h : (fun k : J₀ × J₀ => Φ.J X Y k.1 k.2 * (Φ.J X Y k.1 k.2)ᴴ) = 1 :=
    funext fun k => (Φ.j_unitary X Y k.1 k.2).2
  rw [h]
  exact blockDiagonal'_one

/-- The Gram matrix of the relative columns, entrywise. -/
theorem kronRel_gram_apply (x : Fin n) (w : List (Fin n))
    (q q' : Σ p : J₀ × J₀, RelIdx Φ (.letter (σ x)) (ofList σ w) p.1 p.2) :
    ((kronRel Φ σ x w)ᴴ * kronRel Φ σ x w) q q' =
      (if (⟨(q.1.1, q.2.1), q.2.2.1⟩ : TotW Φ (.letter (σ x))) = ⟨(q'.1.1, q'.2.1), q'.2.2.1⟩
        then 1 else 0) *
      ((kron Φ σ w)ᴴ * kron Φ σ w) ⟨(q.2.1, q.1.2), q.2.2.2⟩ ⟨(q'.2.1, q'.1.2), q'.2.2.2⟩ := by
  rw [← letterCol_gram]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kronRel, Matrix.of_apply,
    Fintype.sum_prod_type, star_mul', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  ring

omit [Fintype J₀] [DecidableEq J₀] in
/-- Two dependent pairs over `(b, c)` and `(b, c')` are equal iff the pairs `⟨c, y⟩` and `⟨c', y'⟩`
    over `b` are equal. -/
theorem sigma_pair_eq_iff {A : J₀ → J₀ → Type} (b c c' : J₀) (y : A b c) (y' : A b c') :
    (⟨(b, c), y⟩ : Σ p : J₀ × J₀, A p.1 p.2) = ⟨(b, c'), y'⟩ ↔
      (⟨c, y⟩ : Σ c, A b c) = ⟨c', y'⟩ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl : c = c' := (Prod.mk.inj h1).2
    rw [eq_of_heq h2]
  · intro h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [eq_of_heq h2]

mutual

/-- **The embedding is isometric at a fixed left label** (any list, including the empty one). -/
theorem kron_gram_same : ∀ (w : List (Fin n)) (b c c' : J₀) (y : Φ.Idx (ofList σ w) b c)
    (y' : Φ.Idx (ofList σ w) b c'),
    ((kron Φ σ w)ᴴ * kron Φ σ w) ⟨(b, c), y⟩ ⟨(b, c'), y'⟩ =
      if (⟨c, y⟩ : Σ c, Φ.Idx (ofList σ w) b c) = ⟨c', y'⟩ then 1 else 0
  | [], b, c, c', y, y' => by
    obtain rfl := unit_eq_of_idx Φ y
    obtain rfl := unit_eq_of_idx Φ y'
    have : y = y' := (unit_subsingleton Φ b b).elim y y'
    subst this
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    simp [kron]
  | x :: w, b, c, c', y, y' => by
    rw [kron_gram x w, Matrix.one_apply]
    by_cases h : (⟨c, y⟩ : Σ c, Φ.Idx (ofList σ (x :: w)) b c) = ⟨c', y'⟩
    · simp only [(sigma_pair_eq_iff b c c' y y').mpr h, h, ↓reduceIte]
    · have h' : ¬ (⟨(b, c), y⟩ : TotW Φ (ofList σ (x :: w))) = ⟨(b, c'), y'⟩ :=
        fun e => h ((sigma_pair_eq_iff b c c' y y').mp e)
      simp only [h, h', ↓reduceIte]

/-- **The Kronecker embedding of a nonempty list is an isometry.** -/
theorem kron_gram (x : Fin n) (w : List (Fin n)) :
    (kron Φ σ (x :: w))ᴴ * kron Φ σ (x :: w) = 1 := by
  have rel : (kronRel Φ σ x w)ᴴ * kronRel Φ σ x w = 1 := by
    ext q q'
    rw [kronRel_gram_apply, Matrix.one_apply]
    obtain ⟨⟨a, c⟩, b, i, y⟩ := q
    obtain ⟨⟨a', c'⟩, b', i', y'⟩ := q'
    by_cases h : (⟨(a, b), i⟩ : TotW Φ (.letter (σ x))) = ⟨(a', b'), i'⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain rfl := eq_of_heq h2
      simp only [↓reduceIte, one_mul]
      rw [kron_gram_same w b c c' y y']
      by_cases h' : (⟨c, y⟩ : Σ c, Φ.Idx (ofList σ w) b c) = ⟨c', y'⟩
      · obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.mp h'
        obtain rfl := eq_of_heq h3
        simp
      · have h'' : ¬ (⟨(a, c), ⟨b, (i, y)⟩⟩ : Σ p : J₀ × J₀, RelIdx Φ (.letter (σ x)) (ofList σ w) p.1 p.2) =
            ⟨(a, c'), ⟨b, (i, y')⟩⟩ := by
          intro e
          apply h'
          obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp e
          obtain rfl : c = c' := (Prod.mk.inj e1).2
          have e3 := eq_of_heq e2
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e3
          rw [(Prod.mk.inj e3).2]
        simp only [h', h'', ↓reduceIte]
    · have h'' : ¬ (⟨(a, c), ⟨b, (i, y)⟩⟩ : Σ p : J₀ × J₀, RelIdx Φ (.letter (σ x)) (ofList σ w) p.1 p.2) =
          ⟨(a', c'), ⟨b', (i', y')⟩⟩ := by
        intro e
        apply h
        obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        have e3 := eq_of_heq e2
        obtain ⟨rfl, e4⟩ := Sigma.mk.inj_iff.mp e3
        rw [(Prod.mk.inj (eq_of_heq e4)).1]
      simp only [h, h'', ↓reduceIte, zero_mul]
  rw [kron_cons, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (kronRel Φ σ x w)ᴴ, rel, Matrix.one_mul, bdJ_mul_conjTranspose]

end

end SymPlGH.Evaluation.Ordinary.TypedRecord
