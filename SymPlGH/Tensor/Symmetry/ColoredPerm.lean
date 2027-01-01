module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Tensor.Symmetry.PermTopSplit

/-!
# Permutations of the factors of a coloured tensor word

Theorem 13.32: swaps permute the legs by the
adjacent-transposition relations. In a monoidal category with crossings of letters
(`LetterSymmetry`: involutive, with the braid relation on three letters; a symmetric monoidal
category gives them by `LetterSymmetry.ofSymmetric`), a word of letters `a` with objects `V a`
carries an action of the permutations of its factors.

Words of length `n` are nested pairs (`Wd L n`), read as `(… (𝟙 ⊗ V a₁) ⊗ …) ⊗ V aₙ`
(`word`). The top letter is bubbled down `k` slots by adjacent symmetries (`insertTop`), and a
permutation `σ` acts by permuting the lower slots by the induced permutation `restPerm σ` and
then bubbling the top letter to `topImage σ` (`permMor`), with target word `Wd.tgt w σ`. No word
in the adjacent transpositions is chosen. Functoriality (`permMor_mul`) follows from generation
of the permutations by adjacent transpositions, from the braid relation of two adjacent top
crossings (`swap_braid`) and from the exchange of two bubblings
(`insertTop_braid_le`, `insertTop_braid_lt`).

The single-object case is the construction of Regts and Sevenster; the decomposition of a
permutation at the top slot is `SymPlGH.Tensor.Symmetry.PermTopSplit`. Here the factors carry
colours, so the target word is computed along and compared through `castW`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Equiv

universe u v w

/-- Words of length `n` in the letters `L`, as nested pairs with the top letter outermost. -/
@[reducible] def Wd (L : Type w) : ℕ → Type w
  | 0 => PUnit
  | n + 1 => Wd L n × L

variable {L : Type w}

namespace Wd

/-- Bubbling with the number of steps first. -/
@[reducible] def insTop' : (k : ℕ) → (n : ℕ) → L → Wd L n → Wd L (n + 1)
  | 0, _, a, w => (w, a)
  | _ + 1, 0, a, w => (w, a)
  | k + 1, n + 1, a, w => (insTop' k n a w.1, w.2)

/-- Bubble the letter `a`, placed on top of `w`, down `k` slots. -/
abbrev insTop (n k : ℕ) (a : L) (w : Wd L n) : Wd L (n + 1) := insTop' k n a w

/-- The target word of a permutation. -/
@[reducible] def tgt : (n : ℕ) → Wd L n → Perm (Fin n) → Wd L n
  | 0, w, _ => w
  | n + 1, w, σ => insTop n (n - (topImage σ : ℕ)) w.2 (tgt n w.1 (restPerm σ))

/-- Inserting two letters commutes in the appropriate order. -/
theorem insTop_braid_le : ∀ (n a b : ℕ), b ≤ a → a ≤ n → ∀ (w : Wd L n) (x y : L),
    insTop (n + 1) b x (insTop n a y w) = insTop (n + 1) (a + 1) y (insTop n b x w) := by
  intro n
  induction n with
  | zero =>
    intro a b hb ha w x y
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rfl
  | succ n ih =>
    intro a b hb ha w x y
    match b, a, hb with
    | 0, a, _ => rfl
    | b + 1, a + 1, hb =>
      change (insTop (n + 1) b x (insTop n a y w.1), w.2) =
        (insTop (n + 1) (a + 1) y (insTop n b x w.1), w.2)
      rw [ih a b (by omega) (by omega)]

/-- The letter in a slot. -/
def get : (n : ℕ) → Wd L n → Fin n → L
  | 0, _, i => i.elim0
  | n + 1, w, i => Fin.lastCases w.2 (fun j => get n w.1 j) i

/-- The last letter of a word of length `n + 1` is its top letter. -/
@[simp] theorem get_last (n : ℕ) (w : Wd L (n + 1)) : get (n + 1) w (Fin.last n) = w.2 := by
  simp [get]

/-- The earlier letters of a word of length `n + 1` are the letters of its prefix. -/
@[simp] theorem get_castSucc (n : ℕ) (w : Wd L (n + 1)) (j : Fin n) :
    get (n + 1) w j.castSucc = get n w.1 j := by
  simp [get]

/-- Two words of the same length with the same letter at every position are equal. -/
theorem ext : ∀ (n : ℕ) {w w' : Wd L n}, (∀ i, get n w i = get n w' i) → w = w'
  | 0, _, _, _ => rfl
  | n + 1, w, w', h => by
    have h1 : w.1 = w'.1 := ext n fun j => by simpa using h j.castSucc
    have h2 : w.2 = w'.2 := by simpa using h (Fin.last n)
    exact Prod.ext h1 h2

/-- The slot reached by bubbling `k` steps down from the top of a word of length `n + 1`. -/
def pos (n k : ℕ) : Fin (n + 1) := ⟨n - k, by omega⟩

/-- An inserted letter is read at its position and the other letters are shifted. -/
theorem get_insTop : ∀ (k n : ℕ) (a : L) (u : Wd L n),
    get (n + 1) (insTop n k a u) (pos n k) = a ∧
      ∀ j : Fin n, get (n + 1) (insTop n k a u) ((pos n k).succAbove j) = get n u j
  | 0, n, a, u => by
    have hp : pos n 0 = Fin.last n := Fin.ext (by simp [pos])
    refine ⟨by rw [hp]; exact get_last n (u, a), fun j => ?_⟩
    rw [hp, Fin.succAbove_last]; exact get_castSucc n (u, a) j
  | k + 1, 0, a, u => by
    have hp : pos 0 (k + 1) = Fin.last 0 := Fin.ext (by simp [pos])
    refine ⟨by rw [hp]; exact get_last 0 (u, a), fun j => j.elim0⟩
  | k + 1, n + 1, a, u => by
    have hp : pos (n + 1) (k + 1) = (pos n k).castSucc := Fin.ext (by simp [pos])
    obtain ⟨h1, h2⟩ := get_insTop k n a u.1
    refine ⟨?_, fun j => ?_⟩
    · rw [hp]
      change get (n + 2) ((insTop n k a u.1, u.2) : Wd L (n + 2)) (pos n k).castSucc = a
      rw [get_castSucc]; exact h1
    · rw [hp]
      change get (n + 2) ((insTop n k a u.1, u.2) : Wd L (n + 2)) _ = _
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _), Fin.succ_last, get_last, get_last]
      | cast j =>
        rw [Fin.castSucc_succAbove_castSucc, get_castSucc, h2, get_castSucc]

/-- The target word of a permutation carries the letter of slot `i` to slot `σ i`. -/
theorem get_tgt : ∀ (n : ℕ) (w : Wd L n) (σ : Perm (Fin n)) (i : Fin n),
    get n (tgt n w σ) (σ i) = get n w i
  | 0, _, _, i => i.elim0
  | n + 1, w, σ, i => by
    have hp : pos n (n - (topImage σ : ℕ)) = topImage σ := by
      apply Fin.ext; simp only [pos]; have := (topImage σ).isLt; omega
    obtain ⟨h1, h2⟩ := get_insTop (n - (topImage σ : ℕ)) n w.2 (tgt n w.1 (restPerm σ))
    rw [hp] at h1 h2
    change get (n + 1) (insTop n (n - (topImage σ : ℕ)) w.2 (tgt n w.1 (restPerm σ))) (σ i) = _
    induction i using Fin.lastCases with
    | last => rw [show σ (Fin.last n) = topImage σ from rfl, h1, get_last]
    | cast j =>
      rw [← succAbove_restPerm, h2, get_tgt n w.1 (restPerm σ) j, get_castSucc]

/-- Permuting a word by the identity returns it. -/
theorem tgt_one (n : ℕ) (w : Wd L n) : tgt n w 1 = w :=
  ext n fun i => by simpa using get_tgt n w 1 i

/-- A permutation that preserves the letters of a word has the word itself as target. -/
theorem tgt_eq_of_preserves (n : ℕ) (w : Wd L n) (σ : Perm (Fin n))
    (h : ∀ i, get n w (σ i) = get n w i) : tgt n w σ = w := by
  apply ext n
  intro i
  obtain ⟨k, rfl⟩ := σ.surjective i
  rw [get_tgt, h]

/-- Permuting a word by `τ` and then by `σ` is permuting it by `σ * τ`. -/
theorem tgt_mul (n : ℕ) (w : Wd L n) (σ τ : Perm (Fin n)) :
    tgt n (tgt n w τ) σ = tgt n w (σ * τ) := by
  apply ext
  intro i
  obtain ⟨k, rfl⟩ := (σ * τ).surjective i
  rw [Perm.mul_apply, get_tgt, get_tgt, ← Perm.mul_apply, get_tgt]

end Wd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : L → C)

/-- The object of a word. -/
@[reducible] def word : (n : ℕ) → Wd L n → C
  | 0, _ => 𝟙_ C
  | n + 1, w => word n w.1 ⊗ V w.2

/-- Transport along an equality of words. -/
def castW {n : ℕ} {w w' : Wd L n} (h : w = w') : word V n w ⟶ word V n w' :=
  eqToHom (congrArg (word V n) h)

/-- The cast along the reflexive equality is the identity. -/
@[simp] theorem castW_rfl {n : ℕ} (w : Wd L n) : castW V (rfl : w = w) = 𝟙 _ := rfl

/-- Every cast from a word to itself is the identity. -/
@[simp] theorem castW_self {n : ℕ} {w : Wd L n} (h : w = w) : castW V h = 𝟙 _ := rfl

/-- Composing the casts along two word equalities is the cast along their composite. -/
@[reassoc (attr := simp)] theorem castW_trans {n : ℕ} {w w' w'' : Wd L n} (h : w = w') (h' : w' = w'') :
    castW V h ≫ castW V h' = castW V (h.trans h') := by
  subst h; subst h'; simp

/-- Whiskering a word cast on the right by a letter is the cast along the extended word equality. -/
theorem castW_whiskerRight {n : ℕ} {w w' : Wd L n} (h : w = w') (a : L) :
    (castW V h ▷ V a : word V n w ⊗ V a ⟶ word V n w' ⊗ V a) =
      castW V (n := n + 1) (congrArg (fun x => ((x, a) : Wd L (n + 1))) h) := by
  subst h; simp

/-- **Crossings of letters**: an exchange of any two letters, involutive and with the braid
relation on three letters. A symmetric monoidal category gives one
(`LetterSymmetry.ofSymmetric`); the crossings need not be natural for arrows other than
whiskerings. -/
structure LetterSymmetry where
  /-- The crossing of two letters. -/
  c : ∀ a b : L, V a ⊗ V b ⟶ V b ⊗ V a
  involutive : ∀ a b : L, c a b ≫ c b a = 𝟙 _
  yangBaxter : ∀ a b d : L,
    (α_ (V a) (V b) (V d)).inv ≫ c a b ▷ V d ≫ (α_ (V b) (V a) (V d)).hom ≫ V b ◁ c a d ≫
        (α_ (V b) (V d) (V a)).inv ≫ c b d ▷ V a ≫ (α_ (V d) (V b) (V a)).hom =
      V a ◁ c b d ≫ (α_ (V a) (V d) (V b)).inv ≫ c a d ▷ V b ≫ (α_ (V d) (V a) (V b)).hom ≫
        V d ◁ c a b

/-- The crossings of a symmetric monoidal category. -/
def LetterSymmetry.ofSymmetric [SymmetricCategory C] : LetterSymmetry V where
  c a b := (β_ (V a) (V b)).hom
  involutive _ _ := SymmetricCategory.symmetry _ _
  yangBaxter _ _ _ := BraidedCategory.yang_baxter _ _ _

variable {V} (S : LetterSymmetry V)

/-- The crossing of the two top letters of `(P ⊗ V a) ⊗ V b`. -/
def swap (P : C) (a b : L) : (P ⊗ V a) ⊗ V b ⟶ (P ⊗ V b) ⊗ V a :=
  (α_ P (V a) (V b)).hom ≫ P ◁ S.c a b ≫ (α_ P (V b) (V a)).inv

/-- Swapping two letters past an object and swapping them back is the identity. -/
@[reassoc (attr := simp)] theorem swap_swap (P : C) (a b : L) :
    swap S P a b ≫ swap S P b a = 𝟙 _ := by
  unfold swap
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, S.involutive, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- The swap of two adjacent letters is natural in the passive object. -/
theorem swap_natural {P P' : C} (f : P ⟶ P') (a b : L) :
    ((f ▷ V a) ▷ V b) ≫ swap S P' a b = swap S P a b ≫ ((f ▷ V b) ▷ V a) := by
  unfold swap
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [Category.assoc]

/-- **The braid relation** of two adjacent top crossings. -/
theorem swap_braid (P : C) (a b d : L) :
    swap S (P ⊗ V a) b d ≫ (swap S P a d ▷ V b) ≫ swap S (P ⊗ V d) a b =
      (swap S P a b ▷ V d) ≫ swap S (P ⊗ V b) a d ≫ (swap S P b d ▷ V a) := by
  have yb := S.yangBaxter a b d
  simp only [swap, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((V a ◁ S.c b d) ≫ (α_ _ _ _).inv ≫
          (S.c a d ▷ V b) ≫ (α_ _ _ _).hom ≫ (V d ◁ S.c a b)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ ((α_ _ _ _).inv ≫ S.c a b ▷ V d ≫ (α_ _ _ _).hom ≫
          V b ◁ S.c a d ≫ (α_ _ _ _).inv ≫ S.c b d ▷ V a ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
          rw [← yb]
    _ = _ := by monoidal

/-- Bubbling with the number of steps first. -/
def insertTop' : (k : ℕ) → (n : ℕ) → (w : Wd L n) → (a : L) →
    (word V n w ⊗ V a ⟶ word V (n + 1) (Wd.insTop n k a w))
  | 0, _, _, _ => 𝟙 _
  | _ + 1, 0, _, _ => 𝟙 _
  | k + 1, n + 1, w, a => swap S (word V n w.1) w.2 a ≫ (insertTop' k n w.1 a ▷ V w.2)

/-- **Bubbling the top factor down** `k` slots. -/
abbrev insertTop (n k : ℕ) (w : Wd L n) (a : L) :
    word V n w ⊗ V a ⟶ word V (n + 1) (Wd.insTop n k a w) := insertTop' S k n w a

/-- Inserting the top letter at depth zero is the identity. -/
@[simp] theorem insertTop_zero (n : ℕ) (w : Wd L n) (a : L) :
    insertTop S n 0 w a = 𝟙 _ := rfl

/-- Inserting the top letter one position deeper swaps it past the last letter and then inserts it
    into the shorter word. -/
theorem insertTop_succ (n k : ℕ) (w : Wd L (n + 1)) (a : L) :
    insertTop S (n + 1) (k + 1) w a =
      swap S (word V n w.1) w.2 a ≫ (insertTop S n k w.1 a ▷ V w.2) := rfl

/-- **Exchange of two bubblings, first case**: when the top factor is bubbled at least as far
as the one below it, the two bubblings and the top symmetry rearrange. -/
theorem insertTop_braid_le : ∀ (n a b : ℕ) (hb : b ≤ a) (ha : a ≤ n) (w : Wd L n) (x y : L),
    swap S (word V n w) x y ≫ (insertTop S n a w y ▷ V x) ≫
        insertTop S (n + 1) b (Wd.insTop n a y w) x =
      (insertTop S n b w x ▷ V y) ≫ insertTop S (n + 1) (a + 1) (Wd.insTop n b x w) y ≫
        castW V (Wd.insTop_braid_le n a b hb ha w x y).symm := by
  intro n
  induction n with
  | zero =>
    intro a b hb ha w x y
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [castW_self, insertTop_zero, insertTop_zero, insertTop_succ, insertTop_zero]
    simp
  | succ n ih =>
    intro a b hb ha w x y
    match b, a, hb with
    | 0, a, _ =>
      rw [castW_self, insertTop_zero, insertTop_zero, insertTop_succ]
      simp
    | b + 1, a + 1, hb =>
      have IH := ih a b (by omega) (by omega) w.1 x y
      have nat1 := swap_natural S (insertTop S n a w.1 y) w.2 x
      have nat2 := swap_natural S (insertTop S n b w.1 x) w.2 y
      have br := swap_braid S (word V n w.1) w.2 x y
      rw [insertTop_succ S n a w y, insertTop_succ S n b w x,
        insertTop_succ S (n + 1) b (Wd.insTop (n + 1) (a + 1) y w) x,
        insertTop_succ S (n + 1) (a + 1) (Wd.insTop (n + 1) (b + 1) x w) y]
      calc _ = (swap S (word V n w.1 ⊗ V w.2) x y ≫
            (swap S (word V n w.1) w.2 y ▷ V x) ≫ swap S (word V n w.1 ⊗ V y) w.2 x) ≫
            (((insertTop S n a w.1 y ▷ V x) ≫
              insertTop S (n + 1) b (Wd.insTop n a y w.1) x) ▷ V w.2) := by
            simp only [comp_whiskerRight, Category.assoc]
            rw [reassoc_of% nat1]
          _ = (swap S (word V n w.1) w.2 x ▷ V y) ≫
              swap S (word V n w.1 ⊗ V x) w.2 y ≫
              ((swap S (word V n w.1) x y ≫ (insertTop S n a w.1 y ▷ V x) ≫
              insertTop S (n + 1) b (Wd.insTop n a y w.1) x) ▷ V w.2) := by
            rw [br]; simp only [Category.assoc, comp_whiskerRight]
          _ = _ := by
            rw [IH]
            simp only [comp_whiskerRight, Category.assoc]
            rw [reassoc_of% nat2, castW_whiskerRight]

/-- **Exchange of two bubblings, second case.** -/
theorem insertTop_braid_lt (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (w : Wd L n) (x y : L) :
    swap S (word V n w) x y ≫ (insertTop S n a w y ▷ V x) ≫
        insertTop S (n + 1) (b + 1) (Wd.insTop n a y w) x =
      (insertTop S n b w x ▷ V y) ≫ insertTop S (n + 1) a (Wd.insTop n b x w) y ≫
        castW V (Wd.insTop_braid_le n b a hab hb w y x) := by
  have h := insertTop_braid_le S n b a hab hb w y x
  calc _ = swap S (word V n w) x y ≫ ((insertTop S n a w y ▷ V x) ≫
        insertTop S (n + 1) (b + 1) (Wd.insTop n a y w) x ≫
        castW V (Wd.insTop_braid_le n b a hab hb w y x).symm) ≫
        castW V (Wd.insTop_braid_le n b a hab hb w y x) := by simp
    _ = _ := by rw [← h]; simp

/-! ## The action -/

/-- **The permutation action on a coloured word**: the factor in slot `i` goes to slot `σ i`. -/
def permMor : (n : ℕ) → (w : Wd L n) → (σ : Perm (Fin n)) → (word V n w ⟶ word V n (Wd.tgt n w σ))
  | 0, _, _ => 𝟙 _
  | n + 1, w, σ => (permMor n w.1 (restPerm σ) ▷ V w.2) ≫
      insertTop S n (n - (topImage σ : ℕ)) (Wd.tgt n w.1 (restPerm σ)) w.2

/-- The permutation morphism on a word of length `n + 1` permutes the first `n` letters by the
    restricted permutation and then inserts the last letter at the image of the top position. -/
theorem permMor_succ (n : ℕ) (w : Wd L (n + 1)) (σ : Perm (Fin (n + 1))) :
    permMor S (n + 1) w σ = (permMor S n w.1 (restPerm σ) ▷ V w.2) ≫
      insertTop S n (n - (topImage σ : ℕ)) (Wd.tgt n w.1 (restPerm σ)) w.2 := rfl

/-- The permutation morphism of a word of length `n + 1` is the permutation morphism of its prefix
    followed by the insertion of the top letter at its image position. -/
theorem permMor_succ_eq (n : ℕ) (w : Wd L (n + 1)) (σ : Perm (Fin (n + 1))) (ρ : Perm (Fin n))
    (hρ : restPerm σ = ρ) (k : ℕ) (hk : n - (topImage σ : ℕ) = k) :
    permMor S (n + 1) w σ = (permMor S n w.1 ρ ▷ V w.2) ≫ insertTop S n k (Wd.tgt n w.1 ρ) w.2 ≫
      castW V (by subst hρ; subst hk; rfl) := by
  subst hρ; subst hk; rw [castW_self, Category.comp_id]; rfl

/-- The permutation morphism is transported along equalities of words by casts. -/
theorem permMor_congr_word {n : ℕ} {w w' : Wd L n} (h : w = w') (σ : Perm (Fin n)) :
    permMor S n w σ = castW V h ≫ permMor S n w' σ ≫
      castW V (congrArg (fun u => Wd.tgt n u σ) h).symm := by
  subst h; simp

/-- Permutation morphisms of equal permutations agree up to a cast. -/
theorem permMor_congr_perm {n : ℕ} (w : Wd L n) {σ σ' : Perm (Fin n)} (h : σ = σ') :
    permMor S n w σ = permMor S n w σ' ≫ castW V (congrArg (Wd.tgt n w) h).symm := by
  subst h; simp

/-- The top insertion is transported along equalities of words by casts. -/
theorem insertTop_congr_word (n k : ℕ) {u u' : Wd L n} (h : u = u') (a : L) :
    insertTop S n k u a = (castW V h ▷ V a) ≫ insertTop S n k u' a ≫
      castW V (congrArg (fun x => Wd.insTop n k a x) h).symm := by
  subst h; simp

/-- The identity acts as the identity. -/
theorem permMor_one : ∀ (n : ℕ) (w : Wd L n), permMor S n w 1 = castW V (Wd.tgt_one n w).symm
  | 0, _ => rfl
  | n + 1, w => by
    rw [permMor_succ_eq S n w 1 1 restPerm_one 0 (by simp), permMor_one n w.1, insertTop_zero,
      Category.id_comp, castW_whiskerRight, castW_trans]

/-- Permuting a word by the extension of a permutation fixing the top permutes the first letters
    and keeps the last. -/
theorem tgt_extPerm (n : ℕ) (w : Wd L (n + 1)) (τ : Perm (Fin n)) :
    ((Wd.tgt n w.1 τ, w.2) : Wd L (n + 1)) = Wd.tgt (n + 1) w (extPerm τ) := by
  apply Wd.ext (n + 1)
  intro i
  obtain ⟨k, rfl⟩ := (extPerm τ).surjective i
  rw [Wd.get_tgt]
  induction k using Fin.lastCases with
  | last => rw [extPerm_last, Wd.get_last, Wd.get_last]
  | cast j => rw [extPerm_castSucc, Wd.get_castSucc, Wd.get_castSucc, Wd.get_tgt]

/-- A top-fixing permutation acts on the lower factors. -/
theorem permMor_extPerm (n : ℕ) (w : Wd L (n + 1)) (τ : Perm (Fin n)) :
    permMor S (n + 1) w (extPerm τ) = (permMor S n w.1 τ ▷ V w.2) ≫
      castW V (n := n + 1) (tgt_extPerm n w τ) := by
  rw [permMor_succ_eq S n w (extPerm τ) τ (restPerm_extPerm τ) 0 (by simp), insertTop_zero,
    Category.id_comp]

/-- **Functoriality against a top-fixing permutation**, granted functoriality one arity down. -/
theorem permMor_mul_extPerm (n : ℕ)
    (ih : ∀ (u : Wd L n) (ρ τ : Perm (Fin n)), permMor S n u (ρ * τ) =
      permMor S n u τ ≫ permMor S n (Wd.tgt n u τ) ρ ≫ castW V (Wd.tgt_mul n u ρ τ))
    (w : Wd L (n + 1)) (σ : Perm (Fin (n + 1))) (τ : Perm (Fin n)) :
    permMor S (n + 1) w (σ * extPerm τ) = permMor S (n + 1) w (extPerm τ) ≫
      permMor S (n + 1) (Wd.tgt (n + 1) w (extPerm τ)) σ ≫
        castW V (Wd.tgt_mul (n + 1) w σ (extPerm τ)) := by
  rw [permMor_succ_eq S n w (σ * extPerm τ) (restPerm σ * τ) (restPerm_mul_extPerm σ τ)
      (n - (topImage σ : ℕ)) (by rw [topImage_mul_extPerm]),
    permMor_extPerm, permMor_congr_word S (tgt_extPerm n w τ).symm σ, ih w.1 (restPerm σ) τ,
    insertTop_congr_word S n (n - (topImage σ : ℕ)) (Wd.tgt_mul n w.1 (restPerm σ) τ).symm w.2]
  simp only [comp_whiskerRight, Category.assoc, castW_whiskerRight, castW_trans_assoc,
    castW_trans, castW_self, Category.id_comp]
  rw [permMor_succ S n ((Wd.tgt n w.1 τ, w.2) : Wd L (n + 1)) σ, Category.assoc]

/-- Permuting by the top swap exchanges the last two letters. -/
theorem tgt_topSwap (n : ℕ) (w : Wd L (n + 2)) :
    ((((w.1.1, w.2), w.1.2) : Wd L (n + 2))) = Wd.tgt (n + 2) w topSwap := by
  apply Wd.ext (n + 2)
  intro i
  obtain ⟨k, rfl⟩ := (topSwap : Perm (Fin (n + 2))).surjective i
  rw [Wd.get_tgt]
  induction k using Fin.lastCases with
  | last => rw [topSwap_last, Wd.get_castSucc, Wd.get_last, Wd.get_last]
  | cast j =>
    induction j using Fin.lastCases with
    | last => rw [topSwap_castSucc_last, Wd.get_last, Wd.get_castSucc, Wd.get_last]
    | cast j =>
      rw [topSwap_castSucc_castSucc, Wd.get_castSucc, Wd.get_castSucc, Wd.get_castSucc,
        Wd.get_castSucc]

/-- **The top transposition acts by the top symmetry.** -/
theorem permMor_topSwap (n : ℕ) (w : Wd L (n + 2)) :
    permMor S (n + 2) w topSwap = swap S (word V n w.1.1) w.1.2 w.2 ≫
      castW V (n := n + 2) (tgt_topSwap n w) := by
  rw [permMor_succ_eq S (n + 1) w topSwap 1 (by rw [topSwap_eq_topCycle, restPerm_topCycle]) 1
      (by rw [topImage, topSwap_last]; simp),
    permMor_one, insertTop_congr_word S (n + 1) 1 (Wd.tgt_one (n + 1) w.1) w.2]
  change _ ≫ (_ ≫ (swap S (word V n w.1.1) w.1.2 w.2 ≫ (insertTop S n 0 w.1.1 w.2 ▷ V w.1.2))
    ≫ _) ≫ _ = _
  simp only [insertTop_zero, id_whiskerRight, Category.comp_id, castW_whiskerRight,
    castW_trans_assoc, castW_trans, castW_self, Category.id_comp, Category.assoc]

/-- One braid step of insertions commutes as prescribed. -/
theorem braid_step (n : ℕ) (u : Wd L n) (x y : L) (k1 k2 k1' k2' : ℕ)
    (hcase : (k1' = k2 ∧ k2' = k1 + 1 ∧ k2 ≤ k1 ∧ k1 ≤ n) ∨
      (k2 = k1' + 1 ∧ k2' = k1 ∧ k1 ≤ k1' ∧ k1' ≤ n))
    (W : Wd L (n + 2)) (hL : Wd.insTop (n + 1) k2' y (Wd.insTop n k1' x u) = W)
    (hR : Wd.insTop (n + 1) k2 x (Wd.insTop n k1 y u) = W) :
    swap S (word V n u) x y ≫ (insertTop S n k1 u y ▷ V x) ≫
        insertTop S (n + 1) k2 (Wd.insTop n k1 y u) x ≫ castW V hR =
      (insertTop S n k1' u x ▷ V y) ≫ insertTop S (n + 1) k2' (Wd.insTop n k1' x u) y ≫
        castW V hL := by
  rcases hcase with ⟨h1, h2, hb, ha⟩ | ⟨h1, h2, hab, hb⟩
  · subst h1; subst h2
    have br := insertTop_braid_le S n k1 k1' hb ha u x y
    rw [reassoc_of% br]
    simp
  · subst h1; subst k2'
    have br := insertTop_braid_lt S n k1 k1' hab hb u x y
    rw [reassoc_of% br]
    simp

/-- **Functoriality against the top transposition.** -/
theorem permMor_mul_topSwap (n : ℕ) (w : Wd L (n + 2)) (σ : Perm (Fin (n + 2))) :
    permMor S (n + 2) w (σ * topSwap) = permMor S (n + 2) w topSwap ≫
      permMor S (n + 2) (Wd.tgt (n + 2) w topSwap) σ ≫
        castW V (Wd.tgt_mul (n + 2) w σ topSwap) := by
  rw [permMor_topSwap, permMor_congr_word S (tgt_topSwap n w).symm σ]
  simp only [Category.assoc, castW_trans_assoc, castW_trans, castW_self, Category.id_comp]
  -- expand both sides two levels
  have c1 := (by rw [Wd.tgt, restPerm_restPerm_mul_topSwap] :
    Wd.insTop n (n - (topImage (restPerm (σ * topSwap)) : ℕ)) w.1.2
      (Wd.tgt n w.1.1 (restPerm (restPerm σ))) = Wd.tgt (n + 1) w.1 (restPerm (σ * topSwap)))
  rw [permMor_succ S (n + 1) w (σ * topSwap),
    permMor_succ_eq S n w.1 (restPerm (σ * topSwap)) (restPerm (restPerm σ))
      (restPerm_restPerm_mul_topSwap σ) _ rfl,
    insertTop_congr_word S (n + 1) _ c1.symm w.2,
    permMor_succ S (n + 1) (((w.1.1, w.2), w.1.2) : Wd L (n + 2)) σ,
    permMor_succ S n ((w.1.1, w.2) : Wd L (n + 1)) (restPerm σ)]
  simp only [comp_whiskerRight, Category.assoc, castW_whiskerRight, castW_trans_assoc,
    castW_self, Category.id_comp]
  rw [← Category.assoc (swap S _ _ _), ← swap_natural]
  simp only [Category.assoc]
  congr 1
  symm
  have hm : ((topImage (restPerm σ) : Fin (n + 1)) : ℕ) ≤ n :=
    Nat.lt_succ_iff.mp (topImage (restPerm σ)).isLt
  have hp : ((topImage σ : Fin (n + 2)) : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp (topImage σ).isLt
  apply braid_step
  rcases Fin.lt_or_le ((topImage (restPerm σ)).castSucc) (topImage σ) with h | h
  · have hlt : ((topImage (restPerm σ) : Fin (n + 1)) : ℕ) < ((topImage σ : Fin (n + 2)) : ℕ) := by
      simpa [Fin.lt_def] using h
    have e1 := topImage_mul_topSwap_val_of_lt σ h
    have e2 := topImage_restPerm_mul_topSwap_val_of_lt σ h
    left; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have hle : ((topImage σ : Fin (n + 2)) : ℕ) ≤ ((topImage (restPerm σ) : Fin (n + 1)) : ℕ) := by
      simpa [Fin.le_def] using h
    have e1 := topImage_mul_topSwap_val_of_le σ h
    have e2 := topImage_restPerm_mul_topSwap_val_of_le σ h
    right; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Functoriality** of the permutation action on coloured words. -/
theorem permMor_mul : ∀ (n : ℕ) (w : Wd L n) (σ τ : Perm (Fin n)),
    permMor S n w (σ * τ) = permMor S n w τ ≫ permMor S n (Wd.tgt n w τ) σ ≫
      castW V (Wd.tgt_mul n w σ τ) := by
  intro n
  induction n with
  | zero => intro w σ τ; simp [permMor]
  | succ n' ih =>
    match n' with
    | 0 =>
      intro w σ τ
      have h1 : ∀ ρ : Perm (Fin (0 + 1)), ρ = 1 := fun ρ => Equiv.ext fun x => Fin.ext (by omega)
      obtain rfl := h1 σ
      obtain rfl := h1 τ
      rw [permMor_congr_perm S w (mul_one 1), permMor_one, permMor_one]
      simp
    | n'' + 1 =>
      have hgen : ∀ (i : Fin (n'' + 1)) (u : Wd L (n'' + 2)) (ρ : Perm (Fin (n'' + 2))),
          permMor S (n'' + 2) u (ρ * Equiv.swap i.castSucc i.succ) =
            permMor S (n'' + 2) u (Equiv.swap i.castSucc i.succ) ≫
              permMor S (n'' + 2) (Wd.tgt (n'' + 2) u (Equiv.swap i.castSucc i.succ)) ρ ≫
                castW V (Wd.tgt_mul (n'' + 2) u ρ _) := by
        intro i
        induction i using Fin.lastCases with
        | last =>
          intro u ρ
          have e : Equiv.swap (Fin.castSucc (Fin.last n'')) (Fin.last n'').succ =
              (topSwap : Perm (Fin (n'' + 2))) := by rw [topSwap, Fin.succ_last]
          rw [e]
          exact permMor_mul_topSwap S n'' u ρ
        | cast j =>
          intro u ρ
          rw [swap_castSucc_succ_castSucc j]
          exact permMor_mul_extPerm S (n'' + 1) ih u ρ _
      have key : ∀ τ : Perm (Fin (n'' + 2)),
          τ ∈ Submonoid.closure (Set.range fun i : Fin (n'' + 1) => Equiv.swap i.castSucc i.succ) →
          ∀ (u : Wd L (n'' + 2)) (σ : Perm (Fin (n'' + 2))),
            permMor S (n'' + 2) u (σ * τ) = permMor S (n'' + 2) u τ ≫
              permMor S (n'' + 2) (Wd.tgt (n'' + 2) u τ) σ ≫ castW V (Wd.tgt_mul (n'' + 2) u σ τ) := by
        intro τ hτ
        induction hτ using Submonoid.closure_induction_left with
        | one =>
          intro u σ
          rw [permMor_congr_perm S u (mul_one σ), permMor_one,
            permMor_congr_word S (Wd.tgt_one (n'' + 2) u) σ]
          simp
        | mul_left g hg τ' hτ' ihτ' =>
          obtain ⟨i, rfl⟩ := hg
          intro u σ
          rw [permMor_congr_perm S u (mul_assoc σ _ τ').symm, ihτ' u (σ * _), hgen i _ σ,
            ihτ' u (Equiv.swap _ _),
            permMor_congr_word S (Wd.tgt_mul (n'' + 2) u (Equiv.swap i.castSucc i.succ) τ').symm σ]
          simp
      intro w σ τ
      exact key τ (by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial) w σ

end SymPlGH.Tensor.Symmetry
