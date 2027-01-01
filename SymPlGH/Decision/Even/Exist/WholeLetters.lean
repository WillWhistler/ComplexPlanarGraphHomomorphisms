module

public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.Degree.DegreeTwo
public import SymPlGH.Even.Direct.StringVectors
public import SymPlGH.Even.Direct.DualWordPath
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.WordProjections
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.HostChain
public import SymPlGH.Decision.Even.CertWords

/-!
# Whole letters: words of table letters read as single letters

Theorem 42.1, test 2 (the whole letters, field packets and bank letters are based at
one by Section 14. All interior path changes occur inside these letters), with Section 14 (an old word
is a packet with the ordered passages of its letters). A word `wl x` of table letters is one letter of dimension the
product of the dimensions of its letters (`wholeDim`), an index being the flat index of an assignment (`unflat` reads
the digits back). Its blocks are the blocks of the passage of the word, the dual orientation carrying the mates
(`wholeBlocks`). A word of whole letters expands into a word of table letters (`expandW`, `expandI`), and:

* `wholeBlocks_word`: the block of a word of whole letters is the block of its expansion;
* `sumOver_whole`: a sum over the assignments of a word of whole letters is the sum over its expansion;
* `isNaturalState_whole`, `isNaturalMap_whole`: natural states and maps on expansions are natural on whole words;
* `magicBlocks_whole`: whole letters of words of magic letters are magic;
* `letterCube_whole`: a word with the cube between two crossings is a whole letter with that cube.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Even.Cert SymPlGH.Record.Direct SymPlGH.NativeOwner
open scoped BigOperators

/-! ### The digits of a flat index -/

/-- **The digits of a flat index**, the inverse of `flatOf`. -/
def unflat : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _ :: ds, r => r / ds.prod :: unflat ds (r % ds.prod)

/-- Unflattening an index along a dimension list gives one entry per dimension. -/
theorem length_unflat : ∀ (ds : List ℕ) (r : ℕ), (unflat ds r).length = ds.length
  | [], _ => rfl
  | _ :: ds, r => by simp [unflat, length_unflat ds]

/-- Unflattening the flat index of a list of entries below the dimensions gives the list back. -/
theorem unflat_flatOf : ∀ {ds y : List ℕ}, List.Forall₂ (fun d a => a < d) ds y → unflat ds (flatOf ds y) = y
  | [], [], _ => rfl
  | d :: ds, a :: y, .cons _ h => by
    have hf := flatOf_lt h
    have hp : 0 < ds.prod := by omega
    simp only [unflat, flatOf]
    have e1 : (a * ds.prod + flatOf ds y) / ds.prod = a := by
      rw [show a * ds.prod + flatOf ds y = ds.prod * a + flatOf ds y by ring, Nat.mul_add_div hp,
        Nat.div_eq_of_lt hf, add_zero]
    have e2 : (a * ds.prod + flatOf ds y) % ds.prod = flatOf ds y := by
      rw [show a * ds.prod + flatOf ds y = ds.prod * a + flatOf ds y by ring, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hf]
    rw [e1, e2, unflat_flatOf h]

/-- Unflattening an index below the product of the dimensions gives entries below the dimensions. -/
theorem unflat_valid : ∀ (ds : List ℕ) (r : ℕ), r < ds.prod → List.Forall₂ (fun d a => a < d) ds (unflat ds r)
  | [], _, _ => .nil
  | d :: ds, r, h => by
    have hp : 0 < ds.prod := by
      rcases Nat.eq_zero_or_pos ds.prod with h0 | h0
      · simp [List.prod_cons, h0] at h
      · exact h0
    refine .cons ?_ (unflat_valid ds _ (Nat.mod_lt _ hp))
    rw [Nat.div_lt_iff_lt_mul hp]
    simpa [List.prod_cons, mul_comm] using h

/-- Flattening the unflattening of an index below the product gives the index back. -/
theorem flatOf_unflat : ∀ (ds : List ℕ) (r : ℕ), r < ds.prod → flatOf ds (unflat ds r) = r
  | [], r, h => by simp at h; simp [flatOf]; omega
  | d :: ds, r, h => by
    have hp : 0 < ds.prod := by
      rcases Nat.eq_zero_or_pos ds.prod with h0 | h0
      · simp [List.prod_cons, h0] at h
      · exact h0
    simp only [unflat, flatOf]
    rw [flatOf_unflat ds _ (Nat.mod_lt _ hp)]
    exact Nat.div_add_mod' r _

/-- Unflattening is injective below the product of the dimensions. -/
theorem unflat_inj {ds : List ℕ} {r r' : ℕ} (h : r < ds.prod) (h' : r' < ds.prod) (e : unflat ds r = unflat ds r') :
    r = r' := by
  rw [← flatOf_unflat ds r h, ← flatOf_unflat ds r' h', e]

/-- A list of entries below the dimensions of a word is a valid assignment. -/
theorem valid_of_forall₂ {dim : ℕ → ℕ} : ∀ {W : Word} {y : List ℕ}, List.Forall₂ (fun d a => a < d) (dimsOf dim W) y →
    Valid dim W y
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, .cons h hs => List.Forall₂.cons h (valid_of_forall₂ hs)

/-- Unflattening an index below the product of the dimensions of a word gives a valid assignment. -/
theorem valid_unflat {dim : ℕ → ℕ} {W : Word} {r : ℕ} (h : r < (dimsOf dim W).prod) :
    Valid dim W (unflat (dimsOf dim W) r) :=
  valid_of_forall₂ (unflat_valid _ r h)

/-- A sum over `range (m n)` is the double sum over `i < m` and `j < n` at `i n + j`. -/
theorem sum_range_mul' {M : Type} [AddCommMonoid M] (m n : ℕ) (f : ℕ → M) :
    ∑ z ∈ Finset.range (m * n), f z = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **A sum over the assignments of a word is a sum over the flat indices**, read back by their digits. -/
theorem sumOver_eq_unflat {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) :
    ∀ (W : Word) (F : List ℕ → M),
      sumOver dim W F = ∑ r ∈ Finset.range (dimsOf dim W).prod, F (unflat (dimsOf dim W) r)
  | [], F => by simp [sumOver, dimsOf, unflat]
  | x :: W, F => by
    simp only [sumOver, dimsOf, List.map_cons, List.prod_cons]
    rw [sum_range_mul', ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (List.map (fun x => dim x.1) W).prod,
      F (unflat (dim x.1 :: List.map (fun x => dim x.1) W) (i * (List.map (fun x => dim x.1) W).prod + j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ih := sumOver_eq_unflat dim W (fun l => F (i.val :: l))
    simp only [dimsOf] at ih
    rw [ih]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have hp : 0 < (List.map (fun x => dim x.1) W).prod := by omega
    congr 1
    simp only [unflat]
    rw [show i.val * (List.map (fun x => dim x.1) W).prod + j = (List.map (fun x => dim x.1) W).prod * i.val + j by
      ring, Nat.mul_add_div hp, Nat.div_eq_of_lt hj', add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']

/-! ### Whole letters -/

section Whole

variable {K : Type} [CommRing K] (dimE : ℕ → ℕ) (wl : ℕ → Word) (n : ℕ)

/-- **The dimension of a whole letter**: the product of the dimensions of the letters of its word. -/
def wholeDim (x : ℕ) : ℕ := (dimsOf dimE (wl x)).prod

/-- The word of an oriented whole letter: the word of the letter, or its genuine dual. -/
def wholeWord (a : Letter) : Word := if a.2 then WordNode.dualWord (wl a.1) else wl a.1

/-- The assignment of the word of an oriented whole letter at an index of the letter. -/
def wholeIdx (a : Letter) (i : ℕ) : List ℕ :=
  if a.2 then (unflat (dimsOf dimE (wl a.1)) i).reverse else unflat (dimsOf dimE (wl a.1)) i

/-- **The blocks of the whole letters**: the blocks of the passage of the word, the mates on the dual
orientation. -/
def wholeBlocks (h : Blocks K) : Blocks K := fun a j i x y =>
  if a.2 then wordBlock n h (wl a.1) i j (unflat (dimsOf dimE (wl a.1)) y) (unflat (dimsOf dimE (wl a.1)) x)
  else wordBlock n h (wl a.1) j i (unflat (dimsOf dimE (wl a.1)) x) (unflat (dimsOf dimE (wl a.1)) y)

/-- **The expansion of a word of whole letters** into a word of table letters. -/
def expandW : Word → Word
  | [] => []
  | a :: C => wholeWord wl a ++ expandW C

/-- The expansion of an assignment of a word of whole letters. -/
def expandI : Word → List ℕ → List ℕ
  | a :: C, i :: A => wholeIdx dimE wl a i ++ expandI C A
  | _, _ => []

variable {dimE wl n}

/-- The sum over the flat indices of a word is the sum over its index lists. -/
theorem sum_unflat_eq_sumOver {M : Type} [AddCommMonoid M] (W : Word) (F : List ℕ → M) :
    ∑ c : Fin (dimsOf dimE W).prod, F (unflat (dimsOf dimE W) c.val) = sumOver dimE W F := by
  rw [sumOver_eq_unflat dimE W F, Fin.sum_univ_eq_sum_range (fun c => F (unflat (dimsOf dimE W) c))]

/-- The sum over the whole dimension of a letter is the sum over the assignments of its whole word. -/
theorem sum_whole_eq_sumOver {M : Type} [AddCommMonoid M] (x : ℕ) (F : List ℕ → M) :
    ∑ c : Fin (wholeDim dimE wl x), F (unflat (dimsOf dimE (wl x)) c.val) = sumOver dimE (wl x) F :=
  sum_unflat_eq_sumOver (wl x) F

/-- The whole index of a letter has the length of its whole word. -/
theorem length_wholeIdx (a : Letter) (i : ℕ) : (wholeIdx dimE wl a i).length = (wholeWord wl a).length := by
  obtain ⟨x, _ | _⟩ := a <;> simp [wholeIdx, wholeWord, length_unflat, dimsOf, WordNode.dualWord]

/-- The expanded index of a word has the length of its expanded word. -/
theorem length_expandI : ∀ (C : Word) (A : List ℕ), A.length = C.length →
    (expandI dimE wl C A).length = (expandW wl C).length
  | [], [], _ => rfl
  | a :: C, i :: A, h => by
    simp only [expandI, expandW, List.length_append, length_wholeIdx, length_expandI C A (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The block of one oriented whole letter is the block of its word**, given the mates of the letters of
the word. -/
theorem wholeBlocks_letter (h : Blocks K) (a : Letter)
    (mate : ∀ x ∈ wl a.1, ∀ j i u v, h (x.1, !x.2) j i u v = h x i j v u) {j i : ℕ} (hj : j < n) (hi : i < n)
    (x y : ℕ) :
    wholeBlocks dimE wl n h a j i x y = wordBlock n h (wholeWord wl a) j i (wholeIdx dimE wl a x) (wholeIdx dimE wl a y) := by
  obtain ⟨c, _ | _⟩ := a
  · simp only [wholeBlocks, wholeWord, wholeIdx, Bool.false_eq_true, ↓reduceIte]
  · simp only [wholeBlocks, wholeWord, wholeIdx, ↓reduceIte]
    rw [wordBlock_dualWord n h (wl c) mate j i _ _ hj hi (by simp [length_unflat, dimsOf])
      (by simp [length_unflat, dimsOf])]

/-- **The block of a word of whole letters is the block of its expansion.** -/
theorem wholeBlocks_word (h : Blocks K)
    (mate : ∀ c, ∀ x ∈ wl c, ∀ j i u v, h (x.1, !x.2) j i u v = h x i j v u) :
    ∀ (C : Word) (j i : ℕ) (A' A : List ℕ), j < n → i < n → A'.length = C.length → A.length = C.length →
      wordBlock n (wholeBlocks dimE wl n h) C j i A' A =
        wordBlock n h (expandW wl C) j i (expandI dimE wl C A') (expandI dimE wl C A)
  | [], j, i, A', A, _, _, l', l => by
    rw [List.eq_nil_of_length_eq_zero l', List.eq_nil_of_length_eq_zero l]
    rfl
  | a :: C, j, i, A', A, hj, hi, l', l => by
    obtain ⟨a', A', rfl⟩ : ∃ a' r, A' = a' :: r := by
      cases A' with
      | nil => simp at l'
      | cons a' r => exact ⟨a', r, rfl⟩
    obtain ⟨b, A, rfl⟩ : ∃ b r, A = b :: r := by
      cases A with
      | nil => simp at l
      | cons b r => exact ⟨b, r, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at l' l
    simp only [wordBlock, expandW, expandI]
    rw [wordBlock_append n h (expandW wl C) j _ _ (wholeWord wl a) i _ _ hi (length_wholeIdx a a')
      (length_wholeIdx a b)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wholeBlocks_letter h a (mate a.1) k.isLt hi, wholeBlocks_word h mate C j k.val A' A hj k.isLt l' l]

/-- A sum over the indices of one oriented whole letter is the sum over the assignments of its word. -/
theorem sum_whole_letter {M : Type} [AddCommMonoid M] (a : Letter) (F : List ℕ → M) :
    ∑ x : Fin (wholeDim dimE wl a.1), F (wholeIdx dimE wl a x.val) = sumOver dimE (wholeWord wl a) F := by
  obtain ⟨c, _ | _⟩ := a
  · exact sum_whole_eq_sumOver c F
  · show ∑ x : Fin (wholeDim dimE wl c), F (unflat (dimsOf dimE (wl c)) x.val).reverse =
      sumOver dimE (WordNode.dualWord (wl c)) F
    rw [sumOver_dualWord]
    exact sum_whole_eq_sumOver c (fun x => F x.reverse)

/-- **A sum over the assignments of a word of whole letters is the sum over its expansion.** -/
theorem sumOver_whole {M : Type} [AddCommMonoid M] :
    ∀ (C : Word) (g : List ℕ → M),
      sumOver (wholeDim dimE wl) C (fun A => g (expandI dimE wl C A)) = sumOver dimE (expandW wl C) g
  | [], g => rfl
  | a :: C, g => by
    simp only [sumOver, expandI, expandW]
    rw [sumOver_append_word]
    rw [← sum_whole_letter a (fun y => sumOver dimE (expandW wl C) (fun z => g (y ++ z)))]
    exact Finset.sum_congr rfl fun x _ => sumOver_whole C (fun z => g (wholeIdx dimE wl a x.val ++ z))

/-- **The expansion of a valid assignment is valid.** -/
theorem valid_expandI : ∀ {C : Word} {A : List ℕ}, Valid (wholeDim dimE wl) C A →
    Valid dimE (expandW wl C) (expandI dimE wl C A)
  | [], [], _ => List.Forall₂.nil
  | a :: C, i :: A, .cons hi hA => by
    simp only [expandI, expandW]
    refine List.rel_append ?_ (valid_expandI hA)
    have hv := valid_unflat (dim := dimE) (W := wl a.1) hi
    obtain ⟨c, _ | _⟩ := a
    · exact hv
    · exact valid_dualWord_reverse hv

/-- **A natural state on the expansion is natural on the word of whole letters.** -/
theorem isNaturalState_whole (h : Blocks K)
    (mate : ∀ c, ∀ x ∈ wl c, ∀ j i u v, h (x.1, !x.2) j i u v = h x i j v u) (C : Word) (t : List ℕ → K)
    (nat : IsNaturalState dimE n h (expandW wl C) t) :
    IsNaturalState (wholeDim dimE wl) n (wholeBlocks dimE wl n h) C (fun A => t (expandI dimE wl C A)) := by
  intro i j hi hj y' vy'
  rw [sumOver_congr _ C fun y vy => by
    rw [wholeBlocks_word h mate C j i y' y hj hi (valid_length vy') (valid_length vy)]]
  rw [sumOver_whole C (fun z => wordBlock n h (expandW wl C) j i (expandI dimE wl C y') z * t z)]
  exact nat i j hi hj _ (valid_expandI vy')

/-- **A natural map between expansions is natural between the words of whole letters.** -/
theorem isNaturalMap_whole (h : Blocks K)
    (mate : ∀ c, ∀ x ∈ wl c, ∀ j i u v, h (x.1, !x.2) j i u v = h x i j v u) (X Y : Word)
    (f : List ℕ → List ℕ → K) (nat : IsNaturalMap dimE n h (expandW wl X) (expandW wl Y) f) :
    IsNaturalMap (wholeDim dimE wl) n (wholeBlocks dimE wl n h) X Y
      (fun B A => f (expandI dimE wl Y B) (expandI dimE wl X A)) := by
  intro i j hi hj y' x vy' vx
  rw [sumOver_congr _ Y fun y vy => by
    rw [wholeBlocks_word h mate Y j i y' y hj hi (valid_length vy') (valid_length vy)]]
  rw [sumOver_congr _ X fun x' vx' => by
    rw [wholeBlocks_word h mate X j i x' x hj hi (valid_length vx') (valid_length vx)]]
  rw [sumOver_whole Y (fun z => wordBlock n h (expandW wl Y) j i (expandI dimE wl Y y') z * f z (expandI dimE wl X x)),
    sumOver_whole X (fun z => f (expandI dimE wl Y y') z * wordBlock n h (expandW wl X) j i z (expandI dimE wl X x))]
  exact nat i j hi hj _ _ (valid_expandI vy') (valid_expandI vx)

end Whole

/-! ### Magic laws and cubes of whole letters -/

section Magic

variable {K : Type} [CommRing K] [StarRing K] {dimE : ℕ → ℕ} {wl : ℕ → Word} {n : ℕ} {lettersE : List ℕ}
  {h : Blocks K}


/-- **Whole letters of words of magic letters are magic.** -/
theorem magicBlocks_whole (M : MagicBlocks dimE lettersE n h) (lettersC : List ℕ)
    (old : ∀ x ∈ lettersC, MagicBlocks.OnWord lettersE (wl x)) :
    MagicBlocks (wholeDim dimE wl) lettersC n (wholeBlocks dimE wl n h) where
  idempotent a ha j i hj hi x y hx hy := by
    obtain ⟨c, _ | _⟩ := a
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_orthogonal (wl c) (old c ha) i j j hi _ _ vx vy
      simp only [MagicBlocks.block, ite_true, ← sum_whole_eq_sumOver] at e
      simpa only [wholeBlocks, Bool.false_eq_true, ↓reduceIte] using e
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_orthogonal (wl c) (old c ha) j i i hj _ _ vy vx
      simp only [MagicBlocks.block, ite_true, ← sum_whole_eq_sumOver] at e
      simp only [wholeBlocks, ↓reduceIte]
      rw [← e]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  selfAdjoint a ha j i x y := by
    obtain ⟨c, _ | _⟩ := a
    · simp only [wholeBlocks, Bool.false_eq_true, ↓reduceIte]
      exact wordBlock_star M (wl c) (old c ha) j i _ _
    · simp only [wholeBlocks, ↓reduceIte]
      exact wordBlock_star M (wl c) (old c ha) i j _ _
  orthogonal a ha j k i hj hk hi hjk x y hx hy := by
    obtain ⟨c, _ | _⟩ := a
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_orthogonal (wl c) (old c ha) i j k hi _ _ vx vy
      simp only [MagicBlocks.block, hjk, ite_false, ← sum_whole_eq_sumOver] at e
      simpa only [wholeBlocks, Bool.false_eq_true, ↓reduceIte] using e
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_rowOrthogonal (wl c) (old c ha) i k j hk hj _ _ vy vx
      simp only [MagicBlocks.block, Ne.symm hjk, ite_false, ← sum_whole_eq_sumOver] at e
      simp only [wholeBlocks, ↓reduceIte]
      rw [← e]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rowOrthogonal a ha j i k hj hi hk x y hx hy := by
    obtain ⟨c, _ | _⟩ := a
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_rowOrthogonal (wl c) (old c ha) j i k hi hk _ _ vx vy
      simp only [MagicBlocks.block, ← sum_whole_eq_sumOver] at e
      simpa only [wholeBlocks, Bool.false_eq_true, ↓reduceIte] using e
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_orthogonal (wl c) (old c ha) j k i hj _ _ vy vx
      simp only [MagicBlocks.block, ← sum_whole_eq_sumOver] at e
      simp only [wholeBlocks, ↓reduceIte]
      rw [Finset.sum_congr rfl fun c _ => mul_comm _ _, e]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
  column a ha i hi x y hx hy := by
    obtain ⟨c, _ | _⟩ := a
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_column (wl c) (old c ha) i hi _ _ vx vy
      simp only [MagicBlocks.block] at e
      simp only [wholeBlocks, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : unflat (dimsOf dimE (wl c)) x ≠ unflat (dimsOf dimE (wl c)) y :=
          fun h' => hxy (unflat_inj hx hy h')
        simp [hxy, this]
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_row (wl c) (old c ha) i hi _ _ vy vx
      simp only [MagicBlocks.block] at e
      simp only [wholeBlocks, ↓reduceIte]
      rw [e]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : unflat (dimsOf dimE (wl c)) y ≠ unflat (dimsOf dimE (wl c)) x :=
          fun h' => hxy (unflat_inj hy hx h').symm
        simp [hxy, this]
  row a ha j hj x y hx hy := by
    obtain ⟨c, _ | _⟩ := a
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_row (wl c) (old c ha) j hj _ _ vx vy
      simp only [MagicBlocks.block] at e
      simp only [wholeBlocks, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : unflat (dimsOf dimE (wl c)) x ≠ unflat (dimsOf dimE (wl c)) y :=
          fun h' => hxy (unflat_inj hx hy h')
        simp [hxy, this]
    · have vx := valid_unflat (dim := dimE) (W := wl c) hx
      have vy := valid_unflat (dim := dimE) (W := wl c) hy
      have e := M.wordBlock_column (wl c) (old c ha) j hj _ _ vy vx
      simp only [MagicBlocks.block] at e
      simp only [wholeBlocks, ↓reduceIte]
      rw [e]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : unflat (dimsOf dimE (wl c)) y ≠ unflat (dimsOf dimE (wl c)) x :=
          fun h' => hxy (unflat_inj hy hx h').symm
        simp [hxy, this]

end Magic

section Cube

variable {K : Type} [CommRing K] {dimE : ℕ → ℕ} {wl : ℕ → Word} {n : ℕ} {hL hR : Blocks K}

/-- **A word with the cube between two crossings is a whole letter with that cube** (Theorem 14.1). -/
theorem letterCube_whole {x : ℕ} {σa σb : ℕ → ℕ → ℕ → ℕ → K} (hc : WordCube dimE n hL hR (wl x) σa σb) :
    LetterCube (wholeDim dimE wl) n (wholeBlocks dimE wl n hL) (wholeBlocks dimE wl n hR) (x, false) σa σb := by
  intro y x' k l i j hi hj
  have vi := valid_unflat (dim := dimE) (W := wl x) hi
  have vj := valid_unflat (dim := dimE) (W := wl x) hj
  have e := hc y x' k l _ _ vi vj
  unfold wmul at e
  simp only [← sum_whole_eq_sumOver] at e
  unfold wholeBlocks
  simp only [Bool.false_eq_true, ite_false]
  exact e

end Cube

end SymPlGH.Decision.Even.Exist
