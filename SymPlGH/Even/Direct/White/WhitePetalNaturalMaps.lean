module

public import SymPlGH.Decision.Even.PlaneMaps
public import SymPlGH.Even.Direct.ExprNaturality
public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.EntranceVacuumCoupons
public import SymPlGH.Even.Direct.Table.TableOldCoupons

/-!
# The natural states of a passage are plane maps

Section 14 (body fusion: every piece is natural for both physical passages,
and so is every tensor and composite of them). The passage of a
strand through the old letters is extended by the trivial passage `[j = i] I` through every other letter
(`extendBlocks`). The extended blocks are a magic array on every letter, with the mates (`MagicBlocks.extend`,
`extendBlocks_mate`); on a word of old letters they are the blocks of the passage (`wordBlock_extendBlocks`).

The states natural for a passage contain zero and the unit and are closed under juxtaposition
(`isNaturalState_juxt`), the cup of a word (`isNaturalState_cup`), the cap of a word with its dual at any position
(`isNaturalState_cap`, the composite of the state with the genuine cap, `MagicBlocks.cap_natural`) and the rotation of
the word by a block (`isNaturalState_rotate`). The rotation is the identity `(I ⊗ h^V_{c a}) t = (h^U_{a c} ⊗ I) t` of a
natural state `t` of `U V`, read off its naturality by the orthogonality of the blocks of one column and the
resolution of the identity by every row; the rotated state is then natural by the same two laws. So the states
natural for the extended passage are plane maps (`naturalPlaneMaps`). The disk maps `isNaturalMap_feed` and
`isNaturalMap_bendTail` of the white bigon (Theorem 14.10) are the juxtaposition followed by a cap, and the cap, of this
family.

* `extendBlocks`, `MagicBlocks.extend`, `extendBlocks_mate`, `wordBlock_extendBlocks`.
* `isNaturalState_of_map`, `isNaturalState_unit`, `isNaturalState_juxt`, `isNaturalState_cup`,
  `isNaturalState_cap`, `isNaturalState_swap`, `isNaturalState_rotate`, `isNaturalState_extend_iff`.
* `naturalPlaneMaps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Extend

variable {K : Type} [CommRing K]

/-- **The passage extended by the trivial passage** (Theorem 14.1): the blocks `h` on the listed letters, the trivial
block `[j = i] I` on every other letter. -/
def extendBlocks (letters : List ℕ) (h : Blocks K) : Blocks K := fun x j i a b =>
  if x.1 ∈ letters then h x j i a b else if j = i ∧ a = b then 1 else 0

/-- Extending the blocks keeps the blocks of the given letters. -/
theorem extendBlocks_of_mem {letters : List ℕ} {h : Blocks K} {x : Letter} (hx : x.1 ∈ letters) :
    extendBlocks letters h x = h x := by
  funext j i a b
  simp [extendBlocks, hx]

/-- Extending the blocks gives the delta outside the given letters. -/
theorem extendBlocks_of_not_mem {letters : List ℕ} {h : Blocks K} {x : Letter} (hx : x.1 ∉ letters)
    (j i a b : ℕ) : extendBlocks letters h x j i a b = if j = i ∧ a = b then 1 else 0 := by
  simp [extendBlocks, hx]

/-- **On a word of the listed letters the extended passage is the passage.** -/
theorem wordBlock_extendBlocks (letters : List ℕ) (h : Blocks K) (n : ℕ) :
    ∀ W : Word, (∀ x ∈ W, x.1 ∈ letters) → wordBlock n (extendBlocks letters h) W = wordBlock n h W
  | [], _ => by
      funext j i y' y
      rcases y' with _ | ⟨a', y'⟩ <;> rcases y with _ | ⟨a, y⟩ <;> rfl
  | x :: W, old => by
      have ih := wordBlock_extendBlocks letters h n W fun y hy => old y (List.mem_cons_of_mem x hy)
      have hx := extendBlocks_of_mem (h := h) (old x List.mem_cons_self)
      funext j i y' y
      rcases y' with _ | ⟨a', y'⟩ <;> rcases y with _ | ⟨a, y⟩
      · rfl
      · rfl
      · rfl
      · simp only [wordBlock, ih, hx]

/-- The mates of the extended passage. -/
theorem extendBlocks_mate {letters : List ℕ} {h : Blocks K}
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) (x : Letter) (j i a b : ℕ) :
    extendBlocks letters h (x.1,!x.2) j i a b = extendBlocks letters h x i j b a := by
  by_cases hx : x.1 ∈ letters
  · simp only [extendBlocks, hx, ite_true]
    exact mate x hx j i a b
  · simp only [extendBlocks, hx, ite_false]
    by_cases e : j = i ∧ a = b
    · rw [ite_eq_left e, ite_eq_left ⟨e.1.symm, e.2.symm⟩]
    · rw [ite_eq_right e, ite_eq_right fun e' => e ⟨e'.1.symm, e'.2.symm⟩]

/-- Summing a product of two deltas gives a delta. -/
theorem sum_fin_delta_mul_delta {N : ℕ} (a b : ℕ) (ha : a < N) :
    ∑ c : Fin N, (if a = c.val then (1 : K) else 0) * (if c.val = b then 1 else 0) = if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single ⟨a,ha⟩]
  · simp
  · intro c _ hc
    have : a ≠ c.val := fun e => hc (Fin.ext e.symm)
    simp [this]
  · simp

/-- Summing a delta with a side condition gives the side condition. -/
theorem sum_fin_ite_eq {N : ℕ} (i : ℕ) (hi : i < N) (P : Prop) [Decidable P] :
    ∑ j : Fin N, (if j.val = i ∧ P then (1 : K) else 0) = if P then 1 else 0 := by
  rw [Finset.sum_eq_single ⟨i,hi⟩]
  · simp
  · intro j _ hj
    have : j.val ≠ i := fun e => hj (Fin.ext e)
    simp [this]
  · simp

/-- Summing a delta with a side condition gives the side condition. -/
theorem sum_fin_ite_eq' {N : ℕ} (j : ℕ) (hj : j < N) (P : Prop) [Decidable P] :
    ∑ i : Fin N, (if j = i.val ∧ P then (1 : K) else 0) = if P then 1 else 0 := by
  rw [Finset.sum_eq_single ⟨j,hj⟩]
  · simp
  · intro i _ hi
    have : j ≠ i.val := fun e => hi (Fin.ext e.symm)
    simp [this]
  · simp

variable [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **The extended passage is a magic array on every letter** (the trivial block `[j = i] I` is one). -/
theorem MagicBlocks.extend (M : MagicBlocks dim letters n h) (L : List ℕ) :
    MagicBlocks dim L n (extendBlocks letters h) where
  idempotent x _ j i hj hi a b ha hb := by
    by_cases hx : x.1 ∈ letters
    · simp only [extendBlocks_of_mem hx]
      exact M.idempotent x hx j i hj hi a b ha hb
    · simp only [extendBlocks_of_not_mem hx]
      by_cases e : j = i
      · simp only [e, true_and]
        exact sum_fin_delta_mul_delta a b ha
      · simp [e]
  selfAdjoint x _ j i a b := by
    by_cases hx : x.1 ∈ letters
    · simp only [extendBlocks_of_mem hx]
      exact M.selfAdjoint x hx j i a b
    · simp only [extendBlocks_of_not_mem hx]
      by_cases e : j = i ∧ a = b
      · rw [ite_eq_left e, ite_eq_left ⟨e.1,e.2.symm⟩, star_one]
      · rw [ite_eq_right e, ite_eq_right fun e' => e ⟨e'.1,e'.2.symm⟩, star_zero]
  orthogonal x _ j k i hj hk hi jk a b ha hb := by
    by_cases hx : x.1 ∈ letters
    · simp only [extendBlocks_of_mem hx]
      exact M.orthogonal x hx j k i hj hk hi jk a b ha hb
    · simp only [extendBlocks_of_not_mem hx]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases e : j = i
      · have : ¬(k = i ∧ c.val = b) := fun e' => jk (e.trans e'.1.symm)
        rw [ite_eq_right this, mul_zero]
      · have : ¬(j = i ∧ a = c.val) := fun e' => e e'.1
        rw [ite_eq_right this, zero_mul]
  rowOrthogonal x _ j i k hj hi hk a b ha hb := by
    by_cases hx : x.1 ∈ letters
    · simp only [extendBlocks_of_mem hx]
      exact M.rowOrthogonal x hx j i k hj hi hk a b ha hb
    · simp only [extendBlocks_of_not_mem hx]
      by_cases e₁ : j = i
      · by_cases e₂ : j = k
        · subst e₁
          subst e₂
          simp only [true_and, ite_true]
          exact sum_fin_delta_mul_delta a b ha
        · have ik : i ≠ k := fun e => e₂ (e₁.trans e)
          rw [ite_eq_right ik]
          refine Finset.sum_eq_zero fun c _ => ?_
          have : ¬(j = k ∧ c.val = b) := fun e' => e₂ e'.1
          rw [ite_eq_right this, mul_zero]
      · have z : ∑ c : Fin (dim x.1), (if j = i ∧ a = c.val then (1 : K) else 0) *
            (if j = k ∧ c.val = b then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          have : ¬(j = i ∧ a = c.val) := fun e' => e₁ e'.1
          rw [ite_eq_right this, zero_mul]
        rw [z]
        by_cases ik : i = k
        · rw [ite_eq_left ik, ite_eq_right fun e' => e₁ e'.1]
        · rw [ite_eq_right ik]
  column x _ i hi a b ha hb := by
    by_cases hx : x.1 ∈ letters
    · simp only [extendBlocks_of_mem hx]
      exact M.column x hx i hi a b ha hb
    · simp only [extendBlocks_of_not_mem hx]
      exact sum_fin_ite_eq i hi (a = b)
  row x _ j hj a b ha hb := by
    by_cases hx : x.1 ∈ letters
    · simp only [extendBlocks_of_mem hx]
      exact M.row x hx j hj a b ha hb
    · simp only [extendBlocks_of_not_mem hx]
      exact sum_fin_ite_eq' j hj (a = b)

end Extend

section States

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- The sum of zero over a word is zero. -/
theorem sumOver_zero_fn (W : Word) : sumOver dim W (fun _ => (0 : K)) = 0 := by
  have := sumOver_mul_left dim W (0 : K) (fun _ => 0)
  simpa using this

/-- A natural map from the empty word is a natural state. -/
theorem isNaturalState_of_map {Y : Word} {f : List ℕ → List ℕ → K} (nat : IsNaturalMap dim n h [] Y f) :
    IsNaturalState dim n h Y (fun y => f y []) := by
  intro i j hi hj y' vy
  rw [nat i j hi hj y' [] vy List.Forall₂.nil]
  simp only [sumOver, wordBlock]
  by_cases ji : j = i <;> simp [ji]

/-- The unit on the empty word is natural. -/
theorem isNaturalState_unit : IsNaturalState dim n h [] (fun _ => (1 : K)) := by
  intro i j _ _ y' vy
  cases vy
  simp only [sumOver, wordBlock]
  by_cases ji : j = i <;> simp [ji]

/-- **Juxtaposed natural states are natural** (Theorem 14.1). -/
theorem isNaturalState_juxt {U V : Word} {t s : List ℕ → K} (nt : IsNaturalState dim n h U t)
    (ns : IsNaturalState dim n h V s) :
    IsNaturalState dim n h (U ++ V) (fun l => t (l.take U.length) * s (l.drop U.length)) := by
  have m := isNaturalMap_tensor (isNaturalMap_ofState (f := fun y (_ : List ℕ) => t y) nt)
    (isNaturalMap_ofState (f := fun y (_ : List ℕ) => s y) ns)
  rw [List.nil_append] at m
  exact isNaturalState_of_map (f := fun o _ => t (o.take U.length) * s (o.drop U.length)) m

end States

section Plane

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
  (M : MagicBlocks dim letters n h)

include M in
/-- **The cup of a word is natural** (Theorem 14.1), for a passage whose dual letters carry the mates. -/
theorem isNaturalState_cup (Y : Word) (old : MagicBlocks.OnWord letters Y)
    (mate : ∀ x ∈ Y, ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) :
    IsNaturalState dim n h (Y ++ WordNode.dualWord Y)
      (fun l => if l.drop Y.length = (l.take Y.length).reverse then (1 : K) else 0) := by
  intro i j hi hj y' vy'
  rw [M.cup_natural Y old mate i j hi hj y' vy']
  by_cases ji : j = i <;> simp [ji]

include M in
/-- **The cap of a word with its dual is natural at any position** (Theorem 14.1): the state composed with the
genuine cap of `Y` on its letters `Y Y^∨`, identities on the rest. -/
theorem isNaturalState_cap {u Y v : Word} (old : MagicBlocks.OnWord letters Y)
    (mate : ∀ x : Letter, ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) {t : List ℕ → K}
    (nat : IsNaturalState dim n h (u ++ Y ++ WordNode.dualWord Y ++ v) t) :
    IsNaturalState dim n h (u ++ v)
      (fun l => sumOver dim Y fun a => t (l.take u.length ++ a ++ a.reverse ++ l.drop u.length)) := by
  have oldD : MagicBlocks.OnWord letters (WordNode.dualWord (WordNode.dualWord Y)) := by
    rw [dualWord_dualWord]; exact old
  have capY := M.cap_natural (WordNode.dualWord Y) oldD (fun x _ => mate x)
  rw [dualWord_dualWord] at capY
  have lD : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  rw [lD] at capY
  have G := isNaturalMap_tensor (isNaturalMap_identity (dim := dim) (n := n) (h := h) u)
    (isNaturalMap_tensor capY (isNaturalMap_identity (dim := dim) (n := n) (h := h) v))
  have nat' : IsNaturalState dim n h (u ++ ((Y ++ WordNode.dualWord Y) ++ v)) t := by
    rw [show u ++ ((Y ++ WordNode.dualWord Y) ++ v) = u ++ Y ++ WordNode.dualWord Y ++ v by simp]
    exact nat
  have C := isNaturalMap_comp (isNaturalMap_ofState (f := fun y (_ : List ℕ) => t y) nat') G
  have S := isNaturalState_of_map C
  rw [List.nil_append] at S
  refine IsNaturalState.congr_valid (fun l vl => ?_) S
  have vl₁ : Valid dim u (l.take u.length) := Valid.take_append vl
  have vl₂ : Valid dim v (l.drop u.length) := Valid.drop_append vl
  simp only [List.length_nil, List.take_zero, List.drop_zero, List.length_append]
  rw [sumOver_append_words]
  calc _ = sumOver dim u (fun m₁ => (if l.take u.length = m₁ then (1 : K) else 0) *
        sumOver dim (Y ++ WordNode.dualWord Y) (fun m₂₃ => sumOver dim v (fun m₄ =>
          (if m₂₃.drop Y.length = (m₂₃.take Y.length).reverse then (1 : K) else 0) *
            ((if l.drop u.length = m₄ then (1 : K) else 0) * t (m₁ ++ (m₂₃ ++ m₄)))))) := by
        refine sumOver_congr dim u fun m₁ v₁ => ?_
        have l₁ : m₁.length = u.length := wordValid_length v₁
        rw [sumOver_append_words, ← sumOver_mul_left]
        refine sumOver_congr dim (Y ++ WordNode.dualWord Y) fun m₂₃ v₂₃ => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr dim v fun m₄ _ => ?_
        have l₂₃ : m₂₃.length = Y.length + (WordNode.dualWord Y).length := by
          rw [wordValid_length v₂₃, List.length_append]
        rw [List.take_left' l₁, List.drop_left' l₁, List.take_left' l₂₃, List.drop_left' l₂₃]
        simp only [true_and]
        ring
    _ = sumOver dim (Y ++ WordNode.dualWord Y) (fun m₂₃ => sumOver dim v (fun m₄ =>
          (if m₂₃.drop Y.length = (m₂₃.take Y.length).reverse then (1 : K) else 0) *
            ((if l.drop u.length = m₄ then (1 : K) else 0) * t (l.take u.length ++ (m₂₃ ++ m₄))))) :=
        MagicBlocks.sumOver_delta dim u _ vl₁ _
    _ = sumOver dim (Y ++ WordNode.dualWord Y) (fun m₂₃ =>
          (if m₂₃.drop Y.length = (m₂₃.take Y.length).reverse then (1 : K) else 0) *
            t (l.take u.length ++ (m₂₃ ++ l.drop u.length))) :=
        sumOver_congr dim _ fun m₂₃ _ => by
          rw [sumOver_mul_left,
            MagicBlocks.sumOver_delta dim v _ vl₂ (fun m₄ => t (l.take u.length ++ (m₂₃ ++ m₄)))]
    _ = sumOver dim Y (fun a => t (l.take u.length ++ ((a ++ a.reverse) ++ l.drop u.length))) := by
        rw [sumOver_append_words]
        refine sumOver_congr dim Y fun a va => ?_
        have la : a.length = Y.length := wordValid_length va
        rw [← sumOver_reverse_delta dim Y a va
          (fun m₃ => t (l.take u.length ++ ((a ++ m₃) ++ l.drop u.length)))]
        refine sumOver_congr dim _ fun m₃ _ => ?_
        rw [List.drop_left' la, List.take_left' la]
    _ = _ := sumOver_congr dim Y fun a _ => by simp only [List.append_assoc]

include M in
/-- **A natural state of `U V` is the passage of `V` against the passage of `U`**: `(I ⊗ h^V_{c a}) t =
(h^U_{a c} ⊗ I) t`. Apply `h^U_{a b} ⊗ I` to the naturality at the colours `b → c`: the blocks of the column `b` are
orthogonal, so only the colour `a` survives in the middle; then sum over `b`, the row `a` resolving the identity. -/
theorem isNaturalState_swap {U V : Word} (oldU : MagicBlocks.OnWord letters U) {t : List ℕ → K}
    (nat : IsNaturalState dim n h (U ++ V) t) (a c : ℕ) (ha : a < n) (hc : c < n) (x'' z' : List ℕ)
    (vx'' : Valid dim U x'') (vz' : Valid dim V z') :
    sumOver dim V (fun z => wordBlock n h V c a z' z * t (x'' ++ z)) =
      sumOver dim U (fun x => wordBlock n h U a c x'' x * t (x ++ z')) := by
  -- the naturality at a split assignment
  have nat' : ∀ b, b < n → ∀ x', Valid dim U x' →
      sumOver dim U (fun x => sumOver dim V (fun z => ∑ k : Fin n,
        wordBlock n h U k.val b x' x * (wordBlock n h V c k.val z' z * t (x ++ z)))) =
      if c = b then t (x' ++ z') else 0 := by
    intro b hb x' vx'
    rw [← nat b c hb hc (x' ++ z') (List.rel_append vx' vz'), sumOver_append_words]
    refine sumOver_congr dim U fun x vx => sumOver_congr dim V fun z _ => ?_
    rw [wordBlock_append n h V c z' z U b x' x hb (wordValid_length vx') (wordValid_length vx), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- the column `b` of `U`: only the middle colour `a` survives
  have column : ∀ b : Fin n, sumOver dim U (fun x' => wordBlock n h U a b.val x'' x' *
      sumOver dim U (fun x => sumOver dim V (fun z => ∑ k : Fin n,
        wordBlock n h U k.val b.val x' x * (wordBlock n h V c k.val z' z * t (x ++ z))))) =
      sumOver dim U (fun x => wordBlock n h U a b.val x'' x *
        sumOver dim V (fun z => wordBlock n h V c a z' z * t (x ++ z))) := by
    intro b
    calc _ = sumOver dim U (fun x' => sumOver dim U (fun x => sumOver dim V (fun z => ∑ k : Fin n,
          wordBlock n h U a b.val x'' x' * wordBlock n h U k.val b.val x' x *
            (wordBlock n h V c k.val z' z * t (x ++ z))))) := by
          refine sumOver_congr dim U fun x' _ => ?_
          rw [← sumOver_mul_left]
          refine sumOver_congr dim U fun x _ => ?_
          rw [← sumOver_mul_left]
          refine sumOver_congr dim V fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = sumOver dim U (fun x => sumOver dim U (fun x' => sumOver dim V (fun z => ∑ k : Fin n,
          wordBlock n h U a b.val x'' x' * wordBlock n h U k.val b.val x' x *
            (wordBlock n h V c k.val z' z * t (x ++ z))))) := sumOver_comm (dim := dim) U U _
      _ = sumOver dim U (fun x => sumOver dim V (fun z => ∑ k : Fin n,
          sumOver dim U (fun x' => wordBlock n h U a b.val x'' x' * wordBlock n h U k.val b.val x' x) *
            (wordBlock n h V c k.val z' z * t (x ++ z)))) := by
          refine sumOver_congr dim U fun x _ => ?_
          rw [sumOver_comm (dim := dim) U V]
          refine sumOver_congr dim V fun z _ => ?_
          rw [sumOver_finset_sum]
          exact Finset.sum_congr rfl fun k _ => sumOver_mul_right_word U _ _
      _ = sumOver dim U (fun x => sumOver dim V (fun z => ∑ k : Fin n,
          (if a = k.val then wordBlock n h U a b.val x'' x else 0) *
            (wordBlock n h V c k.val z' z * t (x ++ z)))) := by
          refine sumOver_congr dim U fun x vx => sumOver_congr dim V fun z _ =>
            Finset.sum_congr rfl fun k _ => ?_
          rw [M.wordBlock_orthogonal U oldU b.val a k.val b.isLt x'' x vx'' vx]
      _ = _ := by
          refine sumOver_congr dim U fun x _ => ?_
          rw [← sumOver_mul_left]
          refine sumOver_congr dim V fun z _ => ?_
          rw [Finset.sum_eq_single ⟨a,ha⟩]
          · simp only [ite_true]
          · intro k _ hk
            have : a ≠ k.val := fun e => hk (Fin.ext e.symm)
            rw [ite_eq_right this, zero_mul]
          · simp
  -- sum over `b`: the left side is the passage of `V`, the right side that of `U`
  have total := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => column b
  rw [Finset.sum_congr rfl fun b _ => sumOver_congr dim U fun x' vx' => by
    rw [nat' b.val b.isLt x' vx']] at total
  rw [Finset.sum_eq_single ⟨c,hc⟩ (fun b _ hb => by
      have : c ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp only [this, ite_false, mul_zero]
      exact sumOver_zero_fn U) (by simp)] at total
  simp only [ite_true] at total
  rw [total, ← sumOver_finset_sum]
  symm
  calc _ = sumOver dim U (fun x => (∑ b : Fin n, wordBlock n h U a b.val x'' x) *
        sumOver dim V (fun z => wordBlock n h V c a z' z * t (x ++ z))) :=
        sumOver_congr dim U fun x _ => (Finset.sum_mul _ _ _).symm
    _ = sumOver dim U (fun x => (if x'' = x then (1 : K) else 0) *
        sumOver dim V (fun z => wordBlock n h V c a z' z * t (x ++ z))) :=
        sumOver_congr dim U fun x vx => by rw [wordBlock_rowSum M U oldU a ha x'' x vx'' vx]
    _ = _ := MagicBlocks.sumOver_delta dim U x'' vx'' _

include M in
/-- **The rotation of a natural state is natural** (Theorem 14.1): a natural state of `U V` read on `V U`. With
`isNaturalState_swap` the passage of `V U` is `Σ_k h^U_{j k} h^U_{i k} ⊗ I`, the orthogonal blocks of the column `k`. -/
theorem isNaturalState_rotate {U V : Word} (oldU : MagicBlocks.OnWord letters U) {t : List ℕ → K}
    (nat : IsNaturalState dim n h (U ++ V) t) :
    IsNaturalState dim n h (V ++ U) (fun l => t (l.drop V.length ++ l.take V.length)) := by
  intro i j hi hj l' vl'
  have vz' : Valid dim V (l'.take V.length) := Valid.take_append vl'
  have vx' : Valid dim U (l'.drop V.length) := Valid.drop_append vl'
  set z' := l'.take V.length with hz'
  set x' := l'.drop V.length with hx'
  have el' : l' = z' ++ x' := (List.take_append_drop _ _).symm
  calc sumOver dim (V ++ U) (fun l => wordBlock n h (V ++ U) j i l' l * t (l.drop V.length ++ l.take V.length))
      = sumOver dim V (fun z => sumOver dim U (fun x => ∑ k : Fin n,
          wordBlock n h V k.val i z' z * (wordBlock n h U j k.val x' x * t (x ++ z)))) := by
        rw [sumOver_append_words]
        refine sumOver_congr dim V fun z vz => sumOver_congr dim U fun x _ => ?_
        have lz : z.length = V.length := wordValid_length vz
        rw [List.drop_left' lz, List.take_left' lz, el',
          wordBlock_append n h U j x' x V i z' z hi (wordValid_length vz') lz, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, sumOver dim U (fun x => wordBlock n h U j k.val x' x *
          sumOver dim V (fun z => wordBlock n h V k.val i z' z * t (x ++ z))) := by
        calc _ = sumOver dim U (fun x => sumOver dim V (fun z => ∑ k : Fin n,
              wordBlock n h V k.val i z' z * (wordBlock n h U j k.val x' x * t (x ++ z)))) :=
              sumOver_comm (dim := dim) V U _
          _ = sumOver dim U (fun x => ∑ k : Fin n, wordBlock n h U j k.val x' x *
              sumOver dim V (fun z => wordBlock n h V k.val i z' z * t (x ++ z))) := by
              refine sumOver_congr dim U fun x _ => ?_
              rw [sumOver_finset_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← sumOver_mul_left]
              exact sumOver_congr dim V fun z _ => by ring
          _ = _ := sumOver_finset_sum dim Finset.univ U _
    _ = ∑ k : Fin n, sumOver dim U (fun x => wordBlock n h U j k.val x' x *
          sumOver dim U (fun y => wordBlock n h U i k.val x y * t (y ++ z'))) :=
        Finset.sum_congr rfl fun k _ => sumOver_congr dim U fun x vx => by
          rw [isNaturalState_swap M oldU nat i k.val hi k.isLt x z' vx vz']
    _ = ∑ k : Fin n, sumOver dim U (fun y => (if j = i then wordBlock n h U j k.val x' y else 0) *
          t (y ++ z')) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc _ = sumOver dim U (fun x => sumOver dim U (fun y =>
              wordBlock n h U j k.val x' x * wordBlock n h U i k.val x y * t (y ++ z'))) :=
              sumOver_congr dim U fun x _ => by
                rw [← sumOver_mul_left]
                exact sumOver_congr dim U fun y _ => by ring
          _ = sumOver dim U (fun y => sumOver dim U (fun x =>
              wordBlock n h U j k.val x' x * wordBlock n h U i k.val x y * t (y ++ z'))) :=
              sumOver_comm (dim := dim) U U _
          _ = _ := sumOver_congr dim U fun y vy => by
              rw [sumOver_mul_right_word U _ _, M.wordBlock_orthogonal U oldU k.val j i k.isLt x' y vx' vy]
    _ = if j = i then t (x' ++ z') else 0 := by
        by_cases ji : j = i
        · subst ji
          simp only [ite_true]
          rw [← sumOver_finset_sum]
          calc _ = sumOver dim U (fun y => (∑ k : Fin n, wordBlock n h U j k.val x' y) * t (y ++ z')) :=
                sumOver_congr dim U fun y _ => (Finset.sum_mul _ _ _).symm
            _ = sumOver dim U (fun y => (if x' = y then (1 : K) else 0) * t (y ++ z')) :=
                sumOver_congr dim U fun y vy => by rw [wordBlock_rowSum M U oldU j hj x' y vx' vy]
            _ = _ := MagicBlocks.sumOver_delta dim U x' vx' _
        · simp only [ji, ite_false, zero_mul]
          exact Finset.sum_eq_zero fun k _ => sumOver_zero_fn U

end Plane

section Maps

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **The states natural for the extended passage are plane maps** (Section 14): zero, the unit, the
juxtaposition, the rotation by a block, the cup of a word and the cap of a word with its dual. -/
def naturalPlaneMaps (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) :
    SymPlGH.Decision.Even.PlaneMaps dim K where
  mem W t := IsNaturalState dim n (extendBlocks letters h) W t
  ext ht e := IsNaturalState.congr_valid e ht
  zero W := IsNaturalState.zero W
  unit := isNaturalState_unit
  juxt ht hs := isNaturalState_juxt ht hs
  rot {u _ _} ht := isNaturalState_rotate (M.extend (u.map Prod.fst)) (fun _ ha => List.mem_map_of_mem ha) ht
  cup Y := isNaturalState_cup (M.extend (Y.map Prod.fst)) Y (fun _ ha => List.mem_map_of_mem ha)
    (fun x _ j i a b => extendBlocks_mate mate x j i a b)
  cap {_ Y _ _} ht := isNaturalState_cap (M.extend (Y.map Prod.fst)) (fun _ ha => List.mem_map_of_mem ha)
    (extendBlocks_mate mate) ht

/-- Membership in the natural plane maps is being a natural state. -/
theorem naturalPlaneMaps_mem (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) (W : Word)
    (t : List ℕ → K) :
    (naturalPlaneMaps M mate).mem W t ↔ IsNaturalState dim n (extendBlocks letters h) W t := Iff.rfl

omit [StarRing K] in
/-- **On a word of the listed letters, natural for the extended passage is natural.** -/
theorem isNaturalState_extend_iff {W : Word} (old : ∀ x ∈ W, x.1 ∈ letters) {t : List ℕ → K} :
    IsNaturalState dim n (extendBlocks letters h) W t ↔ IsNaturalState dim n h W t := by
  unfold IsNaturalState
  rw [wordBlock_extendBlocks letters h n W old]

end Maps

end SymPlGH.Record.Direct
