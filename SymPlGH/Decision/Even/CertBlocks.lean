module

public import SymPlGH.Decision.Even.CertCloseW
public import SymPlGH.Even.Direct.PassageTable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of a passage as token expressions

Theorem 42.1, test 2 (for each table letter two block arrays h,j are given, one per physical
strand, with output index first. The projection entries sum to the identity in each row and column;
for each letter and its dual the blocks `h_{ji}` of Section 14). A passage `P : A_s X → X A_s` of a strand of
`q` colours through a letter of dimension `d` is a flat `(d q) × (q d)` matrix; its block
`h_{ji} = (1_X ⊗ e_jᵀ) P (e_i ⊗ 1_X)` has entries `h_{ji}(a, b) = P(a q + j, i d + b)` (`blockOf`). With
literal unit columns `e_i` the block is a token expression (`blockToks`, `ev_blockToks`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset

/-- The entry `(a, b)` of the block `h_{ji}` of a passage. -/
def blockOf (P : FM) (q d j i : ℕ) : FM := fun a b => if a < d ∧ b < d then P (a * q + j) (i * d + b) else 0

/-- The tokens of `1_X ⊗ e_jᵀ`. -/
def leftToks (d uj : ℕ) : List MTok := bin [(1, d, 0)] (slotTok uj ++ [(4, 0, 0)]) 3

/-- The tokens of `e_i ⊗ 1_X`. -/
def rightToks (d ui : ℕ) : List MTok := bin (slotTok ui) [(1, d, 0)] 3

/-- **The tokens of the block `h_{ji}`** of the passage in slot `p`, with unit columns in slots `uj`, `ui`. -/
def blockToks (d p uj ui : ℕ) : List MTok := bin (bin (leftToks d uj) (slotTok p) 2) (rightToks d ui) 2

/-- For `k₀ < n`, summing `δ(k, k₀) f k` over `k < n` gives `f k₀`. -/
theorem sum_delta {n k₀ : ℕ} (h : k₀ < n) (f : ℕ → ℂ) :
    ∑ k ∈ range n, (if k = k₀ then (1 : ℂ) else 0) * f k = f k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [hk]
  · intro hk; exact absurd (Finset.mem_range.2 h) hk

/-- The entries of `1 ⊗ e_jᵀ` are the indicators of column `r q + j`. -/
theorem left_entry {d q j : ℕ} (hj : j < q) (r c : ℕ) :
    fkron d d 1 q (fid d) (fadj q 1 (unitCol q j)) r c = if r < d ∧ c = r * q + j then 1 else 0 := by
  have hq : 0 < q := by omega
  simp only [fkron, fid, fadj, unitCol, mul_one, Nat.div_one, Nat.mod_one]
  by_cases h : r < d ∧ c = r * q + j
  · obtain ⟨hr, rfl⟩ := h
    have h3 : (r * q + j) / q = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hj, zero_add]
    have h4 : (r * q + j) % q = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have h5 : r * q + j < d * q := by nlinarith
    simp [hr, h3, h4, h5, hj]
  · have e : (if r < d ∧ c = r * q + j then (1 : ℂ) else 0) = 0 := by simp only [h, ↓reduceIte]
    rw [e]
    by_cases h1 : r < d ∧ c < d * q
    · by_cases h2 : r = c / q
      · by_cases h3 : c % q = j
        · exfalso
          have key : c = c / q * q + c % q := (Nat.div_add_mod' c q).symm
          exact h ⟨h1.1, by rw [key, ← h2, h3]⟩
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

/-- The entries of `e_i ⊗ 1` are the indicators of row `i d + c`. -/
theorem right_entry {d q i : ℕ} (hi : i < q) (r c : ℕ) :
    fkron q 1 d d (unitCol q i) (fid d) r c = if c < d ∧ r = i * d + c then 1 else 0 := by
  simp only [fkron, fid, unitCol, one_mul]
  by_cases h : c < d ∧ r = i * d + c
  · obtain ⟨hc, rfl⟩ := h
    have hd : 0 < d := by omega
    have h3 : (i * d + c) / d = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hc, zero_add]
    have h4 : (i * d + c) % d = c := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have h5 : i * d + c < q * d := by nlinarith
    have c1 : i * d + c < q * d ∧ c < d := ⟨h5, hc⟩
    simp only [c1, h3, h4, hi, Nat.mod_eq_of_lt hc, and_self, ↓reduceIte, mul_one, Nat.div_eq_of_lt hc]
  · have e : (if c < d ∧ r = i * d + c then (1 : ℂ) else 0) = 0 := by simp only [h, ↓reduceIte]
    rw [e]
    by_cases h1 : r < q * d ∧ c < d
    · by_cases h2 : r / d = i
      · by_cases h3 : r % d = c
        · exfalso
          have key : r = r / d * d + r % d := (Nat.div_add_mod' r d).symm
          exact h ⟨h1.2, by rw [key, h2, h3]⟩
        · have h3' : r % d ≠ c % d := by rw [Nat.mod_eq_of_lt h1.2]; exact h3
          simp [h1, h2, h3']
      · simp [h1, h2]
    · simp [h1]

/-- The block of `P` at `(j, i)` is `P` cut by the unit columns `j` and `i` beside identities. -/
theorem blockOf_eq {q d j i : ℕ} (hj : j < q) (hi : i < q) (P : FM) :
    fmul d (q * d) d (fmul d (d * q) (q * d) (fkron d d 1 q (fid d) (fadj q 1 (unitCol q j))) P)
      (fkron q 1 d d (unitCol q i) (fid d)) = blockOf P q d j i := by
  funext a b
  simp only [fmul, left_entry hj, right_entry hi, blockOf]
  by_cases hab : a < d ∧ b < d
  · simp only [hab, and_self, ↓reduceIte]
    have hc : i * d + b < q * d := by nlinarith
    rw [Finset.sum_eq_single (i * d + b)]
    · have hr : a * q + j < d * q := by nlinarith
      simp only [hc, and_true, ↓reduceIte, true_and, ite_mul, one_mul, zero_mul, mul_one]
      rw [Finset.sum_eq_single (a * q + j)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.2 hr) h
    · intro k _ hk
      simp
      intro h
      exact absurd h hk
    · intro h; exact absurd (Finset.mem_range.2 hc) h
  · simp only [hab, ↓reduceIte]

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **The block of a passage evaluates to `blockOf`.** -/
theorem ev_blockToks {q d p uj ui j i : ℕ} (hj : j < q) (hi : i < q)
    (huj : rows uj = q ∧ cols uj = 1 ∧ mat uj = unitCol q j)
    (hui : rows ui = q ∧ cols ui = 1 ∧ mat ui = unitCol q i)
    (hp : rows p = d * q ∧ cols p = q * d) :
    Ev (fOps mat) rows cols (blockToks d p uj ui) (d, d, blockOf (mat p) q d j i) := by
  have eL := Ev.kron (ev_id (o := fOps mat) (rows := rows) (cols := cols) d)
    (Ev.adj (ev_slot (o := fOps mat) (rows := rows) (cols := cols) uj))
  have eR := Ev.kron (ev_slot (o := fOps mat) (rows := rows) (cols := cols) ui)
    (ev_id (o := fOps mat) (rows := rows) (cols := cols) d)
  have e1 := Ev.mul eL (ev_slot (o := fOps mat) (rows := rows) (cols := cols) p) (by simp [huj.1, hp.1])
  have e2 := Ev.mul e1 eR (by simp [hp.2, hui.1])
  refine e2.congr ?_
  simp only [huj.1, huj.2.1, huj.2.2, hui.1, hui.2.1, hui.2.2, hp.2, mul_one, one_mul, fOps]
  rw [blockOf_eq hj hi]

/-! ### The magic identities of one passage -/

/-- An identity holds for the matrices `mat` with sizes `rows`, `cols`. -/
def PairAt (mat : ℕ → FM) (rows cols : ℕ → ℕ) (e : List MTok × List MTok) : Prop :=
  ∃ (r c : ℕ) (F G : FM), mres (fOps mat) rows cols e.1 = some (r, c, F) ∧
    mres (fOps mat) rows cols e.2 = some (r, c, G) ∧ fbox r c F = fbox r c G

/-- If the two sides of an identity evaluate to `F` and `G` of the same size and the pair test
    holds, then `F = G`. -/
theorem pairAt_eq {e : List MTok × List MTok} {r c : ℕ} {F G : FM}
    (h1 : Ev (fOps mat) rows cols e.1 (r, c, F)) (h2 : Ev (fOps mat) rows cols e.2 (r, c, G))
    (h : PairAt mat rows cols e) : fbox r c F = fbox r c G := by
  obtain ⟨r', c', F', G', e1, e2, e3⟩ := h
  rw [h1.mres] at e1
  rw [h2.mres] at e2
  cases e1; cases e2
  exact e3

/-- `X = 0` as an identity: `X + X = X`. -/
def zeroId (X : List MTok) : List MTok × List MTok := (bin X X 5, X)

/-- A matrix evaluated by a program satisfying the zero identity is zero. -/
theorem eq_zero_of_pairAt {X : List MTok} {d : ℕ} {F : FM} (hF : Boxed d d F)
    (hX : Ev (fOps mat) rows cols X (d, d, F)) (h : PairAt mat rows cols (zeroId X)) : F = 0 := by
  have := pairAt_eq (Ev.add hX hX rfl rfl) hX h
  have hb2 : Boxed d d (F + F) := fun i j hij => by simp [hF i j hij]
  change fbox d d (fbox d d (F + F)) = fbox d d F at this
  rw [fbox_of_boxed hb2, fbox_of_boxed hb2, fbox_of_boxed hF] at this
  funext i j
  have h := congrFun (congrFun this i) j
  simp only [Pi.add_apply] at h
  simp only [Pi.zero_apply]
  linear_combination h

variable (d p q : ℕ) (u : ℕ → ℕ)

/-- The block `h_{ji}` of the passage in slot `p` with the unit columns `u`. -/
def bT (j i : ℕ) : List MTok := blockToks d p (u j) (u i)

/-- **The magic identities of one passage** (Theorem 42.1, test 2): the blocks are idempotent, self-adjoint,
orthogonal along a column and along a row, and sum to the identity in every column and every row. -/
def magicIds : List (List MTok × List MTok) :=
  ((List.range q).flatMap fun j => (List.range q).flatMap fun i =>
    [(bin (bT d p u j i) (bT d p u j i) 2, bT d p u j i), (bT d p u j i ++ [(4, 0, 0)], bT d p u j i)] ++
    (List.range q).flatMap fun k =>
      (if j = k then [] else [zeroId (bin (bT d p u j i) (bT d p u k i) 2)]) ++
      (if i = k then [] else [zeroId (bin (bT d p u j i) (bT d p u j k) 2)])) ++
  ((List.range q).map fun i => (sumToks ((List.range q).map fun j => bT d p u j i), [(1, d, 0)])) ++
  ((List.range q).map fun j => (sumToks ((List.range q).map fun i => bT d p u j i), [(1, d, 0)]))

/-- The blocks of a passage, zero off the colours and the letter. -/
def passBlock (P : FM) (q d : ℕ) (j i a b : ℕ) : ℂ :=
  if j < q ∧ i < q ∧ a < d ∧ b < d then P (a * q + j) (i * d + b) else 0

/-- **The magic laws of one passage** (the clauses of `MagicBlocks` for one letter). -/
structure MagicAt (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℂ) : Prop where
  idempotent : ∀ j i, j < q → i < q → ∀ a b, a < d → b < d → ∑ c : Fin d, h j i a c * h j i c b = h j i a b
  selfAdjoint : ∀ j i a b, star (h j i a b) = h j i b a
  orthogonal : ∀ j k i, j < q → k < q → i < q → j ≠ k → ∀ a b, a < d → b < d →
    ∑ c : Fin d, h j i a c * h k i c b = 0
  rowOrthogonal : ∀ j i k, j < q → i < q → k < q → ∀ a b, a < d → b < d →
    ∑ c : Fin d, h j i a c * h j k c b = if i = k then h j i a b else 0
  column : ∀ i, i < q → ∀ a b, a < d → b < d → ∑ j : Fin q, h j.val i a b = if a = b then 1 else 0
  row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0

variable {d p q u}

/-- For `j, i < q`, the passage block of `P` at `(j, i)` is its block `blockOf`. -/
theorem passBlock_eq {P : FM} {j i : ℕ} (hj : j < q) (hi : i < q) (a b : ℕ) :
    passBlock P q d j i a b = blockOf P q d j i a b := by
  simp [passBlock, blockOf, hj, hi]

/-- Inside the box, the entry of a `d × d` flat product is the sum of the products of entries. -/
theorem fmul_entry {d : ℕ} {F G : FM} {a b : ℕ} (ha : a < d) (hb : b < d) :
    fmul d d d F G a b = ∑ c : Fin d, F a c * G c b := by
  simp only [fmul, ha, hb, and_self, ↓reduceIte]
  exact (Fin.sum_univ_eq_sum_range (fun c => F a c * G c b) d).symm

/-- **The magic identities give the magic laws.** -/
theorem magicAt_of_ids (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hp : rows p = d * q ∧ cols p = q * d) (h : ∀ e ∈ magicIds d p q u, PairAt mat rows cols e) :
    MagicAt q d (passBlock (mat p) q d) := by
  have ev : ∀ j i, j < q → i < q → Ev (fOps mat) rows cols (bT d p u j i) (d, d, blockOf (mat p) q d j i) :=
    fun j i hj hi => ev_blockToks hj hi (hu j hj) (hu i hi) hp
  have bx : ∀ j i, Boxed d d (blockOf (mat p) q d j i) := fun j i x y hxy => by simp [blockOf, hxy]
  have mem1 : ∀ j i, j < q → i < q → ∀ e ∈ [(bin (bT d p u j i) (bT d p u j i) 2, bT d p u j i),
      (bT d p u j i ++ [(4, 0, 0)], bT d p u j i)], e ∈ magicIds d p q u := by
    intro j i hj hi e he
    unfold magicIds
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ he⟩⟩))
  have memK : ∀ j i k, j < q → i < q → k < q → ∀ e ∈ ((if j = k then [] else
      [zeroId (bin (bT d p u j i) (bT d p u k i) 2)]) ++
      (if i = k then [] else [zeroId (bin (bT d p u j i) (bT d p u j k) 2)])), e ∈ magicIds d p q u := by
    intro j i k hj hi hk e he
    unfold magicIds
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _
        (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, he⟩)⟩⟩))
  -- matrix equalities
  have idem : ∀ j i, j < q → i < q → fmul d d d (blockOf (mat p) q d j i) (blockOf (mat p) q d j i) =
      blockOf (mat p) q d j i := by
    intro j i hj hi
    have := pairAt_eq (Ev.mul (ev j i hj hi) (ev j i hj hi) rfl) (ev j i hj hi)
      (h _ (mem1 j i hj hi _ List.mem_cons_self))
    change fbox d d (fmul d d d _ _) = fbox d d _ at this
    rwa [fbox_of_boxed (boxed_fmul _ _ _ _ _), fbox_of_boxed (bx j i)] at this
  have sadj : ∀ j i, j < q → i < q → fadj d d (blockOf (mat p) q d j i) = blockOf (mat p) q d j i := by
    intro j i hj hi
    have := pairAt_eq (Ev.adj (ev j i hj hi)) (ev j i hj hi)
      (h _ (mem1 j i hj hi _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    change fbox d d (fadj d d _) = fbox d d _ at this
    rwa [fbox_of_boxed (boxed_fadj _ _ _), fbox_of_boxed (bx j i)] at this
  have zcol : ∀ j k i, j < q → k < q → i < q → j ≠ k →
      fmul d d d (blockOf (mat p) q d j i) (blockOf (mat p) q d k i) = 0 := by
    intro j k i hj hk hi hjk
    exact eq_zero_of_pairAt (boxed_fmul _ _ _ _ _) (Ev.mul (ev j i hj hi) (ev k i hk hi) rfl)
      (h _ (memK j i k hj hi hk _ (List.mem_append_left _ (by simp [hjk]))))
  have zrow : ∀ j i k, j < q → i < q → k < q → i ≠ k →
      fmul d d d (blockOf (mat p) q d j i) (blockOf (mat p) q d j k) = 0 := by
    intro j i k hj hi hk hik
    exact eq_zero_of_pairAt (boxed_fmul _ _ _ _ _) (Ev.mul (ev j i hj hi) (ev j k hj hk) rfl)
      (h _ (memK j i k hj hi hk _ (List.mem_append_right _ (by simp [hik]))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hj hi a b ha hb
    simp only [passBlock_eq hj hi]
    rw [← fmul_entry ha hb, idem j i hj hi]
  · intro j i a b
    by_cases hji : j < q ∧ i < q
    · simp only [passBlock_eq hji.1 hji.2]
      have := congrFun (congrFun (sadj j i hji.1 hji.2) b) a
      by_cases hab : a < d ∧ b < d
      · simp only [fadj, hab.1, hab.2, and_self, ↓reduceIte] at this
        exact this
      · have h1 : blockOf (mat p) q d j i a b = 0 := bx j i a b hab
        have h2 : blockOf (mat p) q d j i b a = 0 := bx j i b a (fun h => hab ⟨h.2, h.1⟩)
        rw [h1, h2, star_zero]
    · have c1 : ¬ (j < q ∧ i < q ∧ a < d ∧ b < d) := fun h => hji ⟨h.1, h.2.1⟩
      have c2 : ¬ (j < q ∧ i < q ∧ b < d ∧ a < d) := fun h => hji ⟨h.1, h.2.1⟩
      simp only [passBlock, c1, c2, ↓reduceIte, star_zero]
  · intro j k i hj hk hi hjk a b ha hb
    simp only [passBlock_eq hj hi, passBlock_eq hk hi]
    rw [← fmul_entry ha hb, zcol j k i hj hk hi hjk]; rfl
  · intro j i k hj hi hk a b ha hb
    simp only [passBlock_eq hj hi, passBlock_eq hj hk]
    rw [← fmul_entry ha hb]
    by_cases hik : i = k
    · subst hik; rw [idem j i hj hi]; simp
    · rw [zrow j i k hj hi hk hik]; simp [hik]
  · intro i hi a b ha hb
    have hq : (List.range q) ≠ [] := by simp; omega
    have e1 := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
      (T := fun j => bT d p u j i) (F := fun j => blockOf (mat p) q d j i) (fun j => bx j i) _ hq
      (fun j hj => ev j i (List.mem_range.1 hj) hi)
    have hm : (sumToks ((List.range q).map fun j => bT d p u j i), [((1, d, 0) : MTok)]) ∈ magicIds d p q u := by
      unfold magicIds
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    have := pairAt_eq e1 (ev_id d) (h _ hm)
    have hs : Boxed d d ((List.range q).map fun j => blockOf (mat p) q d j i).sum :=
      boxed_list_sum _ fun G hG => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hG; exact bx y i
    change fbox d d _ = fbox d d (fid d) at this
    rw [fbox_of_boxed hs, fbox_of_boxed (boxed_fid d), sum_range_fin] at this
    have := congrFun (congrFun this a) b
    simp only [Finset.sum_apply, fid] at this
    rw [show (∑ j : Fin q, passBlock (mat p) q d j.val i a b) = ∑ j : Fin q, blockOf (mat p) q d j i a b from
      Finset.sum_congr rfl fun j _ => passBlock_eq j.isLt hi a b, this]
    by_cases hab : a = b
    · simp [hab, hb]
    · simp [hab]
  · intro j hj a b ha hb
    have hq : (List.range q) ≠ [] := by simp; omega
    have e1 := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
      (T := fun i => bT d p u j i) (F := fun i => blockOf (mat p) q d j i) (fun i => bx j i) _ hq
      (fun i hi => ev j i hj (List.mem_range.1 hi))
    have hm : (sumToks ((List.range q).map fun i => bT d p u j i), [((1, d, 0) : MTok)]) ∈ magicIds d p q u := by
      unfold magicIds
      exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    have := pairAt_eq e1 (ev_id d) (h _ hm)
    have hs : Boxed d d ((List.range q).map fun i => blockOf (mat p) q d j i).sum :=
      boxed_list_sum _ fun G hG => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hG; exact bx j y
    change fbox d d _ = fbox d d (fid d) at this
    rw [fbox_of_boxed hs, fbox_of_boxed (boxed_fid d), sum_range_fin] at this
    have := congrFun (congrFun this a) b
    simp only [Finset.sum_apply, fid] at this
    rw [show (∑ i : Fin q, passBlock (mat p) q d j i.val a b) = ∑ i : Fin q, blockOf (mat p) q d j i a b from
      Finset.sum_congr rfl fun i _ => passBlock_eq hj i.isLt a b, this]
    by_cases hab : a = b
    · simp [hab, hb]
    · simp [hab]

/-- **The mate of a passage** (Theorem 14.1): the blocks through the dual letter are the blocks through the
letter with the colours and the letter indices exchanged. -/
def mateBlock (h : ℕ → ℕ → ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℕ → ℂ := fun j i a b => h i j b a

/-- **The magic laws pass to the mate.** -/
theorem MagicAt.mate {q d : ℕ} {h : ℕ → ℕ → ℕ → ℕ → ℂ} (hm : MagicAt q d h) : MagicAt q d (mateBlock h) where
  idempotent j i hj hi a b ha hb := by
    simp only [mateBlock]
    rw [← hm.idempotent i j hi hj b a hb ha]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  selfAdjoint j i a b := hm.selfAdjoint i j b a
  orthogonal j k i hj hk hi hjk a b ha hb := by
    simp only [mateBlock]
    have := hm.rowOrthogonal i k j hi hk hj b a hb ha
    simp only [Ne.symm hjk, ↓reduceIte] at this
    rw [← this]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rowOrthogonal j i k hj hi hk a b ha hb := by
    simp only [mateBlock]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      rw [← hm.idempotent i j hi hj b a hb ha]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · simp only [hik, ↓reduceIte]
      rw [← hm.orthogonal k i j hk hi hj (Ne.symm hik) b a hb ha]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  column i hi a b ha hb := by
    simp only [mateBlock]
    rw [hm.row i hi b a hb ha]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  row j hj a b ha hb := by
    simp only [mateBlock]
    rw [hm.column j hj b a hb ha]
    by_cases hab : a = b <;> simp [hab, eq_comm]

end SymPlGH.Decision.Even.Cert
