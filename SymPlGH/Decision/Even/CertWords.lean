module

public import SymPlGH.Decision.Even.CertBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Passages through words and natural states as token identities

See Section 14. The blocks of a word of letters are Kronecker sums of the
blocks of its letters (`wbT`, `ev_wbT`); their entries at the flat indices of two assignments are the word
blocks `wordBlock` of the table (`wb_entry`). A state on a word stored as a column is natural for the strand
(`IsNaturalState`) when `h^W_{ji} t = [j = i] t` for all colours (`natIds`, `natural_of_ids`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset SymPlGH.Record.Direct

/-! ### Flat indices of assignments -/

/-- The flat (row-major) index of an assignment of letters of dimensions `ds`. -/
def flatOf : List ℕ → List ℕ → ℕ
  | _ :: ds, a :: y => a * ds.prod + flatOf ds y
  | _, _ => 0

/-- The flat index of a list of entries below the listed dimensions is below their product. -/
theorem flatOf_lt : ∀ {ds y : List ℕ}, List.Forall₂ (fun d a => a < d) ds y → flatOf ds y < ds.prod
  | [], [], _ => by simp [flatOf]
  | d :: ds, a :: y, .cons ha h => by
    have := flatOf_lt h
    simp only [flatOf, List.prod_cons]
    calc a * ds.prod + flatOf ds y < a * ds.prod + ds.prod := by omega
      _ = (a + 1) * ds.prod := by ring
      _ ≤ d * ds.prod := Nat.mul_le_mul_right _ ha

/-- A sum over `range (m n)` is the double sum over `i < m` and `j < n` at `i n + j`. -/
theorem sum_range_mul (m n : ℕ) (f : ℕ → ℂ) :
    ∑ z ∈ range (m * n), f z = ∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The dimensions of the letters of a word. -/
def dimsOf (dim : ℕ → ℕ) (W : Word) : List ℕ := W.map fun x => dim x.1

/-- **A sum over the assignments of a word is a sum over the flat indices.** -/
theorem sumOver_eq_flat (dim : ℕ → ℕ) (g : ℕ → ℂ) :
    ∀ W : Word, sumOver dim W (fun y => g (flatOf (dimsOf dim W) y)) = ∑ z ∈ range (dimsOf dim W).prod, g z
  | [] => by simp [sumOver, flatOf, dimsOf]
  | x :: W => by
    simp only [sumOver, dimsOf, List.map_cons, List.prod_cons, flatOf]
    have ih := fun i : ℕ => sumOver_eq_flat dim (fun z => g (i * (dimsOf dim W).prod + z)) W
    simp only [dimsOf] at ih
    rw [sum_range_mul, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (List.map (fun x => dim x.1) W).prod,
      g (i * (List.map (fun x => dim x.1) W).prod + j))]
    exact Finset.sum_congr rfl fun i _ => ih i

/-! ### Word blocks as tokens -/

/-- A zero `n × n` matrix as tokens: `1 + (-1)`. -/
def zeroToks (n : ℕ) : List MTok := bin [(1, n, 0)] ([(1, n, 0)] ++ [(6, 0, 0)]) 5

/-- The token expression `zeroToks n` evaluates to the `n × n` zero matrix. -/
theorem ev_zeroToks {mat : ℕ → FM} {rows cols : ℕ → ℕ} (n : ℕ) :
    Ev (fOps mat) rows cols (zeroToks n) (n, n, 0) := by
  have en : Ev (fOps mat) rows cols ([(1, n, 0)] ++ [(6, 0, 0)]) (n, n, fbox n n (-(fid n))) := fun st => rfl
  have := Ev.add (ev_id (o := fOps mat) (rows := rows) (cols := cols) n) en rfl rfl
  refine this.congr ?_
  simp only [fOps]
  congr 2
  funext i j
  simp only [fbox, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  split_ifs <;> simp

variable (q : ℕ) (u : ℕ → ℕ)

/-- **The tokens of the block `h^W_{ji}` of a word**, given the dimension and passage slot of each letter. -/
def wbT : List (ℕ × ℕ) → ℕ → ℕ → List MTok
  | [], j, i => if j = i then [(1, 1, 0)] else zeroToks 1
  | (d, p) :: ls, j, i => sumToks ((List.range q).map fun k => bin (blockToks d p (u k) (u i)) (wbT ls j k) 3)

/-- The flat matrix of the block `h^W_{ji}` of a word. -/
def wbF (mat : ℕ → FM) : List (ℕ × ℕ) → ℕ → ℕ → FM
  | [], j, i => if j = i then fid 1 else 0
  | (d, p) :: ls, j, i => ((List.range q).map fun k =>
      fkron d d (ls.map Prod.fst).prod (ls.map Prod.fst).prod (blockOf (mat p) q d k i) (wbF mat ls j k)).sum

variable {q u} {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **The word block evaluates to `wbF`.** -/
theorem ev_wbT (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k) :
    ∀ (ls : List (ℕ × ℕ)), (∀ x ∈ ls, rows x.2 = x.1 * q ∧ cols x.2 = q * x.1) → ∀ j i, j < q → i < q →
      Ev (fOps mat) rows cols (wbT q u ls j i)
        ((ls.map Prod.fst).prod, (ls.map Prod.fst).prod, wbF q mat ls j i)
  | [], _, j, i, _, _ => by
    simp only [wbT, wbF, List.map_nil, List.prod_nil]
    split_ifs
    · exact ev_id 1
    · exact ev_zeroToks 1
  | (d, p) :: ls, hl, j, i, hj, hi => by
    simp only [wbT, wbF, List.map_cons, List.prod_cons]
    have hp := hl (d, p) List.mem_cons_self
    have ih := fun k (hk : k < q) => ev_wbT hq hu ls (fun x hx => hl x (List.mem_cons_of_mem _ hx)) j k hj hk
    refine ev_sumToks (fun _ _ _ _ => rfl)
      (T := fun k => bin (blockToks d p (u k) (u i)) (wbT q u ls j k) 3)
      (F := fun k => fkron d d (ls.map Prod.fst).prod (ls.map Prod.fst).prod (blockOf (mat p) q d k i)
        (wbF q mat ls j k)) (fun _ => boxed_fkron _ _ _ _ _ _) _ (by simp; omega) ?_
    intro k hk
    have hk' := List.mem_range.1 hk
    exact Ev.kron (ev_blockToks hk' hi (hu k hk') (hu i hi) hp) (ih k hk')

/-! ### Entries of word blocks -/

/-- An entry of a Kronecker product is the product of the entries. -/
theorem fkron_entry {d D : ℕ} {A B : FM} {a' a y₁ y₂ : ℕ} (ha' : a' < d) (ha : a < d) (h₁ : y₁ < D) (h₂ : y₂ < D) :
    fkron d d D D A B (a' * D + y₁) (a * D + y₂) = A a' a * B y₁ y₂ := by
  have hD : 0 < D := by omega
  have r1 : a' * D + y₁ < d * D := by nlinarith
  have r2 : a * D + y₂ < d * D := by nlinarith
  simp only [fkron, r1, r2, and_self, ↓reduceIte]
  rw [Nat.add_comm (a' * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h₁, zero_add,
    Nat.add_comm (a * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h₂, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]

/-- The entry of a list sum of flat matrices is the sum of the entries. -/
theorem list_sum_apply {ι : Type*} (l : List ι) (F : ι → FM) (r c : ℕ) :
    (l.map F).sum r c = (l.map fun k => F k r c).sum := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [ih]

/-- A valid assignment of a word has each entry below the corresponding dimension. -/
theorem valid_forall₂ {dim : ℕ → ℕ} : ∀ {W : Word} {y : List ℕ}, Valid dim W y →
    List.Forall₂ (fun d a => a < d) (dimsOf dim W) y
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (valid_forall₂ hs)

variable (dim : ℕ → ℕ) (slotOf : Letter → ℕ)

/-- The blocks of the table read from the passage slots. -/
def hbOf (mat : ℕ → FM) : Blocks ℂ := fun x => passBlock (mat (slotOf x)) q (dim x.1)

/-- The letters of a word with their dimensions and passage slots. -/
def lettersOf (W : Word) : List (ℕ × ℕ) := W.map fun x => (dim x.1, slotOf x)

/-- The dimensions listed by `lettersOf` are the dimension list of the word. -/
theorem lettersOf_dims (W : Word) : ((lettersOf dim slotOf W).map Prod.fst) = dimsOf dim W := by
  simp [lettersOf, dimsOf]

/-- The letters of a word with a head are the head letter followed by the letters of the rest. -/
theorem lettersOf_cons (x : Letter) (W : Word) :
    lettersOf dim slotOf (x :: W) = (dim x.1, slotOf x) :: lettersOf dim slotOf W := rfl

/-- The dimensions of a word with a head are the head dimension followed by the dimensions of the
    rest. -/
theorem dimsOf_cons (x : Letter) (W : Word) : dimsOf dim (x :: W) = dim x.1 :: dimsOf dim W := rfl

/-- **The entries of a word block are the word blocks of the table.** -/
theorem wb_entry : ∀ (W : Word) (y' y : List ℕ), Valid dim W y' → Valid dim W y → ∀ j i, j < q → i < q →
    wbF q mat (lettersOf dim slotOf W) j i (flatOf (dimsOf dim W) y') (flatOf (dimsOf dim W) y) =
      wordBlock q (hbOf (q := q) dim slotOf mat) W j i y' y
  | [], [], [], _, _, j, i, _, _ => by
    show wbF q mat [] j i 0 0 = wordBlock q _ [] j i [] []
    simp only [wbF, wordBlock]
    split_ifs <;> simp [fid]
  | x :: W, a' :: y', a :: y, .cons ha' hy', .cons ha hy, j, i, hj, hi => by
    have h1 := flatOf_lt (valid_forall₂ hy')
    have h2 := flatOf_lt (valid_forall₂ hy)
    rw [lettersOf_cons, dimsOf_cons]
    show (((List.range q).map fun k => fkron (dim x.1) (dim x.1) ((lettersOf dim slotOf W).map Prod.fst).prod
      ((lettersOf dim slotOf W).map Prod.fst).prod (blockOf (mat (slotOf x)) q (dim x.1) k i)
      (wbF q mat (lettersOf dim slotOf W) j k)).sum) (a' * (dimsOf dim W).prod + flatOf (dimsOf dim W) y')
      (a * (dimsOf dim W).prod + flatOf (dimsOf dim W) y) = _
    rw [lettersOf_dims, list_sum_apply, sum_range_fin]
    simp only [wordBlock]
    apply Finset.sum_congr rfl
    intro k _
    rw [fkron_entry ha' ha h1 h2, wb_entry W y' y hy' hy j k hj k.isLt, hbOf, passBlock_eq k.isLt hi, blockOf]

/-! ### Natural states -/

/-- A boxed matrix whose expression passes the zero identity is zero. -/
theorem eq_zero_of_pairAt' {X : List MTok} {r c : ℕ} {F : FM} (hF : Boxed r c F)
    (hX : Ev (fOps mat) rows cols X (r, c, F)) (h : PairAt mat rows cols (zeroId X)) : F = 0 := by
  have := pairAt_eq (Ev.add hX hX rfl rfl) hX h
  have hb2 : Boxed r c (F + F) := fun i j hij => by simp [hF i j hij]
  change fbox r c (fbox r c (F + F)) = fbox r c F at this
  rw [fbox_of_boxed hb2, fbox_of_boxed hb2, fbox_of_boxed hF] at this
  funext i j
  have h := congrFun (congrFun this i) j
  simp only [Pi.add_apply] at h
  simp only [Pi.zero_apply]
  linear_combination h

/-- **The naturality identities of a state** in slot `t` on a word with letters `ls`:
`h^W_{ii} t = t` and `h^W_{ji} t = 0` for `j ≠ i`. -/
def natIds (ls : List (ℕ × ℕ)) (t : ℕ) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun j => (List.range q).map fun i =>
    if j = i then (bin (wbT q u ls i i) (slotTok t) 2, slotTok t) else zeroId (bin (wbT q u ls j i) (slotTok t) 2)

/-- **The naturality identities give a natural state** (Theorem 14.1, `IsNaturalState`). -/
theorem natural_of_ids (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (W : Word) (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {t : ℕ}
    (ht : rows t = (dimsOf dim W).prod ∧ cols t = 1)
    (h : ∀ e ∈ natIds (q := q) (u := u) (lettersOf dim slotOf W) t, PairAt mat rows cols e) :
    IsNaturalState dim q (hbOf (q := q) dim slotOf mat) W (fun y => mat t (flatOf (dimsOf dim W) y) 0) := by
  intro i j hi hj y' hy'
  have hl' : ∀ x ∈ lettersOf dim slotOf W, rows x.2 = x.1 * q ∧ cols x.2 = q * x.1 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact hl z hz
  have ev := ev_wbT hq hu (lettersOf dim slotOf W) hl' j i hj hi
  rw [lettersOf_dims] at ev
  have evt : Ev (fOps mat) rows cols (slotTok t) ((dimsOf dim W).prod, 1, mat t) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) t
    rwa [ht.1, ht.2] at this
  have evm := Ev.mul ev evt rfl
  have hfy := flatOf_lt (valid_forall₂ hy')
  -- the sum over assignments is the flat product entry
  have hsum : sumOver dim W (fun y => wordBlock q (hbOf (q := q) dim slotOf mat) W j i y' y *
      mat t (flatOf (dimsOf dim W) y) 0) =
      fmul (dimsOf dim W).prod (dimsOf dim W).prod 1 (wbF q mat (lettersOf dim slotOf W) j i) (mat t)
        (flatOf (dimsOf dim W) y') 0 := by
    rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun y => wbF q mat (lettersOf dim slotOf W) j i (flatOf (dimsOf dim W) y')
      (flatOf (dimsOf dim W) y) * mat t (flatOf (dimsOf dim W) y) 0) W (fun y hy => by
        rw [wb_entry dim slotOf W y' y hy' hy j i hj hi]),
      sumOver_eq_flat dim (fun z => wbF q mat (lettersOf dim slotOf W) j i (flatOf (dimsOf dim W) y') z *
        mat t z 0) W]
    simp [fmul, hfy]
  rw [hsum]
  by_cases hji : j = i
  · subst hji
    have hm : (bin (wbT q u (lettersOf dim slotOf W) j j) (slotTok t) 2, slotTok t) ∈
        natIds (q := q) (u := u) (lettersOf dim slotOf W) t :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨j, List.mem_range.2 hj, by simp⟩⟩
    have := pairAt_eq evm evt (h _ hm)
    have e := congrFun (congrFun this (flatOf (dimsOf dim W) y')) 0
    simp only [fbox, hfy, Nat.lt_one_iff, and_self, ↓reduceIte] at e
    simp only [↓reduceIte]
    exact e
  · have hm : zeroId (bin (wbT q u (lettersOf dim slotOf W) j i) (slotTok t) 2) ∈
        natIds (q := q) (u := u) (lettersOf dim slotOf W) t :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, by simp [hji]⟩⟩
    have := eq_zero_of_pairAt' (boxed_fmul _ _ _ _ _) evm (h _ hm)
    rw [this]
    simp [hji]

/-! ### The own square of a decoder -/

/-- The tokens of the row `e_jᵀ D` of the decoder in slot `D`. -/
def rowToks (uj D : ℕ) : List MTok := bin (slotTok uj ++ [(4, 0, 0)]) (slotTok D) 2

/-- **The own-square identities of a decoder** `D : Z → A_s` stored as a `q × dim Z` matrix (Theorem 42.1,
test 3, `k_j h^Z_{ji} = [j = i] k_i`): `(e_jᵀ D) h^Z_{ji} = [j = i] e_jᵀ D`. -/
def ownIds (ls : List (ℕ × ℕ)) (D : ℕ) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun j => (List.range q).map fun i =>
    if j = i then (bin (rowToks (u j) D) (wbT q u ls j j) 2, rowToks (u j) D)
    else zeroId (bin (rowToks (u j) D) (wbT q u ls j i) 2)

/-- The entries of the product of a row with a matrix are the sums of products. -/
theorem fmul_row {n m : ℕ} (X Y : FM) {w : ℕ} (hw : w < m) :
    fmul 1 n m X Y 0 w = ∑ c ∈ range n, X 0 c * Y c w := by
  simp [fmul, hw]

/-- The entries of the adjoint unit column `j` times `M` are the entries of row `j` of `M`. -/
theorem row_entry {q n j : ℕ} (hj : j < q) (M : FM) (c : ℕ) (hc : c < n) :
    fmul 1 q n (fadj q 1 (unitCol q j)) M 0 c = M j c := by
  simp only [fmul, Nat.lt_one_iff, hc, and_true, ↓reduceIte, fadj, unitCol]
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- **The own-square identities give the own square of the decoder** (the field `ownSquare` of the table,
with the decoder read as `coupon (z ++ [j]) = D(j, z)`). -/
theorem ownSquare_of_ids (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (Z : Word) (hl : ∀ x ∈ Z, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {D : ℕ}
    (hD : rows D = q ∧ cols D = (dimsOf dim Z).prod)
    (h : ∀ e ∈ ownIds (q := q) (u := u) (lettersOf dim slotOf Z) D, PairAt mat rows cols e) :
    ∀ i j, i < q → j < q → ∀ z, Valid dim Z z →
      sumOver dim Z (fun z' => mat D j (flatOf (dimsOf dim Z) z') *
        wordBlock q (hbOf (q := q) dim slotOf mat) Z j i z' z) =
      if i = j then mat D i (flatOf (dimsOf dim Z) z) else 0 := by
  intro i j hi hj z hz
  have hl' : ∀ x ∈ lettersOf dim slotOf Z, rows x.2 = x.1 * q ∧ cols x.2 = q * x.1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hl y hy
  have ev := ev_wbT hq hu (lettersOf dim slotOf Z) hl' j i hj hi
  rw [lettersOf_dims] at ev
  have evr : Ev (fOps mat) rows cols (rowToks (u j) D) (1, (dimsOf dim Z).prod,
      fmul 1 q (dimsOf dim Z).prod (fadj q 1 (unitCol q j)) (mat D)) := by
    have e := Ev.mul (Ev.adj (ev_slot (o := fOps mat) (rows := rows) (cols := cols) (u j)))
      (ev_slot (o := fOps mat) (rows := rows) (cols := cols) D) (by simp only; rw [(hu j hj).1, hD.1])
    refine e.congr ?_
    simp [(hu j hj).1, (hu j hj).2.1, (hu j hj).2.2, hD.2, fOps]
  have evm := Ev.mul evr ev rfl
  have hfz := flatOf_lt (valid_forall₂ hz)
  have hsum : sumOver dim Z (fun z' => mat D j (flatOf (dimsOf dim Z) z') *
      wordBlock q (hbOf (q := q) dim slotOf mat) Z j i z' z) =
      fmul 1 (dimsOf dim Z).prod (dimsOf dim Z).prod
        (fmul 1 q (dimsOf dim Z).prod (fadj q 1 (unitCol q j)) (mat D))
        (wbF q mat (lettersOf dim slotOf Z) j i) 0 (flatOf (dimsOf dim Z) z) := by
    rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun z' => mat D j (flatOf (dimsOf dim Z) z') *
      wbF q mat (lettersOf dim slotOf Z) j i (flatOf (dimsOf dim Z) z') (flatOf (dimsOf dim Z) z)) Z
      (fun z' hz' => by rw [wb_entry dim slotOf Z z' z hz' hz j i hj hi]),
      sumOver_eq_flat dim (fun c => mat D j c * wbF q mat (lettersOf dim slotOf Z) j i c
        (flatOf (dimsOf dim Z) z)) Z]
    rw [fmul_row _ _ hfz]
    apply Finset.sum_congr rfl
    intro c hc
    rw [row_entry hj (mat D) c (Finset.mem_range.1 hc)]
  rw [hsum]
  by_cases hji : j = i
  · subst hji
    have hm : (bin (rowToks (u j) D) (wbT q u (lettersOf dim slotOf Z) j j) 2, rowToks (u j) D) ∈
        ownIds (q := q) (u := u) (lettersOf dim slotOf Z) D :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨j, List.mem_range.2 hj, by simp⟩⟩
    have := pairAt_eq evm evr (h _ hm)
    have e := congrFun (congrFun this 0) (flatOf (dimsOf dim Z) z)
    simp only [fbox, fOps, hfz, Nat.lt_one_iff, and_self, ↓reduceIte] at e
    rw [e, row_entry hj (mat D) _ hfz]
    simp
  · have hm : zeroId (bin (rowToks (u j) D) (wbT q u (lettersOf dim slotOf Z) j i) 2) ∈
        ownIds (q := q) (u := u) (lettersOf dim slotOf Z) D :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, by simp [hji]⟩⟩
    have := eq_zero_of_pairAt' (boxed_fmul _ _ _ _ _) evm (h _ hm)
    rw [this]
    simp [Ne.symm hji]

end SymPlGH.Decision.Even.Cert
