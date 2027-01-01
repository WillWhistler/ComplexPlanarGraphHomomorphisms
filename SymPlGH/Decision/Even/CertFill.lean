module

public import SymPlGH.Decision.Even.CertSpan
public import SymPlGH.Decision.Even.CertEv
public import SymPlGH.Decision.Even.CertKeys
public import SymPlGH.Decision.Even.CertClosure
public import SymPlGH.Decision.Even.ExtraEntry

/-!
# Filling the slots of the augmented shape

See Section 42. Given
the matrices `A` of the slots of a shape, vectors `v t m` for the lists of the reached types and
coefficients `a z m` for the closure identities, `fillA` assigns the slots of the augmented shape: the old
slots keep `A`, the list slots hold the vectors, the coefficient slots hold `1 × 1` matrices and the unit
slots hold the unit columns (`fill_old`, `fill_list`, `fill_coef`, `fill_unitP`, `fill_unitPP`).

A token list reads only its slot tokens: two assignments that agree on them give the same value
(`mres_congr`). The rule values of the interval calculation (`preIds`) read only old slots and list slots
(`preIds_slots_lt`), so they do not depend on the coefficients.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

variable (s : Shape) (lay : EvenLayout)

/-- A `1 × 1` flat matrix. -/
def cM (x : ℂ) : FM := fun i j => if i = 0 ∧ j = 0 then x else 0

/-- **The assignment of the slots of the augmented shape.** -/
def fillA (A : ℕ → FM) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ) (k : ℕ) : FM :=
  if k < base s then A k
  else if k < base2 s lay then
    (if (k - base s) % wid s lay < nOf s lay ((keys s lay).getD ((k - base s) / wid s lay) default) then
      v ((keys s lay).getD ((k - base s) / wid s lay) default) ((k - base s) % wid s lay) else 0)
  else if k < base3 s lay then cM (a ((k - base2 s lay) / wid s lay) ((k - base2 s lay) % wid s lay))
  else if k < base3 s lay + lay.P then unitCol lay.P (k - base3 s lay)
  else unitCol (lay.P * lay.P) (k - base3 s lay - lay.P)

variable {s lay} {A : ℕ → FM} {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ}

/-- The first base index is at most the second. -/
theorem base_le_base2 : base s ≤ base2 s lay := Nat.le_add_right _ _

/-- The second base index is at most the third. -/
theorem base2_le_base3 : base2 s lay ≤ base3 s lay := Nat.le_add_right _ _

/-- The filled assignment agrees with `A` on the slots of the shape. -/
theorem fill_old {k : ℕ} (hk : k < base s) : fillA s lay A v a k = A k := by
  simp [fillA, hk]

/-- The index of a listed key is below the number of keys. -/
theorem idxOf_key_lt {t : Key} (ht : t ∈ keys s lay) : (keys s lay).idxOf t < (keys s lay).length :=
  List.idxOf_lt_length_of_mem ht

/-- Reading the keys at the index of a listed key gives the key. -/
theorem getD_idxOf_key {t : Key} (ht : t ∈ keys s lay) :
    (keys s lay).getD ((keys s lay).idxOf t) default = t := by
  rw [List.getD_eq_getElem _ _ (idxOf_key_lt ht)]
  exact List.getElem_idxOf (idxOf_key_lt ht)

/-- Every list slot of a listed key lies below the second base index. -/
theorem listSlot_lt {t : Key} (ht : t ∈ keys s lay) {m : ℕ} (hm : m < wid s lay) :
    listSlot s lay t m < base2 s lay := by
  have h1 := idxOf_key_lt ht
  unfold listSlot base2
  have : (keys s lay).idxOf t * wid s lay + m < (keys s lay).length * wid s lay := by
    calc (keys s lay).idxOf t * wid s lay + m < ((keys s lay).idxOf t + 1) * wid s lay := by
          rw [Nat.succ_mul]; omega
      _ ≤ (keys s lay).length * wid s lay := Nat.mul_le_mul_right _ h1
  omega

/-- The filled assignment at the list slot of key `t` and index `m` is `v t m`. -/
theorem fill_list {t : Key} (ht : t ∈ keys s lay) {m : ℕ} (hm : m < nOf s lay t) :
    fillA s lay A v a (listSlot s lay t m) = v t m := by
  have hw := nOf_le_wid ht
  have hlt := listSlot_lt ht (lt_of_lt_of_le hm hw)
  have hge : ¬ listSlot s lay t m < base s := by unfold listSlot; omega
  have hsub : listSlot s lay t m - base s = (keys s lay).idxOf t * wid s lay + m := by
    unfold listSlot; omega
  have hdiv : (listSlot s lay t m - base s) / wid s lay = (keys s lay).idxOf t := by
    rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (listSlot s lay t m - base s) % wid s lay = m := by
    rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [fillA, hge, hlt, ↓reduceIte, hdiv, hmod, getD_idxOf_key ht, hm]

/-- Every coefficient slot lies between the second and third base indices. -/
theorem coefSlot_bounds {z m : ℕ} (hz : z < (posIds s lay).length) (hm : m < wid s lay) :
    base2 s lay ≤ coefSlot s lay z m ∧ coefSlot s lay z m < base3 s lay := by
  unfold coefSlot base3
  constructor
  · omega
  · have : z * wid s lay + m < (posIds s lay).length * wid s lay := by
      calc z * wid s lay + m < (z + 1) * wid s lay := by rw [Nat.succ_mul]; omega
        _ ≤ (posIds s lay).length * wid s lay := Nat.mul_le_mul_right _ hz
    omega

/-- The filled assignment at a coefficient slot is the `1 × 1` matrix of its coefficient. -/
theorem fill_coef {z m : ℕ} (hz : z < (posIds s lay).length) (hm : m < wid s lay) :
    fillA s lay A v a (coefSlot s lay z m) = cM (a z m) := by
  obtain ⟨h1, h2⟩ := coefSlot_bounds hz hm
  have hb := (base_le_base2 (s := s) (lay := lay))
  have hge : ¬ coefSlot s lay z m < base s := by omega
  have hge2 : ¬ coefSlot s lay z m < base2 s lay := by omega
  have hsub : coefSlot s lay z m - base2 s lay = z * wid s lay + m := by unfold coefSlot; omega
  have hdiv : (coefSlot s lay z m - base2 s lay) / wid s lay = z := by
    rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (coefSlot s lay z m - base2 s lay) % wid s lay = m := by
    rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [fillA, hge, hge2, h2, ↓reduceIte, hdiv, hmod]

/-- The filled assignment at the `x`-th unit slot is the unit column `x` of length `P`. -/
theorem fill_unitP {x : ℕ} (hx : x < lay.P) : fillA s lay A v a (unitP s lay x) = unitCol lay.P x := by
  have h1 := (base_le_base2 (s := s) (lay := lay))
  have h2 := (base2_le_base3 (s := s) (lay := lay))
  unfold unitP
  have c1 : ¬ base3 s lay + x < base s := by omega
  have c2 : ¬ base3 s lay + x < base2 s lay := by omega
  have c3 : ¬ base3 s lay + x < base3 s lay := by omega
  have c4 : base3 s lay + x < base3 s lay + lay.P := by omega
  simp only [fillA, c1, c2, c3, c4, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The filled assignment at the `x`-th pair unit slot is the unit column `x` of length `P²`. -/
theorem fill_unitPP {x : ℕ} : fillA s lay A v a (unitPP s lay x) = unitCol (lay.P * lay.P) x := by
  have h1 := (base_le_base2 (s := s) (lay := lay))
  have h2 := (base2_le_base3 (s := s) (lay := lay))
  unfold unitPP
  have c1 : ¬ base3 s lay + lay.P + x < base s := by omega
  have c2 : ¬ base3 s lay + lay.P + x < base2 s lay := by omega
  have c3 : ¬ base3 s lay + lay.P + x < base3 s lay := by omega
  have c4 : ¬ base3 s lay + lay.P + x < base3 s lay + lay.P := by omega
  have c5 : base3 s lay + lay.P + x - base3 s lay - lay.P = x := by omega
  simp only [fillA, c1, c2, c3, c4, ↓reduceIte, c5]

/-! ### Token lists read only their slots -/

/-- The slots read by a token list. -/
def slotsOf (ts : List MTok) : List ℕ := ts.filterMap fun t => if t.1 = 0 then some t.2.1 else none

/-- A slot is read by a program exactly when one of its tokens reads that slot. -/
theorem mem_slotsOf {ts : List MTok} {k : ℕ} : k ∈ slotsOf ts ↔ ∃ t ∈ ts, t.1 = 0 ∧ t.2.1 = k := by
  simp only [slotsOf, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]

/-- A step of the flat matrix machine depends only on the matrix read by the token. -/
theorem mstep_fcongr {mat mat' : ℕ → FM} {rows cols : ℕ → ℕ} {t : MTok}
    (ht : t.1 = 0 → mat t.2.1 = mat' t.2.1) (st : Option (List (ℕ × ℕ × FM))) :
    mstep (fOps mat) rows cols st t = mstep (fOps mat') rows cols st t := by
  rcases st with _ | st
  · cases t; rfl
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | op, k, z⟩
  · simp only [mstep, fOps]
    rw [ht rfl]
  all_goals rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩ <;> rfl

/-- Running the flat matrix machine depends only on the matrices at the slots the program reads. -/
theorem foldl_fcongr {mat mat' : ℕ → FM} {rows cols : ℕ → ℕ} :
    ∀ (ts : List MTok), (∀ k ∈ slotsOf ts, mat k = mat' k) → ∀ st : Option (List (ℕ × ℕ × FM)),
      ts.foldl (mstep (fOps mat) rows cols) st = ts.foldl (mstep (fOps mat') rows cols) st
  | [], _, _ => rfl
  | t :: ts, h, st => by
    rw [List.foldl_cons, List.foldl_cons, mstep_fcongr (fun h0 => h _ (mem_slotsOf.2 ⟨t, List.mem_cons_self, h0, rfl⟩))]
    exact foldl_fcongr ts (fun k hk => h k (by
      obtain ⟨u, hu, h1, h2⟩ := mem_slotsOf.1 hk
      exact mem_slotsOf.2 ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩)) _

/-- **A token list reads only its slots.** -/
theorem mres_congr {mat mat' : ℕ → FM} {rows cols : ℕ → ℕ} {ts : List MTok}
    (h : ∀ k ∈ slotsOf ts, mat k = mat' k) : mres (fOps mat) rows cols ts = mres (fOps mat') rows cols ts := by
  unfold mres
  rw [foldl_fcongr ts h]

/-! ### The rule values read only old slots and list slots -/

/-- A token list reads only slots below `b`. -/
def ReadsBelow (b : ℕ) (ts : List MTok) : Prop := ∀ k ∈ slotsOf ts, k < b

/-- Programs reading only slots below `b` are closed under appending. -/
theorem readsBelow_append {b : ℕ} {x y : List MTok} (hx : ReadsBelow b x) (hy : ReadsBelow b y) :
    ReadsBelow b (x ++ y) := by
  intro k hk
  obtain ⟨t, ht, h1, h2⟩ := mem_slotsOf.1 hk
  rcases List.mem_append.1 ht with ht | ht
  · exact hx k (mem_slotsOf.2 ⟨t, ht, h1, h2⟩)
  · exact hy k (mem_slotsOf.2 ⟨t, ht, h1, h2⟩)

/-- A binary token expression of two expressions reading below `b` reads below `b`. -/
theorem readsBelow_bin {b op : ℕ} (hop : op ≠ 0) {x y : List MTok} (hx : ReadsBelow b x)
    (hy : ReadsBelow b y) : ReadsBelow b (bin x y op) := by
  refine readsBelow_append (readsBelow_append hx hy) ?_
  intro k hk
  obtain ⟨t, ht, h1, -⟩ := mem_slotsOf.1 hk
  simp only [List.mem_singleton] at ht
  subst ht
  exact absurd h1 hop

/-- An identity token reads below every bound. -/
theorem readsBelow_id {b n : ℕ} : ReadsBelow b [((1, n, 0) : MTok)] := by
  intro k hk
  obtain ⟨t, ht, h1, -⟩ := mem_slotsOf.1 hk
  simp only [List.mem_singleton] at ht
  subst ht
  exact absurd h1 Nat.one_ne_zero

/-- A slot token below `b` reads only slots below `b`. -/
theorem readsBelow_slotTok {b k : ℕ} (hk : k < b) : ReadsBelow b (slotTok k) := by
  intro k' hk'
  obtain ⟨t, ht, -, h2⟩ := mem_slotsOf.1 hk'
  simp only [slotTok, List.mem_singleton] at ht
  subst ht
  exact h2 ▸ hk

/-- The empty program reads no slots. -/
theorem readsBelow_nil {b : ℕ} : ReadsBelow b [] := by
  intro k hk
  simp [slotsOf] at hk

/-- Looking up a token expression in a list of expressions reading below `b` gives one reading
    below `b`. -/
theorem readsBelow_getD {b : ℕ} {l : List (ℕ × List MTok)} (h : ∀ y ∈ l, ReadsBelow b y.2) (e : ℕ) :
    ReadsBelow b (l.getD e (0, [])).2 := by
  rw [List.getD_eq_getElem?_getD]
  cases he : l[e]? with
  | none => exact readsBelow_nil
  | some y => exact h y (List.mem_of_getElem? he)

variable (heb : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
include heb

/-- Every decomposition token expression reads below `base2`. -/
theorem decToks_reads (ci cj : ℕ) : ∀ y ∈ decToks s ci cj, ReadsBelow (base2 s lay) y.2 := by
  have hb := (base_le_base2 (s := s) (lay := lay))
  have sl : ∀ c l, ∀ x ∈ s.eblk c l, ReadsBelow (base2 s lay) (slotTok x.2.2) := fun c l x hx =>
    readsBelow_slotTok (lt_of_lt_of_le (heb c l x hx) hb)
  intro y hy
  unfold decToks at hy
  split_ifs at hy with h1 h2 h2
  · simp only [List.mem_singleton] at hy; subst hy; exact readsBelow_id
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact sl _ _ x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact sl _ _ x hx
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have hz' := sl _ _ z hz
    have hx' := sl _ _ x hx
    intro k hk
    obtain ⟨t, ht, h1, h2⟩ := mem_slotsOf.1 hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact hz' k (mem_slotsOf.2 ⟨_, List.mem_singleton_self _, h1, h2⟩)
    · exact hx' k (mem_slotsOf.2 ⟨_, List.mem_singleton_self _, h1, h2⟩)
    all_goals simp at h1

/-- Every old-object decomposition token expression reads below `base2`. -/
theorem odecToks_reads (o : ℕ) : ∀ y ∈ odecToks s o, ReadsBelow (base2 s lay) y.2 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact readsBelow_slotTok (lt_of_lt_of_le (heb _ _ x hx) base_le_base2)

omit heb in
/-- All list slots of a listed key lie below the second base index. -/
theorem listSlots_lt {t : Key} (ht : t ∈ keys s lay) : ∀ v ∈ listSlots s lay t, v < base2 s lay := by
  intro v hv
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
  exact listSlot_lt ht (lt_of_lt_of_le (List.mem_range.1 hm) (nOf_le_wid ht))

omit heb in
/-- The kind key `(0, k, [], i, 0)` is a key of the layout. -/
theorem mem_keys0 {k i : ℕ} (hk : k < lay.kinds.length) (hi : i ∈ names s) : ((0, k, [], i, 0) : Key) ∈ keys s lay := by
  unfold keys
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨k, hk, i, hi, rfl⟩))

omit heb in
/-- The fill key `(1, 0, l, i, 0)` is a key of the layout. -/
theorem mem_keys1 {l : List ℕ} {i : ℕ} (hl : l ∈ lay.fills) (hi : i ∈ names s) :
    ((1, 0, l, i, 0) : Key) ∈ keys s lay := by
  unfold keys
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨l, hl, i, hi, rfl⟩))

omit heb in
/-- The kind pair key `(2, k, [], i, j)` is a key of the layout. -/
theorem mem_keys2 {k i j : ℕ} (hk : k < lay.kinds.length) (hi : i ∈ names s) (hj : j ∈ names s) :
    ((2, k, [], i, j) : Key) ∈ keys s lay := by
  unfold keys
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, i, hi, j, hj, rfl⟩)

omit heb in
/-- The fill pair key `(3, 0, l, i, j)` is a key of the layout. -/
theorem mem_keys3 {l : List ℕ} {i j : ℕ} (hl : l ∈ lay.fills) (hi : i ∈ names s) (hj : j ∈ names s) :
    ((3, 0, l, i, j) : Key) ∈ keys s lay := by
  unfold keys
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨l, hl, i, hi, j, hj, rfl⟩

omit heb in
/-- The fill of every piece is a listed fill. -/
theorem mem_fills_piece {p : ℕ × List ℕ × ℕ} (hp : p ∈ lay.pieces) : p.2.1 ∈ lay.fills := by
  unfold EvenLayout.fills
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, (List.mem_tails _ _).2 (List.suffix_refl _)⟩)

omit heb in
/-- If `c :: l` is a listed fill, so is `l`, and `c` lies in the fill of some piece. -/
theorem fills_cons {c : ℕ} {l : List ℕ} (h : c :: l ∈ lay.fills) :
    l ∈ lay.fills ∧ ∃ p ∈ lay.pieces, c ∈ p.2.1 := by
  unfold EvenLayout.fills at h ⊢
  rcases List.mem_cons.1 h with h | h
  · exact absurd h (List.cons_ne_nil _ _)
  · obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 h
    have hs := (List.mem_tails _ _).1 ht
    refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, (List.mem_tails _ _).2
      ((List.suffix_cons c l).trans hs)⟩), p, hp, hs.subset List.mem_cons_self⟩

omit heb in
/-- Under the layout conditions, every even entry of a piece fill is twice a kind index. -/
theorem kind_of_slot (hok : LayOK s lay) {p : ℕ × List ℕ × ℕ} (hp : p ∈ lay.pieces) {c : ℕ} (hc : c ∈ p.2.1)
    (h2 : c % 2 = 0) : c / 2 < lay.kinds.length := by
  have := hok.slots p hp c hc
  unfold decSlot at this
  simp only [h2, ↓reduceIte] at this
  by_contra hn
  exact this (by simp [hn])

omit heb in
/-- Under the layout conditions, the slot token of every piece reads below `base2`. -/
theorem readsBelow_pslot (hok : LayOK s lay) {p : ℕ × List ℕ × ℕ} (hp : p ∈ lay.pieces) :
    ReadsBelow (base2 s lay) (slotTok (pslot p)) :=
  readsBelow_slotTok (lt_of_lt_of_le (hok.slotIdx p hp) base_le_base2)

omit heb in
/-- The slot token of every list slot of a key reads below `base2`. -/
theorem readsBelow_listSlot {t : Key} (ht : t ∈ keys s lay) {v : ℕ} (hv : v ∈ listSlots s lay t) :
    ReadsBelow (base2 s lay) (slotTok v) := readsBelow_slotTok (listSlots_lt ht v hv)

end SymPlGH.Decision.Even.Cert
