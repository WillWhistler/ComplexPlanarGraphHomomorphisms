module

public import SymPlGH.Paper.RealHadamard.PrefixSumsPairing
public import SymPlGH.Paper.RealHadamard.PrefixSumsReading

/-!
# The reading imbalance from prefix sums

Read the colours of a run in reverse elimination order, each colour as `b` binary digits. A node
`u` of the reading tree fixes the colours of the first `j = |u| / b` variables of the reading
order and the first `|u| mod b` digits of the next one. The signed imbalance below `u` is the
sum, over the colours `d` of the next variable compatible with those digits, of one prefix sum
at the boundary of that variable (`readingValue`). This is computed from the codes of the graph
and of the run alone, and it equals the reading imbalance of the free `H` sum
(`readingValue_eq`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

/-! ### Digits -/

/-- The value of binary digits, most significant first. -/
def bitsValue : List Bool → ℕ
  | [] => 0
  | c :: cs => c.toNat * 2 ^ cs.length + bitsValue cs

theorem digits_succ (b d : ℕ) : digits (b + 1) d = d.testBit b :: digits b d := by
  unfold digits
  rw [List.ofFn_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_cancel]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  congr 1
  omega

theorem bitsValue_digits (b d : ℕ) : bitsValue (digits b d) = d % 2 ^ b := by
  induction b with
  | zero => simp [digits, bitsValue, Nat.mod_one]
  | succ b ih =>
    rw [digits_succ, bitsValue, ih, length_digits, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    have h2 : d / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : d / 2 ^ b % 2 = 0 ∨ d / 2 ^ b % 2 = 1) with h | h
    · simp [h]
    · simp [h]; ring

/-- Digits determine a value below `2^b`. -/
theorem digits_eq_iff {b d : ℕ} (hd : d < 2 ^ b) (c : List Bool) :
    digits b d = c ↔ d = bitsValue c ∧ digits b (bitsValue c) = c := by
  constructor
  · rintro rfl
    rw [bitsValue_digits, Nat.mod_eq_of_lt hd]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact h

/-! ### Prefixes of a code -/

theorem prefix_append_iff_of_length {u a c : List Bool} (h : a.length ≤ u.length) :
    u <+: a ++ c ↔ u.take a.length = a ∧ u.drop a.length <+: c := by
  constructor
  · intro hu
    rw [List.prefix_iff_eq_take] at hu
    rw [List.take_append, List.take_of_length_le (by omega)] at hu
    refine ⟨?_, ?_⟩
    · rw [hu, List.take_left' rfl]
    · rw [hu, List.drop_left' rfl]
      exact List.take_prefix _ _
  · rintro ⟨h1, h2⟩
    rw [← List.take_append_drop a.length u, h1]
    exact (List.prefix_append_right_inj a).mpr h2

theorem prefix_of_length_le_iff {u a c : List Bool} (h : u.length ≤ a.length) :
    u <+: a ++ c ↔ a.take u.length = u := by
  rw [List.prefix_iff_eq_take, List.take_append_of_le_length h]
  exact eq_comm

/-- A node of depth `j b + r` (`r < b`) is a prefix of the concatenated `b`-bit codes when the
first `j` codes are the first `j` blocks of the node and the next code begins with the rest. -/
theorem prefix_flatMap_iff {α : Type} (f : α → List Bool) {b : ℕ} (hb : 0 < b)
    (hf : ∀ x, (f x).length = b) :
    ∀ (l : List α) (u : List Bool), u.length / b < l.length →
      (u <+: l.flatMap f ↔
        (∀ i < u.length / b, l[i]?.map f = some ((u.drop (i * b)).take b)) ∧
          l[u.length / b]?.map (fun y => (f y).take (u.length % b)) =
            some (u.drop (u.length / b * b))) := by
  intro l
  induction l with
  | nil => intro u hj; simp at hj
  | cons x l ih =>
    intro u hj
    rw [List.flatMap_cons]
    by_cases hu : u.length < b
    · have h0 : u.length / b = 0 := Nat.div_eq_of_lt hu
      rw [prefix_of_length_le_iff (by rw [hf]; omega), h0, Nat.mod_eq_of_lt hu]
      simp only [Nat.not_lt_zero, false_imp_iff, implies_true, true_and, zero_mul,
        List.drop_zero, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
    · have hge : b ≤ u.length := by omega
      have hlen : (u.drop b).length = u.length - b := List.length_drop
      have hdiv : u.length / b = (u.drop b).length / b + 1 := by
        rw [hlen, ← Nat.sub_add_cancel hge, Nat.add_div_right _ hb, Nat.add_sub_cancel]
      have hmod : u.length % b = (u.drop b).length % b := by
        rw [hlen, ← Nat.sub_add_cancel hge, Nat.add_mod_right, Nat.add_sub_cancel]
      have hj' : (u.drop b).length / b < l.length := by
        simp only [List.length_cons] at hj
        omega
      rw [prefix_append_iff_of_length (by rw [hf]; exact hge), hf, ih (u.drop b) hj', hdiv,
        hmod]
      have hdrop : ∀ i, u.drop ((i + 1) * b) = (u.drop b).drop (i * b) := by
        intro i
        rw [List.drop_drop]
        congr 1
        ring
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i hi => ?_, ?_⟩
        · rcases i with _ | i
          · simp [← h1]
          · rw [List.getElem?_cons_succ, hdrop]
            exact h2 i (by omega)
        · rw [List.getElem?_cons_succ, show ((u.drop b).length / b + 1) * b =
            b + (u.drop b).length / b * b by ring, ← List.drop_drop]
          exact h3
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun i hi => ?_, ?_⟩
        · have := h1 0 (Nat.succ_pos _)
          simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, zero_mul,
            List.drop_zero] at this
          exact this.symm
        · have := h1 (i + 1) (Nat.succ_lt_succ hi)
          rwa [List.getElem?_cons_succ, hdrop] at this
        · rw [List.getElem?_cons_succ, show ((u.drop b).length / b + 1) * b =
            b + (u.drop b).length / b * b by ring, ← List.drop_drop] at h2
          exact h2

/-! ### Blocks of a word -/

/-- The `i`-th block of `b` digits of a word. -/
def chunkOf (b : ℕ) (u : List Bool) (i : ℕ) : List Bool := (u.drop (i * b)).take b

theorem chunkOf_of_prefix {b : ℕ} {u c : List Bool} (h : u <+: c) {i : ℕ}
    (hi : (i + 1) * b ≤ u.length) : chunkOf b u i = chunkOf b c i := by
  rw [List.prefix_iff_eq_take] at h
  unfold chunkOf
  rw [h, List.drop_take, List.take_take, min_eq_left (by rw [Nat.succ_mul] at hi; omega)]

theorem chunkOf_flatMap {α : Type} (f : α → List Bool) {b : ℕ} (hf : ∀ x, (f x).length = b) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), chunkOf b (l.flatMap f) i = f (l[i]'hi) := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons x l ih =>
    intro i hi
    rcases i with _ | i
    · simp only [chunkOf, zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_left' (hf x)]
    · simp only [chunkOf, List.flatMap_cons, List.getElem_cons_succ] at ih ⊢
      rw [show (i + 1) * b = (f x).length + i * b by rw [hf]; ring, ← List.drop_drop,
        List.drop_left' rfl]
      exact ih i (by simpa using hi)

theorem eq_of_chunkOf {b : ℕ} :
    ∀ (n : ℕ) (x y : List Bool), x.length = n * b → y.length = n * b →
      (∀ i < n, chunkOf b x i = chunkOf b y i) → x = y := by
  intro n
  induction n with
  | zero => intro x y hx hy _; simp at hx hy; rw [hx, hy]
  | succ n ih =>
    intro x y hx hy h
    rw [← List.take_append_drop b x, ← List.take_append_drop b y]
    have h0 := h 0 (Nat.succ_pos _)
    simp only [chunkOf, zero_mul, List.drop_zero] at h0
    rw [h0, ih (x.drop b) (y.drop b) (by rw [List.length_drop, hx]; ring_nf; omega)
      (by rw [List.length_drop, hy]; ring_nf; omega) (fun i hi => ?_)]
    have := h (i + 1) (by omega)
    simp only [chunkOf] at this ⊢
    rwa [show (i + 1) * b = b + i * b by ring, ← List.drop_drop, ← List.drop_drop] at this

/-! ### The reading value from codes -/

/-- The reading order from codes. -/
def codeOrder (codes : List StepCode) : List ℕ := (codes.flatMap stepRemoved).reverse

/-- The number of variables removed after the first `k` coded steps. -/
def codeSuffixLen (codes : List StepCode) (k : ℕ) : ℕ :=
  ((codes.drop k).flatMap stepRemoved).length

/-- The boundary of position `p`, from codes. -/
def codeBoundary (codes : List StepCode) (p : ℕ) : ℕ :=
  ((List.range codes.length).filter fun k => decide (p < codeSuffixLen codes (k + 1))).length

/-- The unread variables at the boundary of position `p`, from codes. -/
def codeUnread (codes : List StepCode) (p : ℕ) : List ℕ :=
  ((codeOrder codes).take (codeSuffixLen codes (codeBoundary codes p))).drop (p + 1)

/-- The values of the complete blocks of a word. -/
def readValues (b : ℕ) (u : List Bool) : List ℕ :=
  (List.range (u.length / b)).map fun i => bitsValue (chunkOf b u i)

/-- Every complete block of the word is the code of a colour below `q`. -/
def readValid (q b : ℕ) (u : List Bool) : Bool :=
  (List.range (u.length / b)).all fun i =>
    decide (digits b (bitsValue (chunkOf b u i)) = chunkOf b u i) &&
      decide (bitsValue (chunkOf b u i) < q)

/-- The colours of a prefix: the read values on the read variables, `d` on the next one. -/
def assignList (n : ℕ) (ord vals : List ℕ) (d : ℕ) : List ℕ :=
  (List.range n).map fun y =>
    if ord.idxOf y < vals.length then vals.getD (ord.idxOf y) 0
    else if ord.idxOf y = vals.length then d else 0

variable {q : ℕ}

/-- **The reading value from codes**: the signed imbalance below the node `u` of the reading
tree, as a sum of prefix sums at the boundary of the next variable. -/
def readingValue (H : Matrix (Fin q) (Fin q) ℤ) (edges : List (ℕ × ℕ)) (sides : List Bool)
    (codes : List StepCode) (b : ℕ) (u : List Bool) : ℤ :=
  if readValid q b u then
    if u.length / b < (codeOrder codes).length then
      ((List.range q).map fun d =>
        if (digits b d).take (u.length % b) = u.drop (u.length / b * b) then
          codePrefixValue H edges sides codes (codeBoundary codes (u.length / b))
            (assignList sides.length (codeOrder codes) (readValues b u) d)
            (codeUnread codes (u.length / b))
        else 0).sum
    else codePrefixValue H edges sides codes 0
      (assignList sides.length (codeOrder codes) (readValues b u) 0) []
  else 0

section Translate

variable {n m : ℕ}

theorem removed_map (ss : List (EulerStep (Fin n) (Fin m))) :
    (ss.map EulerStep.code).flatMap stepRemoved = (ss.flatMap EulerStep.menu).map Fin.val := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    congr 1
    cases s <;> simp [stepRemoved, EulerStep.code, EulerStep.menu]

theorem codeOrder_map (ss : List (EulerStep (Fin n) (Fin m))) :
    codeOrder (ss.map EulerStep.code) = (readingOrder ss).map Fin.val := by
  rw [codeOrder, removed_map, readingOrder, List.map_reverse]

theorem codeSuffixLen_map (ss : List (EulerStep (Fin n) (Fin m))) (k : ℕ) :
    codeSuffixLen (ss.map EulerStep.code) k = suffixLen ss k := by
  rw [codeSuffixLen, ← List.map_drop, removed_map, List.length_map, suffixLen]

theorem codeBoundary_map (ss : List (EulerStep (Fin n) (Fin m))) (p : ℕ) :
    codeBoundary (ss.map EulerStep.code) p = boundaryOf ss p := by
  simp only [codeBoundary, boundaryOf, List.length_map, codeSuffixLen_map]

theorem codeUnread_map (ss : List (EulerStep (Fin n) (Fin m))) (p : ℕ) :
    codeUnread (ss.map EulerStep.code) p = (unreadAt ss p).map Fin.val := by
  rw [codeUnread, codeBoundary_map, codeSuffixLen_map, codeOrder_map, unreadAt, List.map_drop,
    List.map_take]

end Translate

theorem readValid_iff (b : ℕ) (u : List Bool) :
    readValid q b u = true ↔ ∀ i < u.length / b,
      digits b (bitsValue (chunkOf b u i)) = chunkOf b u i ∧ bitsValue (chunkOf b u i) < q := by
  simp [readValid]

theorem sum_range_eq_sum_fin (f : ℕ → ℤ) : ((List.range q).map f).sum = ∑ d : Fin q, f d.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-! ### The reading value is the reading imbalance -/

section Main

variable {g : GraphCode} {hg : g.Valid}
  {ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))}

theorem readingOrder_length (hss : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss)
    (hfull : (FlatState.initial.run ss : FlatState _ _).alive = ∅) :
    (readingOrder ss).length = g.vertices := by
  have h2 : (readingOrder ss).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (mem_readingOrder hss hfull x)
  rw [← List.toFinset_card_of_nodup (readingOrder_nodup hss), h2, Finset.card_univ,
    Fintype.card_fin]

theorem prefix_code_iff {n : ℕ} {b : ℕ} (hb : 0 < b) (hq : q ≤ 2 ^ b) (ord : List (Fin n))
    (u : List Bool) (hj : u.length / b < ord.length)
    (hvalid : ∀ i < u.length / b,
      digits b (bitsValue (chunkOf b u i)) = chunkOf b u i ∧ bitsValue (chunkOf b u i) < q)
    (a : Fin n → Fin q) :
    u <+: colouringDigits b ord a ↔
      (∀ i (hi : i < u.length / b), (a (ord[i]'(by omega))).val = bitsValue (chunkOf b u i)) ∧
        (digits b (a (ord[u.length / b]'hj)).val).take (u.length % b) =
          u.drop (u.length / b * b) := by
  rw [colouringDigits, prefix_flatMap_iff (fun y => digits b (a y).val) hb
    (fun _ => length_digits _ _) ord u hj]
  refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_) ?_
  · rw [List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq,
      digits_eq_iff (lt_of_lt_of_le (a _).2 hq)]
    exact ⟨fun h => h.1, fun h => ⟨h, (hvalid i hi).1⟩⟩
  · rw [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq]

theorem not_prefix_of_invalid {n : ℕ} {b : ℕ} (hq : q ≤ 2 ^ b) (ord : List (Fin n))
    (u : List Bool) (hu : u.length ≤ ord.length * b)
    (hv : ¬ ∀ i < u.length / b,
      digits b (bitsValue (chunkOf b u i)) = chunkOf b u i ∧ bitsValue (chunkOf b u i) < q)
    (a : Fin n → Fin q) : ¬ u <+: colouringDigits b ord a := by
  intro hpre
  push Not at hv
  obtain ⟨i, hi, hbad⟩ := hv
  have hib : (i + 1) * b ≤ u.length :=
    (Nat.mul_le_mul_right b (by omega : i + 1 ≤ u.length / b)).trans (Nat.div_mul_le_self _ _)
  have hord : i < ord.length := by
    by_contra h
    have : ord.length * b ≤ i * b := Nat.mul_le_mul_right b (by omega)
    rw [Nat.succ_mul] at hib
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · simp [h0] at hi
      · exact h0
    omega
  have hc := chunkOf_of_prefix hpre hib
  rw [colouringDigits, chunkOf_flatMap _ (fun _ => length_digits _ _) ord i hord] at hc
  have hx := (a (ord[i]'hord)).2
  rw [hc, bitsValue_digits, Nat.mod_eq_of_lt (lt_of_lt_of_le hx hq)] at hbad
  exact absurd (hbad rfl) (not_le.mpr hx)

theorem toFinset_sdiff_of_nodup {α : Type} [DecidableEq α] {A B : List α}
    (h : (A ++ B).Nodup) : (A ++ B).toFinset \ B.toFinset = A.toFinset := by
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · intro hx
    exact ⟨Or.inl hx, fun hB => (List.nodup_append.mp h).2.2 x hx x hB rfl⟩

theorem idxOf_map_val {n : ℕ} {ord : List (Fin n)} (hnd : ord.Nodup) (i : ℕ)
    (hi : i < ord.length) : (ord.map Fin.val).idxOf (ord[i]'hi).val = i := by
  have hnd' : (ord.map Fin.val).Nodup := hnd.map Fin.val_injective
  have := List.get_idxOf hnd' ⟨i, by simpa using hi⟩
  simpa using this

theorem assignList_getD (n : ℕ) (ord vals : List ℕ) (d y : ℕ) (hy : y < n) :
    (assignList n ord vals d).getD y 0 =
      if ord.idxOf y < vals.length then vals.getD (ord.idxOf y) 0
      else if ord.idxOf y = vals.length then d else 0 := by
  simp [assignList, List.getD_eq_getElem?_getD, hy]

theorem flatMap_sublist_drop {α β : Type} (f : α → List β) (l : List α) (k : ℕ) :
    ((l.drop k).flatMap f).Sublist (l.flatMap f) := by
  have := List.sublist_append_right ((l.take k).flatMap f) ((l.drop k).flatMap f)
  rwa [← List.flatMap_append, List.take_append_drop] at this

variable {H : Matrix (Fin q) (Fin q) ℤ}

/-- **The reading value is the reading imbalance.** For a run that removes every vertex of a
graph code with a proper shore assignment, the reading value computed from the codes at any
node of depth at most `|V| b` is the signed imbalance below that node in the reading tree of the
free `H` sum, read in reverse elimination order with `b` digits per colour (`q ≤ 2^b`). -/
theorem readingValue_eq (hH : IsRealHadamard H) {side : Fin g.vertices → Bool}
    (hside : (g.toGraph hg).ProperSide side)
    (hss : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss)
    (hfull : (FlatState.initial.run ss : FlatState _ _).alive = ∅) {b : ℕ} (hb : 0 < b)
    (hq : q ≤ 2 ^ b) (hq0 : 0 < q) (u : List Bool) (hu : u.length ≤ g.vertices * b) :
    readingValue H g.edges (List.ofFn side) (ss.map EulerStep.code) b u =
      readingImbalance (freeWeight (g.toGraph hg) H side) b (readingOrder ss) u := by
  have hlen := readingOrder_length hss hfull
  have hnd := readingOrder_nodup hss
  have hall := mem_readingOrder hss hfull
  unfold readingValue
  rw [codeOrder_map, codeBoundary_map, codeUnread_map, List.length_ofFn, List.length_map]
  set ord := readingOrder ss with hord
  by_cases hv : readValid q b u = true
  · rw [ite_eq_left hv]
    have hvalid := (readValid_iff b u).mp hv
    set j := u.length / b with hjdef
    have hvals : (readValues b u).length = j := by simp [readValues, j]
    have hvalsget : ∀ i, i < j → (readValues b u).getD i 0 = bitsValue (chunkOf b u i) := by
      intro i hi
      simp [readValues, List.getD_eq_getElem?_getD, List.getElem?_range
          (show i < u.length / b from hi)]
    -- the colours prescribed by `assignList`, for a colour `d` of the next variable
    have hlt : ∀ (d : Fin q) (y : Fin g.vertices),
        (assignList g.vertices (ord.map Fin.val) (readValues b u) d.val).getD y.val 0 < q := by
      intro d y
      rw [assignList_getD _ _ _ _ _ y.2]
      split_ifs with h1 h2
      · rw [hvalsget _ (by omega)]
        exact (hvalid _ (by omega)).2
      · exact d.2
      · exact hq0
    have hβi : ∀ (d : Fin q) i (hi : i < ord.length),
        (assignList g.vertices (ord.map Fin.val) (readValues b u) d.val).getD (ord[i]'hi).val 0 =
          if i < j then bitsValue (chunkOf b u i) else if i = j then d.val else 0 := by
      intro d i hi
      rw [assignList_getD _ _ _ _ _ (ord[i]'hi).2, idxOf_map_val hnd i hi, hvals]
      split_ifs with h1 <;> first | exact hvalsget i h1 | rfl
    have hβlist : ∀ d : Fin q, List.ofFn (fun y : Fin g.vertices =>
        (⟨_, hlt d y⟩ : Fin q).val) =
          assignList g.vertices (ord.map Fin.val) (readValues b u) d.val := by
      intro d
      apply List.ext_getElem
      · simp [assignList]
      · intro i h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    by_cases hj : j < ord.length
    · rw [ite_eq_left hj]
      have hT := take_append_unreadAt ss hj
      have hndT : (ord.take (j + 1) ++ unreadAt ss j).Nodup := by
        rw [hT]
        exact List.nodup_reverse.mpr (List.Nodup.sublist (flatMap_sublist_drop _ ss _)
          hss.alive_split.2.2)
      set k := boundaryOf ss j with hk
      set U := unreadAt ss j with hU
      have hAk : (FlatState.initial.run (ss.take k) : FlatState _ _).alive =
          (ord.take (j + 1) ++ U).toFinset := by
        rw [hss.alive_take hfull k, hT, List.toFinset_reverse]
      have hsd : (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset =
          (ord.take (j + 1)).toFinset := by
        rw [hAk]
        exact toFinset_sdiff_of_nodup hndT
      have hUnd : U.Nodup := (List.nodup_append.mp hndT).2.1
      have hUA : ∀ y ∈ U, y ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive := by
        intro y hy
        rw [hAk]
        simp [hy]
      have hUlen : U.length ≤ 2 := unreadAt_length_le ss hj
      rw [sum_range_eq_sum_fin]
      unfold readingImbalance
      rw [← Finset.sum_fiberwise (Finset.univ.filter fun a => u <+: colouringDigits b ord a)
        (fun a => a (ord[j]'hj))]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.filter_filter]
      by_cases hd : (digits b d.val).take (u.length % b) = u.drop (j * b)
      · rw [ite_eq_left hd, ← hβlist d,
          codePrefixValue_eq hH g hg hside hss k _ U hUnd hUA hUlen, hsd]
        refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun a _ => rfl
        rw [prefix_code_iff hb hq ord u hj hvalid a]
        constructor
        · intro h
          have hall' : ∀ i (hi : i < j + 1),
              a (ord[i]'(by omega)) = ⟨_, hlt d (ord[i]'(by omega))⟩ :=
            fun i hi => h _ (List.mem_toFinset.mpr
              (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩))
          have hj' : a (ord[j]'hj) = d :=
            Fin.ext (by rw [hall' j (by omega), Fin.val_mk, hβi d j hj]; simp)
          refine ⟨⟨fun i hi => ?_, by rw [hj']; exact hd⟩, hj'⟩
          rw [hall' i (by omega), Fin.val_mk, hβi d i (by omega), ite_eq_left hi]
        · rintro ⟨⟨h1, -⟩, h3⟩ y hy
          obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hy)
          apply Fin.ext
          simp only [hβi d i (by omega)]
          split_ifs with hij hij'
          · exact h1 i hij
          · subst hij'
            rw [h3]
          · omega
      · rw [ite_eq_right hd]
        symm
        refine Finset.sum_eq_zero fun a ha => absurd ?_ hd
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ha).2
        have := ((prefix_code_iff hb hq ord u hj hvalid a).mp h1).2
        rwa [h2] at this
    · rw [ite_eq_right hj]
      have hjle : j ≤ g.vertices := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hu)
      have hjn : j = ord.length := by omega
      have h1 := Nat.div_mul_le_self u.length b
      rw [← hjdef, hjn] at h1
      have hul : u.length = ord.length * b := by
        rw [hlen] at h1 ⊢
        omega
      rw [← hβlist ⟨0, hq0⟩, show ([] : List ℕ) = ([] : List (Fin g.vertices)).map Fin.val from rfl,
        codePrefixValue_eq hH g hg hside hss 0 _ [] List.nodup_nil
        (by simp) (by simp)]
      unfold readingImbalance
      refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun a _ => rfl
      simp only [List.take_zero, FlatState.run, List.toFinset_nil, Finset.sdiff_empty,
        FlatState.initial, Finset.mem_univ, forall_const]
      have hβall : ∀ i (hi : i < ord.length),
          ((⟨_, hlt ⟨0, hq0⟩ (ord[i]'hi)⟩ : Fin q)).val = bitsValue (chunkOf b u i) := by
        intro i hi
        rw [Fin.val_mk, hβi _ i hi, ite_eq_left (by omega)]
      constructor
      · intro h
        have hcode : u = colouringDigits b ord a := by
          refine eq_of_chunkOf ord.length u _ hul (length_colouringDigits _ _ _) fun i hi => ?_
          rw [colouringDigits, chunkOf_flatMap _ (fun _ => length_digits _ _) ord i hi,
            h (ord[i]'hi), hβall i hi]
          exact (hvalid i (by omega)).1.symm
        rw [← hcode]
      · intro h y
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall y)
        have heq := h.eq_of_length (by rw [hul, length_colouringDigits])
        have hc := chunkOf_flatMap (fun y => digits b (a y).val) (fun _ => length_digits _ _)
          ord i hi
        rw [← colouringDigits, ← heq] at hc
        apply Fin.ext
        rw [hβall i hi]
        exact ((digits_eq_iff (lt_of_lt_of_le (a _).2 hq) (chunkOf b u i)).mp hc.symm).1
  · rw [ite_eq_right hv]
    symm
    unfold readingImbalance
    refine Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 ?_
    exact not_prefix_of_invalid hq ord u (by rw [hlen]; exact hu)
      (fun h => hv ((readValid_iff b u).mpr h)) a

end Main

end SymPlGH.Paper.RealHadamard
