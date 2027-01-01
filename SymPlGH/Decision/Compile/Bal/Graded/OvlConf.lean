module

public import SymPlGH.Decision.Compile.Bal.Graded.Checks

/-!
# The listed overlaps resolve

Section 44 (an irreducible string is sorted by factor; in each infinite factor the absence of opposite
neighbours leaves only one sign, and in each finite factor the number of copies is less than the order) and
Lemma 44.1 (for the two first choices that procedure continues to `L,M` with the same input and equal output
strings).

The exchange rules of the listed rules exchange letters of either sign, so a listed critical overlap may carry a
negative letter at a finite factor, and two irreducible strings of the same grade need not be equal then. They are
equal when they are reached from one string (`Factors.eq_of_reduce`), valid or not: for a factor `i` the sign word of
`i` (`Factors.sgnW`, the signs of the letters of `i` in order) changes only by the cancellations and deletions at
`i`, so at an infinite factor its exponent is kept, and at a finite factor of order `o` the lengths modulo `o` of the
runs of positive letters between the negative letters (`Factors.runs`) are kept. An irreducible string is sorted by
factor index (`Factors.sorted_of_irr`), so its letters of each factor are adjacent: at an infinite factor its sign
word has one sign and is fixed by the exponent, at a finite factor no run reaches the order and the sign word is
read back from its runs (`Factors.rdec_runs`); and a sorted string is fixed by its sign words (`Factors.eq_of_sgnW`).

Consequently the two complete reductions of the first-rule procedure from the two first choices of every listed
critical overlap end at the same string (`ovlEq_of_mem_overlaps`), which is the overlap conjunct of the
combinatorial conditions at the factor list of any factors (`overlaps_all_ovlEq`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

namespace Factors

variable {Φ : Factors}

/-! ### Sign words -/

/-- **The sign word of a factor** in a string: the signs of its letters, in order. -/
def sgnW (i : Fin Φ.n) (w : List (GLetter Φ.n)) : List Bool :=
  (w.filter fun a => decide (a.1 = i)).map Prod.snd

/-- The sign word of a factor is additive over appends. -/
theorem sgnW_append (i : Fin Φ.n) (u v : List (GLetter Φ.n)) : sgnW i (u ++ v) = sgnW i u ++ sgnW i v := by
  simp [sgnW, List.filter_append, List.map_append]

/-- The letters of factor `i` in a word are the letters `(i, b)` for `b` in its sign word. -/
theorem filter_eq_sgnW (i : Fin Φ.n) : ∀ w : List (GLetter Φ.n),
    (w.filter fun a => decide (a.1 = i)) = (sgnW i w).map fun b => (i, b)
  | [] => rfl
  | a :: w => by
    have ih := filter_eq_sgnW i w
    rw [show a :: w = [a] ++ w from rfl, List.filter_append, sgnW_append, List.map_append, ih]
    congr 1
    obtain ⟨j, c⟩ := a
    by_cases h : j = i
    · subst h; simp [sgnW]
    · simp [sgnW, h]

/-- The number of signs `b` in the sign word of factor `i` is the number of letters `(i, b)`. -/
theorem count_sgnW (i : Fin Φ.n) (b : Bool) : ∀ w : List (GLetter Φ.n), (sgnW i w).count b = w.count (i, b)
  | [] => rfl
  | a :: w => by
    have ih := count_sgnW i b w
    have e : sgnW i (a :: w) = sgnW i [a] ++ sgnW i w := sgnW_append i [a] w
    rw [e, List.count_append, ih, List.count_cons]
    obtain ⟨j, c⟩ := a
    by_cases hj : j = i
    · subst hj
      by_cases hc : c = b
      · subst hc; simp [sgnW]; omega
      · simp [sgnW, hc]
    · simp [sgnW, hj]

/-- The sign word of `k` copies of a letter of factor `i` is `k` copies of its sign. -/
theorem sgnW_replicate_self (i : Fin Φ.n) (k : ℕ) (s : Bool) :
    sgnW i (List.replicate k (i, s)) = List.replicate k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show (i, s) :: List.replicate k (i, s) = [(i, s)] ++ List.replicate k (i, s) from rfl,
      sgnW_append, ih]
    simp [sgnW, List.replicate_succ]

/-- A word without letters of factor `i` has empty sign word. -/
theorem sgnW_of_ne (i : Fin Φ.n) {w : List (GLetter Φ.n)} (h : ∀ a ∈ w, a.1 ≠ i) : sgnW i w = [] := by
  unfold sgnW
  rw [List.filter_eq_nil_iff.2 fun a ha => by simpa using h a ha]
  rfl

/-! ### Irreducible strings are sorted by factor index -/

/-- An irreducible string is sorted by factor. -/
theorem sorted_of_irr {v : List (GLetter Φ.n)} (hi : Φ.Irreducible v) : v.Pairwise fun a b => a.1 ≤ b.1 := by
  have hc : List.IsChain (fun a b : GLetter Φ.n => a.1 ≤ b.1) v := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b u w hv
    by_contra hlt
    rw [not_le] at hlt
    exact hi _ ⟨u, w, .exch a b, hlt, by simp [hv, Rule.lhs], rfl⟩
  have hm : List.IsChain (· ≤ ·) (v.map Prod.fst) := (List.isChain_map Prod.fst).2 hc
  exact List.pairwise_map.1 (List.isChain_iff_pairwise.1 hm)

/-- A string sorted by factor index is its letters below `i`, then those of `i`, then those above. -/
theorem split_sorted (i : Fin Φ.n) : ∀ v : List (GLetter Φ.n), (v.Pairwise fun a b => a.1 ≤ b.1) →
    v = (v.filter fun a => decide (a.1 < i)) ++ (v.filter fun a => decide (a.1 = i)) ++
      (v.filter fun a => decide (i < a.1))
  | [], _ => rfl
  | x :: t, h => by
    rw [List.pairwise_cons] at h
    have ih := split_sorted i t h.2
    rcases lt_trichotomy x.1 i with hx | hx | hx
    · have h1 : ¬ x.1 = i := ne_of_lt hx
      have h2 : ¬ i < x.1 := fun h' => lt_asymm hx h'
      simp only [List.filter_cons, decide_eq_true hx, h1, h2, decide_false, ite_true, Bool.false_eq_true,
        ite_false, List.cons_append]
      exact congrArg (x :: ·) ih
    · obtain ⟨j, c⟩ := x
      simp only at hx
      subst hx
      have h1 : (t.filter fun a => decide (a.1 < j)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by simpa using h.1 b hb
      rw [h1, List.nil_append] at ih
      simp only [List.filter_cons, lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false, decide_true,
        ite_true, h1, List.nil_append, List.cons_append]
      exact congrArg ((j, c) :: ·) ih
    · have h1 : (t.filter fun a => decide (a.1 < i)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          simpa using le_of_lt (lt_of_lt_of_le hx (h.1 b hb))
      have h2 : (t.filter fun a => decide (a.1 = i)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          simpa using ne_of_gt (lt_of_lt_of_le hx (h.1 b hb))
      have h3 : (t.filter fun a => decide (i < a.1)) = t :=
        List.filter_eq_self.2 fun b hb => by simpa using lt_of_lt_of_le hx (h.1 b hb)
      have h4 : ¬ x.1 < i := fun h' => lt_asymm hx h'
      have h5 : ¬ x.1 = i := ne_of_gt hx
      simp only [List.filter_cons, h4, h5, decide_false, Bool.false_eq_true, ite_false, decide_eq_true hx,
        ite_true, h1, h2, h3, List.nil_append]

/-- **A string sorted by factor index is fixed by its sign words.** -/
theorem eq_of_sgnW : ∀ {v₁ v₂ : List (GLetter Φ.n)}, (v₁.Pairwise fun a b => a.1 ≤ b.1) →
    (v₂.Pairwise fun a b => a.1 ≤ b.1) → (∀ i, sgnW i v₁ = sgnW i v₂) → v₁ = v₂
  | [], [], _, _, _ => rfl
  | [], y :: t, _, _, h => by
    have := h y.1
    simp [sgnW] at this
  | x :: t, [], _, _, h => by
    have := h x.1
    simp [sgnW] at this
  | x :: t, y :: t', h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hf : ∀ i, ((x :: t).filter fun a => decide (a.1 = i)) = ((y :: t').filter fun a => decide (a.1 = i)) :=
      fun i => by rw [filter_eq_sgnW, filter_eq_sgnW, h i]
    have hxy : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with hl | he | hl
      · have e := hf x.1
        have hn : ((y :: t').filter fun a => decide (a.1 = x.1)) = [] :=
          List.filter_eq_nil_iff.2 fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · simpa using (ne_of_lt hl).symm
            · simpa using (ne_of_lt (lt_of_lt_of_le hl (h₂.1 b hb))).symm
        rw [hn] at e
        simp at e
      · exact he
      · have e := hf y.1
        have hn : ((x :: t).filter fun a => decide (a.1 = y.1)) = [] :=
          List.filter_eq_nil_iff.2 fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · simpa using (ne_of_lt hl).symm
            · simpa using (ne_of_lt (lt_of_lt_of_le hl (h₁.1 b hb))).symm
        rw [hn] at e
        simp at e
    have e := hf x.1
    simp only [List.filter_cons, decide_true, ite_true, hxy] at e
    obtain ⟨rfl, -⟩ := List.cons.inj e
    refine congrArg (x :: ·) (eq_of_sgnW h₁.2 h₂.2 fun i => ?_)
    have e' := h i
    rw [show x :: t = [x] ++ t from rfl, show x :: t' = [x] ++ t' from rfl, sgnW_append, sgnW_append] at e'
    exact List.append_cancel_left e'

/-- The letters of a block of a sign word are adjacent in a sorted string. -/
theorem exists_block {v : List (GLetter Φ.n)} (hs : v.Pairwise fun a b => a.1 ≤ b.1) (i : Fin Φ.n)
    {p m q : List Bool} (h : sgnW i v = p ++ m ++ q) :
    ∃ A B : List (GLetter Φ.n), v = A ++ m.map (fun b => (i, b)) ++ B := by
  refine ⟨(v.filter fun a => decide (a.1 < i)) ++ p.map (fun b => (i, b)),
    q.map (fun b => (i, b)) ++ (v.filter fun a => decide (i < a.1)), ?_⟩
  conv_lhs => rw [split_sorted i v hs, filter_eq_sgnW, h]
  simp [List.map_append, List.append_assoc]

/-! ### Infinite factors: one sign, fixed by the exponent -/

/-- A sign list without adjacent opposite signs is constant. -/
theorem allEq_of_no_opp : ∀ l : List Bool, (∀ (p q : List Bool) (b : Bool), l ≠ p ++ b :: (!b) :: q) →
    (∀ x ∈ l, x = true) ∨ ∀ x ∈ l, x = false := by
  intro l hl
  have hc : List.IsChain (· = ·) l := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b u w hw
    by_contra hab
    have hb : b = !a := by cases a <;> cases b <;> simp_all
    exact hl u w a (by rw [hw, hb])
  have hp : l.Pairwise (· = ·) := List.isChain_iff_pairwise.1 hc
  cases l with
  | nil => exact Or.inl fun x hx => absurd hx List.not_mem_nil
  | cons a t =>
    rw [List.pairwise_cons] at hp
    have hall : ∀ x ∈ a :: t, x = a := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact (hp.1 x hx).symm
    cases a
    · exact Or.inr hall
    · exact Or.inl hall

/-- In an infinite factor an irreducible string has no adjacent opposite signs. -/
theorem no_opp_of_irr {v : List (GLetter Φ.n)} (hi : Φ.Irreducible v) {i : Fin Φ.n} (h0 : Φ.ord i = 0) :
    ∀ (p q : List Bool) (b : Bool), sgnW i v ≠ p ++ b :: (!b) :: q := by
  intro p q b h
  obtain ⟨A, B, hv⟩ := exists_block (sorted_of_irr hi) i (p := p) (q := q) (m := [b, !b]) (by rw [h]; simp)
  exact hi _ ⟨A, B, .cancel i b, h0, by rw [hv]; simp [Rule.lhs], rfl⟩

/-- The exponent of a factor in a word is the number of positive minus the number of negative
    signs. -/
theorem expo_eq_sgnW (w : List (GLetter Φ.n)) (i : Fin Φ.n) :
    Φ.expo w i = ((sgnW i w).count true : ℤ) - (sgnW i w).count false := by
  rw [expo_eq_count, count_sgnW, count_sgnW]

/-- At an infinite factor the sign word of an irreducible string is fixed by the exponent. -/
theorem sgnW_eq_of_expo {v₁ v₂ : List (GLetter Φ.n)} (hi₁ : Φ.Irreducible v₁) (hi₂ : Φ.Irreducible v₂)
    {i : Fin Φ.n} (h0 : Φ.ord i = 0) (he : Φ.expo v₁ i = Φ.expo v₂ i) : sgnW i v₁ = sgnW i v₂ := by
  rw [expo_eq_sgnW, expo_eq_sgnW] at he
  have key : ∀ l : List Bool, ((∀ x ∈ l, x = true) ∨ ∀ x ∈ l, x = false) →
      (l = List.replicate (l.count true) true ∧ l.count false = 0) ∨
        (l = List.replicate (l.count false) false ∧ l.count true = 0) := by
    intro l hl
    rcases hl with hl | hl
    · left
      refine ⟨List.eq_replicate_iff.2 ⟨(List.count_eq_length.2 fun x hx => by simp [hl x hx]).symm, hl⟩,
        List.count_eq_zero.2 fun hx => by simpa using hl false hx⟩
    · right
      refine ⟨List.eq_replicate_iff.2 ⟨(List.count_eq_length.2 fun x hx => by simp [hl x hx]).symm, hl⟩,
        List.count_eq_zero.2 fun hx => by simpa using hl true hx⟩
  rcases key _ (allEq_of_no_opp _ (no_opp_of_irr hi₁ h0)) with ⟨e₁, z₁⟩ | ⟨e₁, z₁⟩ <;>
    rcases key _ (allEq_of_no_opp _ (no_opp_of_irr hi₂ h0)) with ⟨e₂, z₂⟩ | ⟨e₂, z₂⟩
  · rw [z₁, z₂] at he
    rw [e₁, e₂]; congr 1; omega
  · rw [z₁, z₂] at he
    have h1 : (sgnW i v₁).count true = 0 := by omega
    have h2 : (sgnW i v₂).count false = 0 := by omega
    rw [e₁, e₂, h1, h2]; rfl
  · rw [z₁, z₂] at he
    have h1 : (sgnW i v₁).count false = 0 := by omega
    have h2 : (sgnW i v₂).count true = 0 := by omega
    rw [e₁, e₂, h1, h2]; rfl
  · rw [z₁, z₂] at he
    rw [e₁, e₂]; congr 1; omega

/-! ### Finite factors: the runs of positive letters modulo the order -/

/-- One more positive letter in front: the first run grows by one, modulo the order. -/
def rbump (o : ℕ) : List ℕ → List ℕ
  | [] => [1 % o]
  | a :: l => ((a + 1) % o) :: l

/-- One letter in front of the runs: a positive letter grows the first run, a negative one starts a new run. -/
def rstep (o : ℕ) (b : Bool) (acc : List ℕ) : List ℕ := if b then rbump o acc else 0 :: acc

/-- **The runs of a sign word modulo `o`**: the lengths modulo `o` of the runs of positive letters between the
negative letters, in order. -/
def runs (o : ℕ) (l : List Bool) : List ℕ := l.foldr (rstep o) [0]

/-- The sign word of a list of runs. -/
def rdec : List ℕ → List Bool
  | [] => []
  | a :: l => List.replicate a true ++ l.flatMap fun b => false :: List.replicate b true

/-- The run counts of a positive sign followed by a list bump the run counts of the list. -/
theorem runs_cons_true (o : ℕ) (l : List Bool) : runs o (true :: l) = rbump o (runs o l) := by
  simp [runs, rstep]

/-- The run counts of a negative sign followed by a list start a new run. -/
theorem runs_cons_false (o : ℕ) (l : List Bool) : runs o (false :: l) = 0 :: runs o l := by
  simp [runs, rstep]

/-- The run counts of an append are the fold of the run step over the first list on the run counts
    of the second. -/
theorem runs_append (o : ℕ) (x y : List Bool) : runs o (x ++ y) = x.foldr (rstep o) (runs o y) := by
  simp [runs, List.foldr_append]

/-- For a positive order the run counts start with an entry below the order. -/
theorem runs_head (o : ℕ) (ho : 0 < o) : ∀ l : List Bool, ∃ a m, runs o l = a :: m ∧ a < o
  | [] => ⟨0, [], rfl, ho⟩
  | true :: l => by
    obtain ⟨a, m, h, -⟩ := runs_head o ho l
    exact ⟨(a + 1) % o, m, by rw [runs_cons_true, h]; rfl, Nat.mod_lt _ ho⟩
  | false :: l => ⟨0, runs o l, runs_cons_false o l, ho⟩

/-- Folding the run step over `k` positive signs adds `k` to the first run count modulo the order. -/
theorem foldr_rep (o : ℕ) (ho : 0 < o) {a : ℕ} (ha : a < o) (m : List ℕ) :
    ∀ k : ℕ, (List.replicate k true).foldr (rstep o) (a :: m) = ((a + k) % o) :: m
  | 0 => by simp [Nat.mod_eq_of_lt ha]
  | k + 1 => by
    rw [List.replicate_succ, List.foldr_cons, foldr_rep o ho ha m k]
    simp only [rstep, ite_true, rbump]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- **A deletion keeps the runs.** -/
theorem runs_del (o : ℕ) (ho : 0 < o) (y : List Bool) : runs o (List.replicate o true ++ y) = runs o y := by
  obtain ⟨a, m, h, ha⟩ := runs_head o ho y
  rw [runs_append, h, foldr_rep o ho ha m o, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Decoding run counts starting with a zero gives a negative sign followed by the decoding of the
    rest. -/
theorem rdec_cons_cons (b : ℕ) (m : List ℕ) : rdec (0 :: b :: m) = false :: rdec (b :: m) := by
  simp [rdec]

/-- **A sign word without a run of `o` positive letters is read back from its runs.** -/
theorem rdec_runs (o : ℕ) (ho : 0 < o) : ∀ l : List Bool, ¬ (List.replicate o true <:+: l) → rdec (runs o l) = l
  | [], _ => by simp [runs, rdec]
  | true :: l, h => by
    have hl : ¬ (List.replicate o true <:+: l) := fun h' => h (h'.trans (List.suffix_cons true l).isInfix)
    have ih := rdec_runs o ho l hl
    obtain ⟨a, m, hr, -⟩ := runs_head o ho l
    rw [hr] at ih
    have hlt : a + 1 < o := by
      by_contra hge
      rw [not_lt] at hge
      apply h
      refine List.IsPrefix.isInfix ⟨List.replicate (a + 1 - o) true ++
        m.flatMap fun b => false :: List.replicate b true, ?_⟩
      rw [← ih, rdec, ← List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' hge, List.replicate_succ]
      rfl
    rw [runs_cons_true, hr, rbump, Nat.mod_eq_of_lt hlt, rdec, List.replicate_succ, ← ih, rdec]
    rfl
  | false :: l, h => by
    have hl : ¬ (List.replicate o true <:+: l) := fun h' => h (h'.trans (List.suffix_cons false l).isInfix)
    have ih := rdec_runs o ho l hl
    obtain ⟨a, m, hr, -⟩ := runs_head o ho l
    rw [runs_cons_false, hr]
    rw [hr] at ih
    rw [rdec_cons_cons, ih]

/-- In a finite factor of order `o` an irreducible string contains no run of `o` positive signs. -/
theorem no_run_of_irr {v : List (GLetter Φ.n)} (hi : Φ.Irreducible v) {i : Fin Φ.n} (h0 : Φ.ord i ≠ 0) :
    ¬ (List.replicate (Φ.ord i) true <:+: sgnW i v) := by
  rintro ⟨p, q, h⟩
  obtain ⟨A, B, hv⟩ := exists_block (sorted_of_irr hi) i (p := p) (m := List.replicate (Φ.ord i) true) (q := q)
    h.symm
  have h2 : 2 ≤ Φ.ord i := by have := Φ.ord_ne_one i; omega
  exact hi _ ⟨A, B, .del i, h2, by rw [hv, List.map_replicate]; rfl, rfl⟩

/-- **A step keeps the runs of every finite factor.** -/
theorem step_runs {w w' : List (GLetter Φ.n)} (h : Φ.Step w w') {i : Fin Φ.n} (h0 : Φ.ord i ≠ 0) :
    runs (Φ.ord i) (sgnW i w) = runs (Φ.ord i) (sgnW i w') := by
  obtain ⟨u, v, r, hr, rfl, rfl⟩ := h
  rw [sgnW_append, sgnW_append, sgnW_append, sgnW_append, List.append_assoc, List.append_assoc,
    runs_append, runs_append (x := sgnW i u)]
  congr 1
  cases r with
  | exch a b =>
    have hab : a.1 ≠ b.1 := ne_of_gt hr
    have e : sgnW i (Rule.lhs Φ (.exch a b)) = sgnW i (Rule.rhs (Φ := Φ) (.exch a b)) := by
      simp only [Rule.lhs, Rule.rhs, sgnW, List.filter_cons, List.filter_nil]
      by_cases ha : a.1 = i
      · have hb : ¬ b.1 = i := fun hb => hab (ha.trans hb.symm)
        simp [ha, hb]
      · by_cases hb : b.1 = i
        · simp [ha, hb]
        · simp [ha, hb]
    rw [e]
  | cancel j s =>
    have hj : j ≠ i := fun hj => h0 (hj ▸ hr)
    rw [sgnW_of_ne i (w := Rule.lhs Φ (.cancel j s)) (by simp [Rule.lhs, hj]),
      sgnW_of_ne i (w := Rule.rhs (Φ := Φ) (.cancel j s)) (by simp [Rule.rhs])]
  | del j =>
    by_cases hj : j = i
    · subst hj
      rw [show Rule.lhs Φ (.del j) = List.replicate (Φ.ord j) (j, true) from rfl, sgnW_replicate_self,
        show Rule.rhs (Φ := Φ) (.del j) = [] from rfl, runs_del _ (Nat.pos_of_ne_zero h0)]
      rfl
    · rw [sgnW_of_ne i (w := Rule.lhs Φ (.del j)) (by simp [Rule.lhs, hj]),
        sgnW_of_ne i (w := Rule.rhs (Φ := Φ) (.del j)) (by simp [Rule.rhs])]

/-- In a finite factor, reduction does not change the run counts of the sign word. -/
theorem reduce_runs {w w' : List (GLetter Φ.n)} (h : Relation.ReflTransGen Φ.Step w w') {i : Fin Φ.n}
    (h0 : Φ.ord i ≠ 0) : runs (Φ.ord i) (sgnW i w) = runs (Φ.ord i) (sgnW i w') := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (step_runs hs h0)

/-- In an infinite factor, reduction does not change the exponent. -/
theorem reduce_expo {w w' : List (GLetter Φ.n)} (h : Relation.ReflTransGen Φ.Step w w') {i : Fin Φ.n}
    (h0 : Φ.ord i = 0) : Φ.expo w i = Φ.expo w' i := by
  have hg := congrFun (Φ.reduce_grade h) i
  simpa [grade, h0] using hg

/-- **Irreducible strings reached from one string are equal** (Section 44), for every string, valid or not. -/
theorem eq_of_reduce {w v₁ v₂ : List (GLetter Φ.n)} (h₁ : Relation.ReflTransGen Φ.Step w v₁)
    (h₂ : Relation.ReflTransGen Φ.Step w v₂) (i₁ : Φ.Irreducible v₁) (i₂ : Φ.Irreducible v₂) : v₁ = v₂ := by
  refine eq_of_sgnW (sorted_of_irr i₁) (sorted_of_irr i₂) fun i => ?_
  by_cases h0 : Φ.ord i = 0
  · exact sgnW_eq_of_expo i₁ i₂ h0 ((reduce_expo h₁ h0).symm.trans (reduce_expo h₂ h0))
  · have ho : 0 < Φ.ord i := Nat.pos_of_ne_zero h0
    rw [← rdec_runs _ ho _ (no_run_of_irr i₁ h0), ← rdec_runs _ ho _ (no_run_of_irr i₂ h0),
      ← reduce_runs h₁ h0, ← reduce_runs h₂ h0]

end Factors

end SymPlGH.Decision.Spaces.Graded

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Spaces.Graded FactorsC

/-- The shortest string exhibiting an overlap contains the left side of the second rule at its offset. -/
theorem ovl_take {α : Type} (l₁ l₂ : List α) {k : ℕ} (hk : k ≤ l₁.length)
    (h : (l₁.drop k).take l₂.length = l₂.take (l₁.length - k)) :
    ((l₁ ++ l₂.drop (l₁.length - k)).drop k).take l₂.length = l₂ := by
  rw [List.drop_append_of_le_length hk]
  have hlen : (l₁.drop k).length = l₁.length - k := List.length_drop
  rcases Nat.lt_or_ge (l₁.length - k) l₂.length with hlt | hle
  swap
  · rw [List.take_append_of_le_length (by omega), h, List.take_of_length_le hle]
  · rw [List.take_append, List.take_of_length_le (by omega : (l₁.drop k).length ≤ l₂.length),
      List.take_of_length_le (le_of_eq (by simp) :
        (l₂.drop (l₁.length - k)).length ≤ l₂.length - (l₁.drop k).length)]
    have e1 : l₁.drop k = l₂.take (l₁.length - k) := by
      rw [← h, List.take_of_length_le (by omega)]
    rw [e1, List.take_append_drop]

variable (Φ : Factors)

/-- A legal rule occurring at a position of a string is a step of the string, and its application to the codes is
the code of the result. -/
theorem step_of_occ {w : List (GLetter Φ.n)} {k : ℕ} (r : Rule Φ.n) (hr : r.Legal Φ)
    (ho : (w.drop k).take (r.lhs Φ).length = r.lhs Φ) :
    Φ.Step w (w.take k ++ r.rhs ++ w.drop (k + (r.lhs Φ).length)) ∧
      applyAt (FactorsC.fac Φ) (w.map (cl Φ)) k (cr Φ r) =
        (w.take k ++ r.rhs ++ w.drop (k + (r.lhs Φ).length)).map (cl Φ) := by
  refine ⟨⟨w.take k, w.drop (k + (r.lhs Φ).length), r, hr, ?_, rfl⟩, ?_⟩
  · conv_lhs => rw [← List.take_append_drop k w, ← List.take_append_drop (r.lhs Φ).length (w.drop k)]
    rw [ho, List.drop_drop, List.append_assoc, Nat.add_comm]
  · rw [applyAt, rLhs_cr, rRhs_cr, List.length_map, map_cl_take, map_cl_drop]
    simp

/-- **The two complete reductions of every listed critical overlap end at the same string** (Lemma 44.1). -/
theorem ovlEq_of_mem_overlaps : ∀ o ∈ overlaps (FactorsC.fac Φ), ovlEq (FactorsC.fac Φ) o = true := by
  intro o ho
  simp only [overlaps, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at ho
  obtain ⟨r₁, hr₁, r₂, hr₂, k, hk, w, hw, rfl⟩ := ho
  obtain ⟨R₁, hl₁, rfl⟩ := exists_of_mem_allRules Φ hr₁
  obtain ⟨R₂, hl₂, rfl⟩ := exists_of_mem_allRules Φ hr₂
  rw [rLhs_cr, List.length_map] at hk
  unfold overlapAt at hw
  rw [rLhs_cr, rLhs_cr] at hw
  dsimp only at hw
  split_ifs at hw with hc
  simp only [Option.some.injEq] at hw
  subst hw
  obtain ⟨hc, -⟩ := hc
  simp only [List.length_map] at hc
  -- the string of letters of the overlap
  set w₀ : List (GLetter Φ.n) := R₁.lhs Φ ++ (R₂.lhs Φ).drop ((R₁.lhs Φ).length - k) with hw₀
  have hcode : (R₁.lhs Φ).map (cl Φ) ++ ((R₂.lhs Φ).map (cl Φ)).drop ((R₁.lhs Φ).length - k) =
      w₀.map (cl Φ) := by
    rw [hw₀, List.map_append, List.map_drop]
  have hc' : ((R₁.lhs Φ).drop k).take (R₂.lhs Φ).length = (R₂.lhs Φ).take ((R₁.lhs Φ).length - k) := by
    apply List.map_injective_iff.2 (cl_injective Φ)
    rw [List.map_take, List.map_drop, List.map_take]
    exact hc
  -- the two first steps
  have o₁ : (w₀.drop 0).take (R₁.lhs Φ).length = R₁.lhs Φ := by
    rw [List.drop_zero, hw₀, List.take_left]
  have o₂ : (w₀.drop k).take (R₂.lhs Φ).length = R₂.lhs Φ := ovl_take _ _ (Nat.le_of_lt hk) hc'
  obtain ⟨s₁, a₁⟩ := step_of_occ Φ R₁ hl₁ o₁
  obtain ⟨s₂, a₂⟩ := step_of_occ Φ R₂ hl₂ o₂
  -- the two complete reductions
  obtain ⟨v₁, e₁, t₁, i₁⟩ := reducePath_spec Φ (w₀.take 0 ++ R₁.rhs ++ w₀.drop (0 + (R₁.lhs Φ).length))
  obtain ⟨v₂, e₂, t₂, i₂⟩ := reducePath_spec Φ (w₀.take k ++ R₂.rhs ++ w₀.drop (k + (R₂.lhs Φ).length))
  have hv : v₁ = v₂ :=
    Factors.eq_of_reduce (Relation.ReflTransGen.head s₁ t₁) (Relation.ReflTransGen.head s₂ t₂) i₁ i₂
  unfold ovlEq overlapPaths
  simp only []
  rw [List.length_map, hcode, a₁, a₂, e₁, e₂, hv, decide_eq_true_eq]

/-- **The overlap conjunct of the combinatorial conditions** at the factor list of any factors. -/
theorem overlaps_all_ovlEq : (overlaps (FactorsC.fac Φ)).all (ovlEq (FactorsC.fac Φ)) = true :=
  List.all_eq_true.2 (ovlEq_of_mem_overlaps Φ)

end SymPlGH.Decision.Compile.Bal.Graded
