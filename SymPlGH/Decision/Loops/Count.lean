module

public import SymPlGH.Decision.Loops.Transported
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative

/-!
# Spanning trees, returns and the count map (Section 44)

Section 44: for each retained graph and each chosen base vertex a spanning tree of its component is used, with
`t_x` its path from the base to `x`; the return for an edge `a : x → y` is `t_y⁻¹ a t_x`. The integer matrix
of the listed relators is formed by signed counts of these generators, and the loop group is the free abelian
group on the returns modulo these rows.

In traversal order the return of a letter `a` is `t_(src a) a t_(tgt a)⁻¹` (`ret`). The count of a word on an edge
`(x, c)` is the signed number of its letters on that edge (`cntE`); the count map (`cnt`) keeps the non-tree edges.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph}

/-- The edge of a letter. -/
def edgeOf (a : g.Letter) : Fin g.nv × g.Pos := (a.1, a.2.1)

/-- The sign of a letter as an integer. -/
def sgn (a : g.Letter) : ℤ := if a.2.2 then 1 else -1

/-- **The signed count of a word on an edge.** -/
def cntE (e : Fin g.nv × g.Pos) (w : List g.Letter) : ℤ :=
  (w.map fun a => if edgeOf a = e then sgn a else 0).sum

/-- The empty word has count zero at every edge. -/
@[simp] theorem cntE_nil (e : Fin g.nv × g.Pos) : cntE e ([] : List g.Letter) = 0 := rfl

/-- The signed count of an edge in `a :: w` adds the sign of `a` when `a` runs along that edge. -/
theorem cntE_cons (e : Fin g.nv × g.Pos) (a : g.Letter) (w : List g.Letter) :
    cntE e (a :: w) = (if edgeOf a = e then sgn a else 0) + cntE e w := by
  simp [cntE]

/-- The count at an edge is additive over appends. -/
theorem cntE_append (e : Fin g.nv × g.Pos) (u v : List g.Letter) : cntE e (u ++ v) = cntE e u + cntE e v := by
  simp [cntE]

/-- A letter and its inverse lie on the same edge. -/
theorem edgeOf_inv1 (a : g.Letter) : edgeOf (g.inv1 a) = edgeOf a := rfl

/-- The inverse letter has the opposite sign. -/
theorem sgn_inv1 (a : g.Letter) : sgn (g.inv1 a) = -sgn a := by
  obtain ⟨x, c, s⟩ := a; cases s <;> simp [sgn, inv1]

/-- The count of the inverse word is the negative count. -/
theorem cntE_inv (e : Fin g.nv × g.Pos) (w : List g.Letter) : cntE e (g.inv w) = -cntE e w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [inv_cons, cntE_append, ih, cntE_cons]
    simp only [cntE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeOf_inv1, sgn_inv1]
    split_ifs <;> simp

/-- A letter followed by its inverse has count zero. -/
theorem cntE_pair (e : Fin g.nv × g.Pos) (a : g.Letter) : cntE e [a, g.inv1 a] = 0 := by
  simp only [cntE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeOf_inv1, sgn_inv1]
  split_ifs <;> simp

/-- **A spanning tree of the component of `b`** (Section 44): the component `R` (closed under letters), the tree
paths `t x` from `b`, each the path of a parent followed by one letter, of length less than the number of
vertices. -/
structure SpanTree (g : LoopGraph) (b : Fin g.nv) where
  R : Finset (Fin g.nv)
  t : Fin g.nv → List g.Letter
  b_mem : b ∈ R
  t_b : t b = []
  path : ∀ x ∈ R, g.Path b x (t x)
  parent : ∀ x ∈ R, x ≠ b → ∃ y ∈ R, ∃ a, t x = t y ++ [a]
  len : ∀ x ∈ R, (t x).length < g.nv
  closed : ∀ a : g.Letter, g.src a ∈ R → g.tgt a ∈ R

/-- A partial spanning tree. -/
def PTree (b : Fin g.nv) (R : Finset (Fin g.nv)) (t : Fin g.nv → List g.Letter) : Prop :=
  b ∈ R ∧ t b = [] ∧ (∀ x ∈ R, g.Path b x (t x)) ∧ (∀ x ∈ R, x ≠ b → ∃ y ∈ R, ∃ a, t x = t y ++ [a]) ∧
    ∀ x ∈ R, (t x).length < R.card

/-- A path tree on `R` extends by a letter leaving `R`. -/
theorem PTree.extend {b : Fin g.nv} {R : Finset (Fin g.nv)} {t : Fin g.nv → List g.Letter} (h : PTree b R t)
    {a : g.Letter} (ha : g.src a ∈ R) (ha' : g.tgt a ∉ R) :
    PTree b (insert (g.tgt a) R) (Function.update t (g.tgt a) (t (g.src a) ++ [a])) := by
  obtain ⟨hb, htb, hp, hpar, hlen⟩ := h
  have hne : ∀ x ∈ R, x ≠ g.tgt a := fun x hx e => ha' (e ▸ hx)
  have hcard : (insert (g.tgt a) R).card = R.card + 1 := Finset.card_insert_of_notMem ha'
  refine ⟨Finset.mem_insert_of_mem hb, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (hne b hb)]; exact htb
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Function.update_self]
      exact Path.append (hp _ ha) Path.single
    · rw [Function.update_of_ne (hne x hx)]; exact hp x hx
  · intro x hx hxb
    rcases Finset.mem_insert.1 hx with rfl | hx
    · refine ⟨g.src a, Finset.mem_insert_of_mem ha, a, ?_⟩
      rw [Function.update_self, Function.update_of_ne (hne _ ha)]
    · obtain ⟨y, hy, a', e⟩ := hpar x hx hxb
      refine ⟨y, Finset.mem_insert_of_mem hy, a', ?_⟩
      rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne y hy)]; exact e
  · intro x hx
    rw [hcard]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Function.update_self, List.length_append, List.length_singleton]
      have := hlen _ ha; omega
    · rw [Function.update_of_ne (hne x hx)]; have := hlen x hx; omega

/-- Every path tree extends to one reaching every vertex reachable by letters. -/
theorem PTree.complete (b : Fin g.nv) : ∀ n (R : Finset (Fin g.nv)) (t : Fin g.nv → List g.Letter),
    PTree b R t → g.nv - R.card = n →
    ∃ R' t', PTree b R' t' ∧ ∀ a : g.Letter, g.src a ∈ R' → g.tgt a ∈ R' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R t h hn
    by_cases hc : ∀ a : g.Letter, g.src a ∈ R → g.tgt a ∈ R
    · exact ⟨R, t, h, hc⟩
    · push Not at hc
      obtain ⟨a, ha, ha'⟩ := hc
      have hlt : R.card < g.nv := by
        have := Finset.card_lt_univ_of_notMem ha'
        simpa using this
      have hcard : (insert (g.tgt a) R).card = R.card + 1 := Finset.card_insert_of_notMem ha'
      exact ih _ (by omega) _ _ (h.extend ha ha') rfl

/-- **Spanning trees exist.** -/
theorem exists_spanTree (b : Fin g.nv) : Nonempty (SpanTree g b) := by
  have h0 : PTree b {b} (fun _ => []) := by
    refine ⟨Finset.mem_singleton_self b, rfl, ?_, ?_, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.1 hx]; exact Path.nil b
    · intro x hx hxb; exact absurd (Finset.mem_singleton.1 hx) hxb
    · intro x _; simp
  obtain ⟨R, t, ⟨hb, htb, hp, hpar, hlen⟩, hcl⟩ := PTree.complete b _ _ _ h0 rfl
  exact ⟨⟨R, t, hb, htb, hp, hpar, fun x hx => (hlen x hx).trans_le (Finset.card_le_univ R |>.trans
    (by simp)), hcl⟩⟩

/-- Loops commute Theorem 44.3, at any vertex. -/
theorem StepLe.comm (hc : g.Checks) {b : Fin g.nv} {u v : List g.Letter} (hu : g.Path b b u) (hv : g.Path b b v) :
    g.StepLe b b (loopCost u.length v.length) (u ++ v) (v ++ u) :=
  StepLe.loops_comm hc (Fin.pos (g.part b).1) (Fin.pos (g.part b).2) hu hv

/-- The loop cost bound is monotone in both arguments. -/
theorem loopCost_mono {n m n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : loopCost n m ≤ loopCost n' m' := by
  unfold loopCost
  have := Nat.mul_le_mul hn hm
  have h2 : 3200 * n * m = 3200 * (n * m) := Nat.mul_assoc _ _ _
  have h3 : 3200 * n' * m' = 3200 * (n' * m') := Nat.mul_assoc _ _ _
  omega

/-- Two letters on the same edge are equal or inverse. -/
theorem letter_eq_of_edgeOf {a a' : g.Letter} (h : edgeOf a' = edgeOf a) : a' = a ∨ a' = g.inv1 a := by
  obtain ⟨x, c, s⟩ := a
  obtain ⟨x', c', s'⟩ := a'
  simp only [edgeOf, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases s <;> cases s' <;> simp [inv1]

/-- The sign of a letter squares to one. -/
theorem sgn_mul_self (a : g.Letter) : sgn a * sgn a = 1 := by
  obtain ⟨x, c, s⟩ := a; cases s <;> simp [sgn]

/-- Without the inverse letter, the count on the edge of `a` has the sign of `a`. -/
theorem sgn_mul_cntE_nonneg (a : g.Letter) : ∀ (A : List g.Letter), g.inv1 a ∉ A → 0 ≤ sgn a * cntE (edgeOf a) A
  | [], _ => by simp
  | a'' :: A, h => by
    rw [cntE_cons, Int.mul_add]
    have ih := sgn_mul_cntE_nonneg a A (fun h' => h (List.mem_cons_of_mem _ h'))
    split_ifs with he
    · rcases letter_eq_of_edgeOf he with rfl | rfl
      · rw [sgn_mul_self]; omega
      · exact absurd (List.mem_cons_self) h
    · simpa using ih

namespace SpanTree

variable {b : Fin g.nv} (T : SpanTree g b)

/-- A path starting in the reached set ends in it. -/
theorem mem_of_path : ∀ {s y : Fin g.nv} {w : List g.Letter}, g.Path s y w → s ∈ T.R → y ∈ T.R
  | s, y, [], h, hs => by have e : s = y := h; exact e ▸ hs
  | s, y, a :: w, ⟨h1, h2⟩, hs => mem_of_path h2 (T.closed a (h1 ▸ hs))

/-- Every letter of a path starting in the tree vertices starts in the tree vertices. -/
theorem src_mem : ∀ {s y : Fin g.nv} {w : List g.Letter}, g.Path s y w → s ∈ T.R → ∀ a ∈ w, g.src a ∈ T.R
  | _, _, [], _, _, _, ha => absurd ha List.not_mem_nil
  | s, y, a' :: w, ⟨h1, h2⟩, hs, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1 ▸ hs
    · exact src_mem h2 (T.closed a' (h1 ▸ hs)) a ha

/-- A tree edge: the edge of the last letter of a tree path. -/
def IsTree (e : Fin g.nv × g.Pos) : Prop := ∃ x ∈ T.R, ∃ p a, T.t x = p ++ [a] ∧ edgeOf a = e

/-- The letters of the tree paths are on tree edges. -/
theorem tree_letters : ∀ n, ∀ x ∈ T.R, (T.t x).length = n → ∀ a ∈ T.t x, T.IsTree (edgeOf a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn a ha
    by_cases hxb : x = b
    · subst hxb; rw [T.t_b] at ha; exact absurd ha List.not_mem_nil
    obtain ⟨y, hy, a', e⟩ := T.parent x hx hxb
    rw [e] at ha
    rcases List.mem_append.1 ha with ha | ha
    · have hl : (T.t y).length < n := by rw [← hn, e]; simp
      exact ih _ hl y hy rfl a ha
    · rw [List.mem_singleton.1 ha]
      exact ⟨x, hx, T.t y, a', e, rfl⟩

open Classical in
/-- **The count map**: signed counts on the non-tree edges. -/
noncomputable def cnt (w : List g.Letter) (e : Fin g.nv × g.Pos) : ℤ := if T.IsTree e then 0 else cntE e w

/-- Signed edge counts add over concatenation. -/
theorem cnt_append (u v : List g.Letter) (e : Fin g.nv × g.Pos) : T.cnt (u ++ v) e = T.cnt u e + T.cnt v e := by
  unfold cnt; split_ifs <;> simp [cntE_append]

/-- The signed edge count of the inverse word is the negated count. -/
theorem cnt_inv (w : List g.Letter) (e : Fin g.nv × g.Pos) : T.cnt (g.inv w) e = -T.cnt w e := by
  unfold cnt; split_ifs <;> simp [cntE_inv]

/-- A letter followed by its inverse has tree count zero. -/
theorem cnt_pair (a : g.Letter) (e : Fin g.nv × g.Pos) : T.cnt [a, g.inv1 a] e = 0 := by
  unfold cnt; split_ifs <;> simp [cntE_pair]

/-- The empty word has zero signed edge counts. -/
theorem cnt_nil (e : Fin g.nv × g.Pos) : T.cnt [] e = 0 := by
  unfold cnt; split_ifs <;> rfl

/-- The tree path of a reached vertex has count zero. -/
theorem cnt_t {x : Fin g.nv} (hx : x ∈ T.R) (e : Fin g.nv × g.Pos) : T.cnt (T.t x) e = 0 := by
  unfold cnt
  split_ifs with he
  · rfl
  · have : ∀ a ∈ T.t x, edgeOf a ≠ e := fun a ha h => he (h ▸ T.tree_letters _ x hx rfl a ha)
    unfold cntE
    rw [List.map_congr_left (g := fun _ => (0 : ℤ)) (fun a ha => by simp [this a ha])]
    simp

/-- **The return** of a letter: `t_(src a) a t_(tgt a)⁻¹`. -/
def ret (a : g.Letter) : List g.Letter := T.t (g.src a) ++ [a] ++ g.inv (T.t (g.tgt a))

/-- The return word of a letter from the tree is a loop at the base. -/
theorem path_ret {a : g.Letter} (ha : g.src a ∈ T.R) : g.Path b b (T.ret a) :=
  Path.append (Path.append (T.path _ ha) Path.single) (Path.inv (T.path _ (T.closed a ha)))

/-- The return word of an inverse letter is the inverse return word. -/
theorem ret_inv1 (a : g.Letter) : T.ret (g.inv1 a) = g.inv (T.ret a) := by
  rw [ret, ret, src_inv1, tgt_inv1, inv_append, inv_append, inv_inv]
  simp [LoopGraph.inv, List.append_assoc]

/-- The return word of a letter has length at most `2 nv`. -/
theorem length_ret {a : g.Letter} (ha : g.src a ∈ T.R) : (T.ret a).length ≤ 2 * g.nv := by
  have h1 := T.len _ ha
  have h2 := T.len _ (T.closed a ha)
  simp only [ret, List.length_append, List.length_singleton, length_inv]
  omega

/-- The return word of a letter has the signed edge counts of the letter. -/
theorem cnt_ret {a : g.Letter} (ha : g.src a ∈ T.R) (e : Fin g.nv × g.Pos) : T.cnt (T.ret a) e = T.cnt [a] e := by
  rw [ret, cnt_append, cnt_append, cnt_t T ha, cnt_inv, cnt_t T (T.closed a ha)]; simp

/-- **Tree insertion**: a path from `s` preceded by its tree path is the product of returns followed by the tree
path of its end, in at most `nv` steps a letter. -/
theorem StepLe.ins : ∀ (w : List g.Letter) {s y : Fin g.nv}, s ∈ T.R → g.Path s y w →
    g.StepLe b y (g.nv * w.length) (T.t s ++ w) ((w.map T.ret).flatten ++ T.t y)
  | [], s, y, hs, h => by
    have e : s = y := h
    subst e
    simpa using StepLe.refl (T.path s hs) 0
  | a :: w, s, y, hs, ⟨h1, h2⟩ => by
    subst h1
    have hy := T.closed a hs
    have hi := (StepLe.inv_mul (T.t (g.tgt a)) (T.path _ hy)).symm
    have c1 := hi.context (Path.append (T.path _ hs) (Path.single (a := a))) h2
    simp only [List.append_nil] at c1
    have ih := StepLe.ins w hy h2
    have c2 := ih.context (Path.append (Path.append (T.path _ hs) (Path.single (a := a)))
      (Path.inv (T.path _ hy))) (Path.nil y)
    simp only [List.append_nil] at c2
    have := c1.trans (by simpa [List.append_assoc] using c2)
    simp only [List.map_cons, List.flatten_cons, ret]
    refine (by simpa [List.append_assoc] using this : g.StepLe _ _ _ _ _).mono ?_
    have := T.len _ hy
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega

/-- The return of a tree letter is trivial, in at most `nv` steps. -/
theorem StepLe.ret_tree {a : g.Letter} (ha : g.src a ∈ T.R) (he : T.IsTree (edgeOf a)) :
    g.StepLe b b g.nv (T.ret a) [] := by
  obtain ⟨x, hx, p, a', e, hea⟩ := he
  have hxb : x ≠ b := by intro h; subst h; rw [T.t_b] at e; simp at e
  obtain ⟨y, hy, a'', e'⟩ := T.parent x hx hxb
  rw [e'] at e
  have ha'' : a'' = a' := by simpa using (List.append_inj' e rfl).2
  rw [ha''] at e'
  have hpx := T.path x hx
  rw [e'] at hpx
  obtain ⟨z, hz, hz'⟩ := Path.split hpx
  have hzy : z = y := Path.unique hz (T.path y hy)
  subst hzy
  obtain ⟨hs, ht⟩ := hz'
  have ht' : g.tgt a' = x := ht
  have key : T.ret a' = T.t x ++ g.inv (T.t x) := by
    simp only [ret, hs, ht', e']
  have hm := StepLe.mul_inv (T.t x) (T.path x hx)
  have hl := T.len x hx
  rcases letter_eq_of_edgeOf hea with rfl | rfl
  · rw [key]; exact hm.mono (by omega)
  · have k2 : T.ret a = T.t x ++ g.inv (T.t x) := by
      rw [show a = g.inv1 (g.inv1 a) from (inv1_inv1 a).symm, ret_inv1, key, inv_append, inv_inv]
    rw [k2]; exact hm.mono (by omega)

/-- The concatenated returns of letters starting in the reached set form a loop at the base. -/
theorem path_flat : ∀ (A : List g.Letter), (∀ a ∈ A, g.src a ∈ T.R) → g.Path b b ((A.map T.ret).flatten)
  | [], _ => Path.nil b
  | a :: A, h => by
    simp only [List.map_cons, List.flatten_cons]
    exact Path.append (T.path_ret (h a List.mem_cons_self))
      (path_flat A fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

/-- The concatenated returns have length at most `2 nv |A|`. -/
theorem length_flat : ∀ (A : List g.Letter), (∀ a ∈ A, g.src a ∈ T.R) →
    ((A.map T.ret).flatten).length ≤ 2 * g.nv * A.length
  | [], _ => by simp
  | a :: A, h => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := T.length_ret (h a List.mem_cons_self)
    have h2 := length_flat A fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    rw [Nat.mul_add, Nat.mul_one]; omega

/-- A tree letter has count zero. -/
theorem cnt_single_tree {a : g.Letter} (ht : T.IsTree (edgeOf a)) (e : Fin g.nv × g.Pos) : T.cnt [a] e = 0 := by
  unfold cnt
  split_ifs with he
  · rfl
  · rw [cntE_cons]
    split_ifs with he'
    · exact absurd (he' ▸ ht) he
    · simp

/-- The cost of one cancellation among `m` returns. -/
def cancelStep (m n : ℕ) : ℕ := loopCost (2 * n * m) (2 * n) + 2 * n

/-- The cost of cancelling `m` returns of zero count. -/
def cancelCost (m n : ℕ) : ℕ := m * cancelStep m n

/-- The cancellation step bound is monotone. -/
theorem cancelStep_mono {m m' : ℕ} (n : ℕ) (h : m ≤ m') : cancelStep m n ≤ cancelStep m' n := by
  unfold cancelStep
  have := loopCost_mono (Nat.mul_le_mul_left (2 * n) h) (le_refl (2 * n))
  omega

/-- **A product of returns of zero count is trivial**: inverse returns are brought together by Step 6 and
cancelled, tree returns are deleted. -/
theorem StepLe.cancel (hc : g.Checks) : ∀ m (A : List g.Letter), A.length = m → (∀ a ∈ A, g.src a ∈ T.R) →
    (∀ e, T.cnt A e = 0) → g.StepLe b b (cancelCost m g.nv) ((A.map T.ret).flatten) [] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hm hA hz
    rcases A with _ | ⟨a, A'⟩
    · exact StepLe.refl (Path.nil b) _
    · have hm' : A'.length + 1 = m := by simpa using hm
      have ha := hA a List.mem_cons_self
      have hA' : ∀ a' ∈ A', g.src a' ∈ T.R := fun a' h => hA a' (List.mem_cons_of_mem _ h)
      have hstep : g.nv ≤ cancelStep m g.nv := by unfold cancelStep; omega
      have hlen : A'.length = m - 1 := by omega
      have hcm : cancelCost (m - 1) g.nv ≤ (m - 1) * cancelStep m g.nv :=
        Nat.mul_le_mul_left _ (cancelStep_mono _ (by omega))
      have htot : cancelStep m g.nv + (m - 1) * cancelStep m g.nv = cancelCost m g.nv := by
        unfold cancelCost
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega
      simp only [List.map_cons, List.flatten_cons]
      by_cases ht : T.IsTree (edgeOf a)
      · have h1 := (StepLe.ret_tree T ha ht).context (Path.nil b) (T.path_flat A' hA')
        simp only [List.nil_append] at h1
        have hz' : ∀ e, T.cnt A' e = 0 := fun e => by
          have := hz e
          rw [show a :: A' = [a] ++ A' from rfl, cnt_append, T.cnt_single_tree ht] at this
          simpa using this
        have h2 := ih (m - 1) (by omega) A' hlen hA' hz'
        exact (h1.trans h2).mono (by omega)
      · have hzA := hz (edgeOf a)
        simp only [cnt, ht, cntE_cons, ite_true, ite_false] at hzA
        have hmem : g.inv1 a ∈ A' := by
          by_contra hn
          have := sgn_mul_cntE_nonneg a A' hn
          have h1 : sgn a * (sgn a + cntE (edgeOf a) A') = 0 := by rw [hzA]; simp
          rw [Int.mul_add, sgn_mul_self] at h1
          omega
        obtain ⟨B, C, rfl⟩ := List.append_of_mem hmem
        have hB : ∀ a' ∈ B, g.src a' ∈ T.R := fun a' h => hA' a' (by simp [h])
        have hC : ∀ a' ∈ C, g.src a' ∈ T.R := fun a' h => hA' a' (by simp [h])
        have hai : g.src (g.inv1 a) ∈ T.R := hA' _ (by simp)
        have pa := T.path_ret ha
        have pX := T.path_flat B hB
        have pY := T.path_ret hai
        have pZ := T.path_flat C hC
        have c1 := (StepLe.comm hc pX pY).context pa pZ
        rw [ret_inv1] at c1 pY
        have c2 := (StepLe.mul_inv (T.ret a) pa).context (Path.nil b) (Path.append pX pZ)
        simp only [List.nil_append] at c2
        have hz' : ∀ e, T.cnt (B ++ C) e = 0 := fun e => by
          have h := hz e
          have hp := T.cnt_pair a e
          rw [show a :: (B ++ g.inv1 a :: C) = [a] ++ B ++ [g.inv1 a] ++ C by simp] at h
          rw [show [a, g.inv1 a] = [a] ++ [g.inv1 a] from rfl, cnt_append] at hp
          rw [cnt_append, cnt_append, cnt_append] at h
          rw [cnt_append]; omega
        have hlen2 : (B ++ C).length = m - 2 := by simp at hm' ⊢; omega
        have h3 := ih (m - 2) (by omega) (B ++ C) hlen2 (by
          intro a' h; rcases List.mem_append.1 h with h | h
          · exact hB a' h
          · exact hC a' h) hz'
        simp only [List.map_append, List.flatten_append] at h3
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, ret_inv1] at c1 ⊢
        have := (c1.trans (by simpa [List.append_assoc] using c2)).trans h3
        have lX := T.length_flat B hB
        have lY : (g.inv (T.ret a)).length ≤ 2 * g.nv := by rw [length_inv]; exact T.length_ret ha
        have lBm : B.length ≤ m := by simp at hm'; omega
        have hL1 : loopCost ((B.map T.ret).flatten.length) (g.inv (T.ret a)).length ≤
            loopCost (2 * g.nv * m) (2 * g.nv) :=
          loopCost_mono (lX.trans (Nat.mul_le_mul_left _ lBm)) lY
        have lr := T.length_ret ha
        have hc2 : cancelCost (m - 2) g.nv ≤ (m - 1) * cancelStep m g.nv :=
          (Nat.mul_le_mul (by omega) (cancelStep_mono _ (by omega)))
        have hcost : loopCost ((B.map T.ret).flatten.length) (g.inv (T.ret a)).length + (T.ret a).length +
            cancelCost (m - 2) g.nv ≤ cancelCost m g.nv := by
          unfold cancelStep at htot hc2; omega
        simpa [List.append_assoc] using this.mono hcost

/-! ### The relator rows -/

/-- A relator at a vertex of the component. -/
def Reach (r : List g.Letter) : Prop := ∃ x ∈ T.R, g.Path x x r

open Classical in
/-- **The row of a relator**: its count, for relators at vertices of the component. -/
noncomputable def row (r : List g.Letter) (e : Fin g.nv × g.Pos) : ℤ := if T.Reach r then T.cnt r e else 0

/-- Membership in the row lattice. -/
def InL (v : Fin g.nv × g.Pos → ℤ) : Prop :=
  ∃ c : Fin g.rels.dedup.length → ℤ, ∀ e, v e = ∑ i, c i * T.row (g.rels.dedup.get i) e

/-- The zero vector lies in the relation lattice. -/
theorem InL.zero : T.InL fun _ => 0 := ⟨fun _ => 0, fun e => by simp⟩

variable {T} in
/-- The relation lattice is closed under addition. -/
theorem InL.add {v v' : Fin g.nv × g.Pos → ℤ} (h : T.InL v) (h' : T.InL v') : T.InL fun e => v e + v' e := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨fun i => c i + c' i, fun e => ?_⟩
  show v e + v' e = _
  rw [hc, hc', ← Finset.sum_add_distrib]; simp [Int.add_mul]

variable {T} in
/-- The relation lattice is closed under negation. -/
theorem InL.neg {v : Fin g.nv × g.Pos → ℤ} (h : T.InL v) : T.InL fun e => -v e := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i => -c i, fun e => ?_⟩
  show -v e = _
  rw [hc, ← Finset.sum_neg_distrib]; simp

variable {T} in
/-- Membership in the relation lattice depends only on the values of the vector. -/
theorem InL.congr {v v' : Fin g.nv × g.Pos → ℤ} (h : T.InL v) (he : ∀ e, v e = v' e) : T.InL v' := by
  have : v = v' := funext he
  exact this ▸ h

/-- The count vector of every reachable relation lies in the relation lattice. -/
theorem InL.row {r : List g.Letter} (hr : r ∈ g.rels) (hR : T.Reach r) : T.InL (T.cnt r) := by
  classical
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_dedup.2 hr)
  have hrow : ∀ e, T.row (g.rels.dedup.get i) e = T.cnt (g.rels.dedup.get i) e := fun e => by unfold SpanTree.row; exact ite_eq_left_of_eq_true _ _ (eq_true hR)
  refine ⟨fun j => if j = i then 1 else 0, fun e => ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), hrow]
  simp

/-- A relator occurring in a path from `b` is at a vertex of the component. -/
theorem reach_of_path {p r q : List g.Letter} {t : Fin g.nv} (hc : g.Checks) (hr : r ∈ g.rels)
    (h : g.Path b t (p ++ r ++ q)) (hne : r ≠ []) : T.Reach r := by
  obtain ⟨y, h1, h2⟩ := Path.split h
  obtain ⟨y0, h0, h3⟩ := Path.split h1
  obtain ⟨x, hx⟩ := hc.2.2.2.2.2.2.1 r hr
  have hxy : x = y0 := Path.start_unique hx h3 hne
  subst hxy
  exact ⟨x, T.mem_of_path h0 T.b_mem, hx⟩

/-- **The count map kills elementary steps modulo the rows** (Section 44). -/
theorem InL.step (hc : g.Checks) {u v : List g.Letter} {t : Fin g.nv} (h : g.Step u v) (hu : g.Path b t u)
    (hv : g.Path b t v) : T.InL fun e => T.cnt v e - T.cnt u e := by
  cases h with
  | insRel p q r hr =>
    by_cases hne : r = []
    · subst hne; exact (InL.zero T).congr fun e => by simp
    · exact (InL.row T hr (T.reach_of_path hc hr hv hne)).congr fun e => by
        simp only [cnt_append]; omega
  | delRel p q r hr =>
    by_cases hne : r = []
    · subst hne; exact (InL.zero T).congr fun e => by simp
    · exact (InL.row T hr (T.reach_of_path hc hr hu hne)).neg.congr fun e => by
        simp only [cnt_append]; omega
  | insPair p q a => exact (InL.zero T).congr fun e => by simp only [cnt_append, cnt_pair]; omega
  | delPair p q a => exact (InL.zero T).congr fun e => by simp only [cnt_append, cnt_pair]; omega

/-- Every bounded step changes the count vector by a vector of the relation lattice. -/
theorem InL.step_in (hc : g.Checks) {t : Fin g.nv} : ∀ {N : ℕ} {u v : List g.Letter}, g.StepIn b t N u v →
    T.InL fun e => T.cnt v e - T.cnt u e
  | 0, u, v, ⟨huv, _⟩ => by subst huv; exact (InL.zero T).congr fun e => by simp
  | N + 1, u, v, ⟨hu, w, hs, hw⟩ =>
    ((InL.step T hc hs hu hw.path_left).add (InL.step_in hc hw)).congr fun e => by omega

/-- **Trivial loops have counts in the row lattice.** -/
theorem InL.of_stepIn (hc : g.Checks) {N : ℕ} {w : List g.Letter} (h : g.StepIn b b N w []) : T.InL (T.cnt w) :=
  (InL.step_in T hc h).neg.congr fun e => by simp [cnt_nil]

/-! ### Inserting transported relators -/

/-- `n` copies of a word. -/
def rep (n : ℕ) (u : List g.Letter) : List g.Letter := (List.replicate n u).flatten

/-- The `n`-fold repetition of `u` has length `n |u|`. -/
theorem length_rep (n : ℕ) (u : List g.Letter) : (rep n u).length = n * u.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih, Nat.succ_mul]; omega

/-- The signed edge count of the `n`-fold repetition is `n` times the count. -/
theorem cnt_rep (n : ℕ) (u : List g.Letter) (e : Fin g.nv × g.Pos) : T.cnt (rep n u) e = n * T.cnt u e := by
  induction n with
  | zero => simp [rep, cnt_nil]
  | succ n ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons] at ih ⊢
    rw [cnt_append, ih]; push_cast; rw [Int.add_mul, Int.one_mul]; omega

/-- Every repetition of a loop at the base is a loop at the base. -/
theorem path_rep {u : List g.Letter} (hu : g.Path b b u) : ∀ n, g.Path b b (rep n u)
  | 0 => Path.nil b
  | n + 1 => by simp only [rep, List.replicate_succ, List.flatten_cons]; exact Path.append hu (path_rep hu n)

/-- If a loop reduces to the empty word within `k` steps, its `n`-fold repetition reduces within `n
    k` steps. -/
theorem StepLe.rep {u : List g.Letter} {k : ℕ} (hu : g.Path b b u) (h : g.StepLe b b k u []) :
    ∀ n, g.StepLe b b (n * k) (rep n u) []
  | 0 => by simpa [SpanTree.rep] using StepLe.refl (Path.nil b) 0
  | n + 1 => by
    have c1 := h.context (Path.nil b) (path_rep hu n)
    simp only [List.nil_append] at c1
    have := c1.trans (StepLe.rep hu h n)
    simp only [SpanTree.rep, List.replicate_succ, List.flatten_cons]
    exact this.mono (by rw [Nat.succ_mul]; omega)

open Classical in
/-- The vertex of a relator of the component. -/
noncomputable def rv (r : List g.Letter) : Fin g.nv := if h : T.Reach r then h.choose else b

/-- A reachable relator has a reached vertex at which it is a loop. -/
theorem rv_spec {r : List g.Letter} (h : T.Reach r) : T.rv r ∈ T.R ∧ g.Path (T.rv r) (T.rv r) r := by
  unfold rv; split_ifs; exact h.choose_spec

/-- A relator (or its inverse) transported to `b` along the tree. -/
noncomputable def tRel (r : List g.Letter) (s : Bool) : List g.Letter :=
  T.t (T.rv r) ++ (if s then g.inv r else r) ++ g.inv (T.t (T.rv r))

/-- The transported relator is a loop at the base. -/
theorem path_tRel {r : List g.Letter} (h : T.Reach r) (s : Bool) : g.Path b b (T.tRel r s) := by
  obtain ⟨hx, hp⟩ := T.rv_spec h
  refine Path.append (Path.append (T.path _ hx) ?_) (Path.inv (T.path _ hx))
  cases s
  · exact hp
  · exact Path.inv hp

/-- Under the checks the transported relator reduces to the empty word within the step bound. -/
theorem StepLe.tRel (hc : g.Checks) {r : List g.Letter} (hr : r ∈ g.rels) (h : T.Reach r) (s : Bool) :
    g.StepLe b b (g.nv + 1) (T.tRel r s) [] := by
  obtain ⟨hx, hp⟩ := T.rv_spec h
  have hr' : (if s then g.inv r else r) ∈ g.rels := by cases s <;> simp [hr, hc.inv_rel r hr]
  have hp' : g.Path (T.rv r) (T.rv r) (if s then g.inv r else r) := by
    cases s
    · exact hp
    · exact Path.inv hp
  have c1 := (StepLe.rel hr' hp').context (T.path _ hx) (Path.inv (T.path _ hx))
  simp only [List.append_nil] at c1
  have c2 := StepLe.mul_inv _ (T.path _ hx)
  have := c1.trans c2
  have hl := T.len _ hx
  exact this.mono (by omega)

/-- The count of the transported relator is the count of the relator, negated for the inverse. -/
theorem cnt_tRel {r : List g.Letter} (h : T.Reach r) (s : Bool) (e : Fin g.nv × g.Pos) :
    T.cnt (T.tRel r s) e = if s then -T.cnt r e else T.cnt r e := by
  obtain ⟨hx, -⟩ := T.rv_spec h
  unfold tRel
  rw [cnt_append, cnt_append, cnt_inv, T.cnt_t hx]
  cases s <;> simp [cnt_inv]

/-- The transported relator has length at most `2 nv` plus its length. -/
theorem length_tRel {r : List g.Letter} (h : T.Reach r) (s : Bool) :
    (T.tRel r s).length ≤ 2 * g.nv + r.length := by
  obtain ⟨hx, -⟩ := T.rv_spec h
  have hl := T.len _ hx
  unfold tRel
  cases s <;> simp [length_inv] <;> omega

open Classical in
/-- The block of transported relators cancelling `c i` copies of the `i`-th row. -/
noncomputable def blk (c : Fin g.rels.dedup.length → ℤ) (i : Fin g.rels.dedup.length) : List g.Letter :=
  if T.Reach (g.rels.dedup.get i) then rep (c i).natAbs (T.tRel (g.rels.dedup.get i) (decide (0 < c i))) else []

/-- The count of a block is minus its coefficient times the row of its relator. -/
theorem cnt_blk (c : Fin g.rels.dedup.length → ℤ) (i : Fin g.rels.dedup.length) (e : Fin g.nv × g.Pos) :
    T.cnt (T.blk c i) e = -(c i * T.row (g.rels.dedup.get i) e) := by
  unfold blk row
  split_ifs with h
  · rw [cnt_rep, cnt_tRel T h]
    by_cases hc : 0 < c i
    · simp only [hc, decide_true, ite_true]
      rw [Int.natAbs_of_nonneg hc.le, Int.mul_neg]
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul]
  · rw [cnt_nil]; simp

/-- Every block is a loop at the base. -/
theorem path_blk (c : Fin g.rels.dedup.length → ℤ) (i : Fin g.rels.dedup.length) : g.Path b b (T.blk c i) := by
  unfold blk; split_ifs with h
  · exact path_rep (T.path_tRel h _) _
  · exact Path.nil b

/-- Under the checks, the block word of the coefficient vector `c` at relation `i` reduces to the
    empty word within `|c i| (nv + 1)` steps. -/
theorem StepLe.blk (hc : g.Checks) (c : Fin g.rels.dedup.length → ℤ) (i : Fin g.rels.dedup.length) :
    g.StepLe b b ((c i).natAbs * (g.nv + 1)) (T.blk c i) [] := by
  unfold SpanTree.blk; split_ifs with h
  · exact StepLe.rep (T.path_tRel h _) (StepLe.tRel T hc (List.mem_dedup.1 (List.get_mem g.rels.dedup i)) h _) _
  · exact StepLe.refl (Path.nil b) _

/-- The length of a block is at most its coefficient times `2 nv + ℓ`. -/
theorem length_blk (c : Fin g.rels.dedup.length → ℤ) (i : Fin g.rels.dedup.length) {ℓ : ℕ}
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) : (T.blk c i).length ≤ (c i).natAbs * (2 * g.nv + ℓ) := by
  unfold blk; split_ifs with h
  · rw [length_rep]
    exact Nat.mul_le_mul_left _ ((T.length_tRel h _).trans (by have := hℓ _ (List.mem_dedup.1 (List.get_mem g.rels.dedup i)); omega))
  · simp

/-- All blocks, in the order of the relators. -/
noncomputable def blocks (c : Fin g.rels.dedup.length → ℤ) : List g.Letter := (List.finRange g.rels.dedup.length).flatMap (T.blk c)

/-- The signed edge count of a `flatMap` is the sum of the counts. -/
theorem cnt_flatMap {ι : Type} (l : List ι) (f : ι → List g.Letter) (e : Fin g.nv × g.Pos) :
    T.cnt (l.flatMap f) e = (l.map fun i => T.cnt (f i) e).sum := by
  induction l with
  | nil => simp [cnt_nil]
  | cons i l ih => simp [List.flatMap_cons, cnt_append, ih]

/-- The count of all blocks is minus the combination of the relator rows. -/
theorem cnt_blocks (c : Fin g.rels.dedup.length → ℤ) (e : Fin g.nv × g.Pos) :
    T.cnt (T.blocks c) e = -∑ i, c i * T.row (g.rels.dedup.get i) e := by
  rw [blocks, cnt_flatMap, Fin.sum_univ_def]
  generalize List.finRange g.rels.dedup.length = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, T.cnt_blk c i e]; omega

/-- A concatenation of loops at the base is a loop at the base. -/
theorem path_flatMap {ι : Type} (l : List ι) (f : ι → List g.Letter) (h : ∀ i ∈ l, g.Path b b (f i)) :
    g.Path b b (l.flatMap f) := by
  induction l with
  | nil => exact Path.nil b
  | cons i l ih =>
    simp only [List.flatMap_cons]
    exact Path.append (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A concatenation of loops reducing to the empty word reduces within the sum of the bounds. -/
theorem StepLe.flatMap {ι : Type} (l : List ι) (f : ι → List g.Letter) (k : ι → ℕ)
    (hp : ∀ i ∈ l, g.Path b b (f i)) (h : ∀ i ∈ l, g.StepLe b b (k i) (f i) []) :
    g.StepLe b b (l.map k).sum (l.flatMap f) [] := by
  induction l with
  | nil => exact StepLe.refl (Path.nil b) _
  | cons i l ih =>
    have hp' : ∀ j ∈ l, g.Path b b (f j) := fun j hj => hp j (List.mem_cons_of_mem _ hj)
    have c1 := (h i List.mem_cons_self).context (Path.nil b) (path_flatMap l f hp')
    simp only [List.nil_append] at c1
    have := c1.trans (ih hp' fun j hj => h j (List.mem_cons_of_mem _ hj))
    simpa [List.flatMap_cons] using this

/-- The length of a `flatMap` is at most the sum of the length bounds. -/
theorem length_flatMap_le {ι : Type} (l : List ι) (f : ι → List g.Letter) (k : ι → ℕ)
    (h : ∀ i ∈ l, (f i).length ≤ k i) : (l.flatMap f).length ≤ (l.map k).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := h i List.mem_cons_self
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    omega

/-- The total size of a coefficient vector. -/
def csize (c : Fin g.rels.dedup.length → ℤ) : ℕ := ∑ i, (c i).natAbs

/-- The cancellation cost is monotone. -/
theorem cancelCost_mono {m m' : ℕ} (n : ℕ) (h : m ≤ m') : cancelCost m n ≤ cancelCost m' n :=
  Nat.mul_le_mul h (cancelStep_mono n h)

/-- The derivation length for a loop of length `L` whose counts are a combination of rows with coefficients of
total size `S`, relators of length at most `ℓ`, on `n` vertices. -/
def relCost (n ℓ L S : ℕ) : ℕ := S * (n + 1) + n * (L + S * (2 * n + ℓ)) + cancelCost (L + S * (2 * n + ℓ)) n

/-- **A loop whose count lies in the row lattice is trivial** (Section 44), with an
explicit length. -/
theorem StepLe.of_InL (hc : g.Checks) {ℓ : ℕ} (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) {w : List g.Letter}
    (hw : g.Path b b w) (c : Fin g.rels.dedup.length → ℤ) (hcnt : ∀ e, T.cnt w e = ∑ i, c i * T.row (g.rels.dedup.get i) e) :
    g.StepLe b b (relCost g.nv ℓ w.length (csize c)) w [] := by
  set F := T.blocks c
  have pF : g.Path b b F := path_flatMap _ _ fun i _ => T.path_blk c i
  have hF := StepLe.flatMap (List.finRange g.rels.dedup.length) (T.blk c) (fun i => (c i).natAbs * (g.nv + 1))
    (fun i _ => T.path_blk c i) (fun i _ => StepLe.blk T hc c i)
  have hsum : ((List.finRange g.rels.dedup.length).map fun i => (c i).natAbs * (g.nv + 1)).sum = csize c * (g.nv + 1) := by
    rw [csize, Finset.sum_mul, Fin.sum_univ_def]
  rw [hsum] at hF
  have c1 := hF.symm.context hw (Path.nil b)
  simp only [List.append_nil] at c1
  -- the extended loop has count zero
  set W := w ++ F
  have pW : g.Path b b W := Path.append hw pF
  have hz : ∀ e, T.cnt W e = 0 := fun e => by
    rw [cnt_append, hcnt, cnt_blocks]; omega
  have lF : F.length ≤ csize c * (2 * g.nv + ℓ) := by
    have := length_flatMap_le (List.finRange g.rels.dedup.length) (T.blk c) (fun i => (c i).natAbs * (2 * g.nv + ℓ))
      (fun i _ => T.length_blk c i hℓ)
    rw [csize, Finset.sum_mul, Fin.sum_univ_def]; exact this
  have lW : W.length ≤ w.length + csize c * (2 * g.nv + ℓ) := by simp [W]; omega
  have c2 := StepLe.ins T W T.b_mem pW
  rw [T.t_b] at c2
  simp only [List.nil_append, List.append_nil] at c2
  have c3 := StepLe.cancel T hc W.length W rfl (T.src_mem pW T.b_mem) hz
  have := (c1.trans c2).trans c3
  refine this.mono ?_
  unfold relCost
  have h1 := Nat.mul_le_mul_left g.nv lW
  have h2 := cancelCost_mono g.nv lW
  omega

/-- **The loop group is the free abelian group on the returns modulo the rows** (Section 44), as a criterion:
a loop at `b` is trivial exactly when its count lies in the row lattice. -/
theorem trivial_iff (hc : g.Checks) {w : List g.Letter} (hw : g.Path b b w) :
    (∃ M, g.StepIn b b M w []) ↔ T.InL (T.cnt w) := by
  constructor
  · rintro ⟨M, h⟩; exact InL.of_stepIn T hc h
  · rintro ⟨c, hcnt⟩
    have key : ∀ (l : List (List g.Letter)), ∀ r ∈ l, r.length ≤ (l.map List.length).sum := by
      intro l
      induction l with
      | nil => intro r hr; exact absurd hr List.not_mem_nil
      | cons r' l ih =>
        intro r hr
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hr with rfl | hr
        · omega
        · have := ih r hr; omega
    have hℓ : ∀ r ∈ g.rels, r.length ≤ (g.rels.map List.length).sum := key g.rels
    obtain ⟨M, -, h⟩ := StepLe.of_InL T hc hℓ hw c hcnt
    exact ⟨M, h⟩

end SpanTree

end LoopGraph

end SymPlGH.Decision.Loops
