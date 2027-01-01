module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeSpec

/-!
# The events of a detached tree read from its last token, and their matching (Lemma 14.36)

The events of a tree read backwards (`rEvs`, `rEvs_eq`) list a crossing as its back, its child and its front, and an
equality tensor of at least two further legs as its join, its further subtrees, its first subtree and its duplication.
The back of a crossing and the join open a block, the front and the duplication close it. One pass with a stack of
indices pairs every opening event with the event that closes it (`dtMatchStep`, `dtPairsOf`); the event closing the block
of a subtree that starts at an opening event is the last event of the subtree (`dtCloseOf_block`), whatever events come
before and after it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The events read backwards -/

mutual
/-- **The events of a tree read backwards.** -/
def rEvs : RTree → List Ev
  | .equality cs => rEvsF cs
  | .crossing _ p inv c => .xpost p inv :: (rEvs c ++ [.xpre p inv])
  | .readout _ k p d => [.rd k p d]
  | .corner _ => [.corner]

/-- The events of the further legs of an equality tensor read backwards. -/
def rEvsF : RForest → List Ev
  | .nil => [.empty]
  | .cons t .nil => rEvs t
  | .cons t (.cons u rest) => .swap :: (rEvsF (.cons u rest) ++ (rEvs t ++ [.dup]))
end

mutual
theorem rEvs_eq : ∀ t : RTree, rEvs t = (treeEvs t).reverse
  | .equality cs => by rw [rEvs, treeEvs, rEvsF_eq cs]
  | .crossing _ p inv c => by simp [rEvs, treeEvs, rEvs_eq c]
  | .readout _ k p d => by simp [rEvs, treeEvs]
  | .corner _ => by simp [rEvs, treeEvs]

theorem rEvsF_eq : ∀ f : RForest, rEvsF f = (forestEvs f).reverse
  | .nil => by simp [rEvsF, forestEvs]
  | .cons t .nil => by rw [rEvsF, forestEvs, rEvs_eq t]
  | .cons t (.cons u rest) => by
      rw [rEvsF, forestEvs, rEvsF_eq (.cons u rest), rEvs_eq t]
      simp
end

/-- An event that opens a block: the back of a crossing or the join of an equality tensor. -/
def Ev.isOpen : Ev → Bool
  | .xpost _ _ => true
  | .swap => true
  | _ => false

/-- An event that closes a block: the front of a crossing or the duplication of an equality tensor. -/
def Ev.isClose : Ev → Bool
  | .xpre _ _ => true
  | .dup => true
  | _ => false

mutual
theorem rEvs_head : ∀ t : RTree, ∃ e l, rEvs t = e :: l ∧ e.isClose = false
  | .equality cs => by rw [rEvs]; exact rEvsF_head cs
  | .crossing _ p inv c => ⟨_, _, rfl, rfl⟩
  | .readout _ k p d => ⟨_, _, rfl, rfl⟩
  | .corner _ => ⟨_, _, rfl, rfl⟩

theorem rEvsF_head : ∀ f : RForest, ∃ e l, rEvsF f = e :: l ∧ e.isClose = false
  | .nil => ⟨_, _, rfl, rfl⟩
  | .cons t .nil => by rw [rEvsF]; exact rEvs_head t
  | .cons t (.cons u rest) => ⟨_, _, rfl, rfl⟩
end

mutual
theorem rEvs_last : ∀ t : RTree, ∃ l e, rEvs t = l ++ [e] ∧ e.isOpen = false
  | .equality cs => by rw [rEvs]; exact rEvsF_last cs
  | .crossing _ p inv c => ⟨.xpost p inv :: rEvs c, .xpre p inv, by simp [rEvs], rfl⟩
  | .readout _ k p d => ⟨[], _, rfl, rfl⟩
  | .corner _ => ⟨[], _, rfl, rfl⟩

theorem rEvsF_last : ∀ f : RForest, ∃ l e, rEvsF f = l ++ [e] ∧ e.isOpen = false
  | .nil => ⟨[], _, rfl, rfl⟩
  | .cons t .nil => by rw [rEvsF]; exact rEvs_last t
  | .cons t (.cons u rest) => ⟨.swap :: (rEvsF (.cons u rest) ++ rEvs t), .dup, by simp [rEvsF], rfl⟩
end

/-! ## Indexed events -/

/-- The events of a list with their indices from `a`. -/
def dtIxs : List Ev → ℕ → List (ℕ × Ev)
  | [], _ => []
  | e :: l, a => (a, e) :: dtIxs l (a + 1)

theorem dtIxs_append : ∀ (l m : List Ev) (a : ℕ), dtIxs (l ++ m) a = dtIxs l a ++ dtIxs m (a + l.length)
  | [], m, a => by simp [dtIxs]
  | e :: l, m, a => by
      rw [List.cons_append, dtIxs, dtIxs, dtIxs_append l m (a + 1)]
      simp [Nat.add_assoc, Nat.add_comm 1]

theorem dtIxs_eq_mapIdx : ∀ (l : List Ev) (a : ℕ), dtIxs l a = l.mapIdx fun k e => (a + k, e)
  | [], a => rfl
  | e :: l, a => by
      rw [dtIxs, List.mapIdx_cons, dtIxs_eq_mapIdx l (a + 1)]
      simp [Nat.add_assoc, Nat.add_comm 1]

theorem length_ixs : ∀ (l : List Ev) (a : ℕ), (dtIxs l a).length = l.length
  | [], _ => rfl
  | e :: l, a => by simp [dtIxs, length_ixs l (a + 1)]

theorem mem_ixs : ∀ (l : List Ev) (a : ℕ) (q : ℕ × Ev), q ∈ dtIxs l a → a ≤ q.1 ∧ q.1 < a + l.length
  | [], _, _, h => by simp [dtIxs] at h
  | e :: l, a, q, h => by
      simp only [dtIxs, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := mem_ixs l (a + 1) q h
        simp only [List.length_cons]; omega

/-! ## The matching of the blocks -/

/-- A step of the matching: an opening event pushes its index, a closing event pops the index of the event it closes
and records the pair. -/
def dtMatchStep (st : List ℕ × List (ℕ × ℕ)) (q : ℕ × Ev) : List ℕ × List (ℕ × ℕ) :=
  if q.2.isOpen then (q.1 :: st.1, st.2)
  else if q.2.isClose then
    match st.1 with
    | [] => st
    | s :: r => (r, st.2 ++ [(s, q.1)])
  else st

/-- **The pairs of an opening event and the event that closes it.** -/
def dtPairsOf (L : List Ev) : List (ℕ × ℕ) := ((dtIxs L 0).foldl dtMatchStep ([], [])).2

/-- **The index of the event that closes the block opened at the index `s`.** -/
def dtCloseOf (L : List Ev) (s : ℕ) : ℕ := (((dtPairsOf L).find? fun q => q.1 == s).map Prod.snd).getD 0

/-- A block of the events of a subtree pushes nothing and pairs its own events, the first with the last when the first
opens a block. -/
def DtBalanced (M : List Ev) : Prop :=
  ∀ (a : ℕ) (st : List ℕ × List (ℕ × ℕ)), ∃ P : List (ℕ × ℕ), (dtIxs M a).foldl dtMatchStep st = (st.1, st.2 ++ P) ∧
    (∀ q ∈ P, a ≤ q.1 ∧ q.1 < a + M.length) ∧
    (∀ e l, M = e :: l → e.isOpen = true → ∃ P', P = P' ++ [(a, a + M.length - 1)] ∧ ∀ q ∈ P', a < q.1)

theorem foldl_matchStep_append (l m : List (ℕ × Ev)) (st : List ℕ × List (ℕ × ℕ)) :
    (l ++ m).foldl dtMatchStep st = m.foldl dtMatchStep (l.foldl dtMatchStep st) := List.foldl_append

theorem balanced_leaf (e : Ev) (ho : e.isOpen = false) (hc : e.isClose = false) : DtBalanced [e] := by
  intro a st
  refine ⟨[], ?_, by simp, ?_⟩
  · simp [dtIxs, dtMatchStep, ho, hc]
  · intro e' l he hop
    simp only [List.cons.injEq] at he
    rw [← he.1] at hop; rw [ho] at hop; exact absurd hop (by simp)

theorem balanced_wrap (o c : Ev) (ho : o.isOpen = true) (hc : c.isOpen = false) (hcc : c.isClose = true)
    (M : List Ev) (hM : DtBalanced M) : DtBalanced (o :: (M ++ [c])) := by
  intro a st
  obtain ⟨P, hP, hPr, -⟩ := hM (a + 1) (a :: st.1, st.2)
  refine ⟨P ++ [(a, a + (M.length + 1))], ?_, ?_, ?_⟩
  · rw [dtIxs, List.foldl_cons, dtIxs_append, foldl_matchStep_append]
    have h1 : dtMatchStep st (a, o) = (a :: st.1, st.2) := by simp [dtMatchStep, ho]
    rw [h1, hP]
    simp [dtIxs, dtMatchStep, hc, hcc, Nat.add_assoc, Nat.add_comm 1]
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · have := hPr q hq; simp only [List.length_cons, List.length_append]; omega
    · simp
  · intro e l he _
    refine ⟨P, by simp, fun q hq => ?_⟩
    have := hPr q hq; omega

theorem balanced_join (M N : List Ev) (hM : DtBalanced M) (hN : DtBalanced N) :
    DtBalanced (.swap :: (M ++ (N ++ [.dup]))) := by
  intro a st
  obtain ⟨P, hP, hPr, -⟩ := hM (a + 1) (a :: st.1, st.2)
  obtain ⟨Q, hQ, hQr, -⟩ := hN (a + 1 + M.length) (a :: st.1, st.2 ++ P)
  refine ⟨(P ++ Q) ++ [(a, a + (M.length + N.length + 1))], ?_, ?_, ?_⟩
  · rw [dtIxs, List.foldl_cons, dtIxs_append, foldl_matchStep_append, dtIxs_append, foldl_matchStep_append]
    have h1 : dtMatchStep st (a, .swap) = (a :: st.1, st.2) := by simp [dtMatchStep, Ev.isOpen]
    rw [h1, hP, hQ]
    simp [dtIxs, dtMatchStep, Ev.isOpen, Ev.isClose, Nat.add_assoc, Nat.add_comm 1]
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    simp only [List.length_cons, List.length_append]
    rcases hq with (hq | hq) | rfl
    · have := hPr q hq; omega
    · have := hQr q hq; omega
    · simp
  · intro e l he _
    refine ⟨P ++ Q, by simp; omega, fun q hq => ?_⟩
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · have := hPr q hq; omega
    · have := hQr q hq; omega

mutual
theorem rEvs_balanced : ∀ t : RTree, DtBalanced (rEvs t)
  | .equality cs => by rw [rEvs]; exact rEvsF_balanced cs
  | .crossing _ p inv c => balanced_wrap _ _ rfl rfl rfl _ (rEvs_balanced c)
  | .readout _ k p d => balanced_leaf _ rfl rfl
  | .corner _ => balanced_leaf _ rfl rfl

theorem rEvsF_balanced : ∀ f : RForest, DtBalanced (rEvsF f)
  | .nil => balanced_leaf _ rfl rfl
  | .cons t .nil => by rw [rEvsF]; exact rEvs_balanced t
  | .cons t (.cons u rest) => by
      rw [rEvsF]; exact balanced_join _ _ (rEvsF_balanced (.cons u rest)) (rEvs_balanced t)
end

/-- A pass from a state whose indices are all below `a` keeps them below the end of the list. -/
theorem foldl_matchStep_below : ∀ (l : List Ev) (a : ℕ) (st : List ℕ × List (ℕ × ℕ)),
    (∀ x ∈ st.1, x < a) → (∀ q ∈ st.2, q.1 < a) →
      (∀ x ∈ ((dtIxs l a).foldl dtMatchStep st).1, x < a + l.length) ∧
        (∀ q ∈ ((dtIxs l a).foldl dtMatchStep st).2, q.1 < a + l.length)
  | [], a, st, h1, h2 => by simp only [dtIxs, List.foldl_nil, Nat.add_zero, List.length_nil]; exact ⟨h1, h2⟩
  | e :: l, a, st, h1, h2 => by
      rw [dtIxs, List.foldl_cons]
      have key : (∀ x ∈ (dtMatchStep st (a, e)).1, x < a + 1) ∧ (∀ q ∈ (dtMatchStep st (a, e)).2, q.1 < a + 1) := by
        unfold dtMatchStep
        by_cases ho : e.isOpen = true
        · simp only [ho, ite_true, List.mem_cons]
          exact ⟨fun x hx => by rcases hx with rfl | hx; omega; exact Nat.lt_succ_of_lt (h1 x hx),
            fun q hq => Nat.lt_succ_of_lt (h2 q hq)⟩
        · simp only [ho, Bool.false_eq_true, ite_false]
          by_cases hc : e.isClose = true
          · simp only [hc, ite_true]
            rcases hs : st.1 with _ | ⟨s, r⟩
            · exact ⟨fun x hx => by rw [hs] at hx; simp at hx, fun q hq => Nat.lt_succ_of_lt (h2 q hq)⟩
            · refine ⟨fun x hx => Nat.lt_succ_of_lt (h1 x (by rw [hs]; exact List.mem_cons_of_mem _ hx)), ?_⟩
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | rfl
              · exact Nat.lt_succ_of_lt (h2 q hq)
              · have := h1 s (by rw [hs]; exact List.mem_cons_self); simp; omega
          · simp only [hc, Bool.false_eq_true, ite_false]
            exact ⟨fun x hx => Nat.lt_succ_of_lt (h1 x hx), fun q hq => Nat.lt_succ_of_lt (h2 q hq)⟩
      have := foldl_matchStep_below l (a + 1) _ key.1 key.2
      simp only [List.length_cons]
      refine ⟨fun x hx => ?_, fun q hq => ?_⟩
      · have := this.1 x hx; omega
      · have := this.2 q hq; omega

/-- A pass from a state whose indices avoid the interval `[lo, hi)`, over events from `a ≥ hi`, records only pairs whose
first index avoids the interval. -/
theorem foldl_matchStep_avoid (lo hi : ℕ) : ∀ (l : List Ev) (a : ℕ) (st : List ℕ × List (ℕ × ℕ)), hi ≤ a →
    (∀ x ∈ st.1, x < lo ∨ hi ≤ x) → ∃ Q, ((dtIxs l a).foldl dtMatchStep st).2 = st.2 ++ Q ∧ ∀ q ∈ Q, q.1 < lo ∨ hi ≤ q.1
  | [], a, st, _, _ => ⟨[], by simp [dtIxs], by simp⟩
  | e :: l, a, st, ha, h1 => by
      rw [dtIxs, List.foldl_cons]
      have key : ∃ Q0, (dtMatchStep st (a, e)).2 = st.2 ++ Q0 ∧ (∀ q ∈ Q0, q.1 < lo ∨ hi ≤ q.1) ∧
          ∀ x ∈ (dtMatchStep st (a, e)).1, x < lo ∨ hi ≤ x := by
        unfold dtMatchStep
        by_cases ho : e.isOpen = true
        · simp only [ho, ite_true, List.mem_cons]
          exact ⟨[], by simp, by simp, fun x hx => by rcases hx with rfl | hx; right; omega; exact h1 x hx⟩
        · simp only [ho, Bool.false_eq_true, ite_false]
          by_cases hc : e.isClose = true
          · simp only [hc, ite_true]
            rcases hs : st.1 with _ | ⟨s, r⟩
            · exact ⟨[], by simp, by simp, fun x hx => h1 x hx⟩
            · refine ⟨[(s, a)], rfl, ?_, fun x hx => h1 x (by rw [hs]; exact List.mem_cons_of_mem _ hx)⟩
              intro q hq
              simp only [List.mem_singleton] at hq
              subst hq
              exact h1 s (by rw [hs]; exact List.mem_cons_self)
          · simp only [hc, Bool.false_eq_true, ite_false]
            exact ⟨[], by simp, by simp, h1⟩
      obtain ⟨Q0, hQ0, hQ0r, hst⟩ := key
      obtain ⟨Q, hQ, hQr⟩ := foldl_matchStep_avoid lo hi l (a + 1) _ (by omega) hst
      refine ⟨Q0 ++ Q, by rw [hQ, hQ0, List.append_assoc], fun q hq => ?_⟩
      simp only [List.mem_append] at hq
      rcases hq with hq | hq
      · exact hQ0r q hq
      · exact hQr q hq

/-- **The event closing a block at the head of a balanced list inside any list is its last event.** -/
theorem dtCloseOf_block (A M B : List Ev) (hM : DtBalanced M) (e : Ev) (l : List Ev) (he : M = e :: l)
    (ho : e.isOpen = true) : dtCloseOf (A ++ M ++ B) A.length = A.length + M.length - 1 := by
  unfold dtCloseOf dtPairsOf
  rw [dtIxs_append, dtIxs_append, foldl_matchStep_append, foldl_matchStep_append]
  set a := A.length
  set stA := (dtIxs A 0).foldl dtMatchStep ([], [])
  have hA := foldl_matchStep_below A 0 ([], []) (by simp) (by simp)
  simp only [Nat.zero_add] at hA
  obtain ⟨P, hP, hPr, hlast⟩ := hM (0 + a) stA
  obtain ⟨P', rfl, hP'⟩ := hlast e l he ho
  rw [hP]
  have hlen : 0 + (A ++ M).length = 0 + a + M.length := by simp [a]
  rw [hlen]
  obtain ⟨Q, hQ, hQr⟩ := foldl_matchStep_avoid a (a + M.length) B (0 + a + M.length) (stA.1, stA.2 ++ (P' ++ [(0 + a, 0 + a + M.length - 1)]))
    (by omega) (fun x hx => Or.inl (hA.1 x hx))
  rw [hQ]
  have hMpos : 0 < M.length := by rw [he]; simp
  have hnA : ∀ q ∈ stA.2, (q.1 == a) = false := fun q hq => by have := hA.2 q hq; simp; omega
  have hnP : ∀ q ∈ P', (q.1 == a) = false := fun q hq => by have := hP' q hq; simp; omega
  rw [List.append_assoc, List.find?_append, List.find?_eq_none.mpr (fun q hq => by simp [hnA q hq]),
    Option.none_or, List.append_assoc, List.find?_append, List.find?_eq_none.mpr (fun q hq => by simp [hnP q hq]),
    Option.none_or, List.find?_append]
  simp

end SymPlGH.Paper.Section14Record
