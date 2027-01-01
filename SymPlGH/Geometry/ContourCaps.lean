module

public import SymPlGH.Geometry.ContourProgram

/-!
# Cap orders by a stack scan

Section 13 and Lemma 17.22 (a tree is evaluated by tensor operations on consecutive intervals
followed by innermost caps). The executable version scans for the first equal adjacent pair.

`capScan M st w` reads the word `w` with a stack `st`: a dart whose mate is on top of the
stack pops it and records the popped dart; any other dart is pushed. The recorded darts are a
cap order of the word whenever the stack ends empty (`isCapOrder_capScan`): each pop removes
two darts adjacent in the current word `st.reverse ++ w`. On a duplicate-free word in which
every dart has its mate, no dart is its own mate, and no two mates alternate, the stack does
end empty (`capScan_stack_eq_nil`): the stack never holds two adjacent mates, and a nonempty
closed noncrossing word always has an adjacent pair of mates (`exists_adjacentPair`).
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source
open scoped List

variable (M : MapCode)

/-- The stack scan: the final stack and the popped darts, in order. -/
def capScan : List (Fin M.dartCount) → List (Fin M.dartCount) →
    List (Fin M.dartCount) × List (Fin M.dartCount)
  | st, [] => (st, [])
  | [], x :: w => capScan [x] w
  | t :: st, x :: w =>
      if x = M.pairing t then ((capScan st w).1, t :: (capScan st w).2)
      else capScan (x :: t :: st) w

variable {M}

/-- In a list `l ++ [t, pairing t] ++ r` without duplicates, removing the pair at `t` gives `l ++
    r`. -/
theorem removePair_of_nodup {l r : List (Fin M.dartCount)} {t : Fin M.dartCount}
    (hnd : (l ++ [t, M.pairing t] ++ r).Nodup) :
    removePair M (l ++ [t, M.pairing t] ++ r) t = l ++ r := by
  have hl : ∀ d ∈ l, d ≠ t ∧ d ≠ M.pairing t := by
    intro d hd
    have h := List.nodup_append.1 (List.nodup_append.1 hnd).1
    exact ⟨fun e => h.2.2 d hd t (by simp) e, fun e => h.2.2 d hd _ (by simp) e⟩
  have hr : ∀ d ∈ r, d ≠ t ∧ d ≠ M.pairing t := by
    intro d hd
    have h := (List.nodup_append.1 hnd).2.2
    exact ⟨fun e => h t (by simp) d hd e.symm, fun e => h _ (by simp) d hd e.symm⟩
  simp only [removePair, List.filter_append, List.filter_cons, ne_eq, not_true_eq_false,
    false_and, decide_false, Bool.false_eq_true, ite_false, and_false, List.filter_nil,
    List.append_nil]
  rw [List.filter_eq_self.2 (fun d hd => by simpa using hl d hd),
    List.filter_eq_self.2 (fun d hd => by simpa using hr d hd)]

/-- **The scan writes a cap order** when its stack ends empty. -/
theorem isCapOrder_capScan : ∀ (w st : List (Fin M.dartCount)),
    (st.reverse ++ w).Nodup → (capScan M st w).1 = [] →
      IsCapOrder M (st.reverse ++ w) (capScan M st w).2
  | [], st, _, h => by
    simp only [capScan] at h ⊢
    subst h; rfl
  | x :: w, [], hnd, h => by
    simp only [capScan] at h ⊢
    have := isCapOrder_capScan w [x] (by simpa using hnd) h
    simpa using this
  | x :: w, t :: st, hnd, h => by
    simp only [capScan] at h ⊢
    by_cases hx : x = M.pairing t
    · simp only [hx, ↓reduceIte] at h ⊢
      subst hx
      have hword : (t :: st).reverse ++ M.pairing t :: w = st.reverse ++ [t, M.pairing t] ++ w := by
        simp
      rw [hword] at hnd ⊢
      refine ⟨⟨st.reverse, w, Or.inl rfl⟩, ?_⟩
      rw [removePair_of_nodup hnd]
      exact isCapOrder_capScan w st (by
        have := hnd.sublist (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl w))
        simpa using this) h
    · simp only [hx, ↓reduceIte] at h ⊢
      have := isCapOrder_capScan w (x :: t :: st) (by simpa using hnd) h
      simpa using this

/-- Every mate of a dart of the word is in the word. -/
def WordClosed (M : MapCode) (w : List (Fin M.dartCount)) : Prop := ∀ x ∈ w, M.pairing x ∈ w

/-- **A nonempty closed noncrossing word has two adjacent mates.** -/
theorem exists_adjacentPair (hfree : ∀ x, M.pairing x ≠ x)
    (hinv : Function.Involutive M.pairing) :
    ∀ (n : ℕ) (w : List (Fin M.dartCount)), w.length = n → w ≠ [] → w.Nodup →
      WordClosed M w → ChordWordNoncrossing M.pairing w → ∃ a ∈ w, AdjacentPair M w a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hlen hne hnd hcl hnc
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hma : M.pairing a ∈ rest := by
    rcases List.mem_cons.1 (hcl a (by simp)) with h | h
    · exact absurd h (hfree a)
    · exact h
  obtain ⟨inside, after, hrest⟩ := List.append_of_mem hma
  subst hrest
  by_cases hin : inside = []
  · subst hin
    exact ⟨a, by simp, [], after, Or.inl (by simp)⟩
  have hnd' : (a :: (inside ++ M.pairing a :: after)).Nodup := hnd
  have ha_in : a ∉ inside := fun h => by
    simp only [List.nodup_cons, List.mem_append, List.mem_cons] at hnd'
    exact hnd'.1 (Or.inl h)
  have hma_in : M.pairing a ∉ inside := fun h => by
    have := (List.nodup_cons.1 hnd').2
    rw [List.nodup_append] at this
    exact this.2.2 _ h _ (by simp) rfl
  have hsub_in : inside <+ a :: (inside ++ M.pairing a :: after) :=
    ((List.sublist_append_left _ _).cons a)
  have hcl_in : WordClosed M inside := by
    intro b hb
    have hmb := hcl b (hsub_in.subset hb)
    rcases List.mem_cons.1 hmb with h | h
    · exact absurd (by rw [← h, hinv b]) (fun e : b = M.pairing a => hma_in (e ▸ hb))
    rcases List.mem_append.1 h with h | h
    · exact h
    rcases List.mem_cons.1 h with h | h
    · exact absurd (hinv.injective h) (fun e => ha_in (e ▸ hb))
    · exfalso
      apply hnc a b
      have hb' : [b] <+ inside := List.singleton_sublist.2 hb
      have hmb' : [M.pairing b] <+ after := List.singleton_sublist.2 h
      have := ((hb'.append ((List.Sublist.refl [M.pairing a]).append hmb')).cons_cons a)
      simpa using this
  have hlt : inside.length < n := by rw [← hlen]; simp
  obtain ⟨b, hb, l, r, hlr⟩ := ih _ hlt inside rfl hin (hnd.sublist hsub_in) hcl_in
    (hnc.sublist hsub_in)
  refine ⟨b, by simp [hb], a :: l, r ++ M.pairing a :: after, ?_⟩
  rcases hlr with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

/-- Removing a pair keeps a word closed. -/
theorem wordClosed_removePair (hinv : Function.Involutive M.pairing) {w : List (Fin M.dartCount)}
    (hcl : WordClosed M w) (t : Fin M.dartCount) : WordClosed M (removePair M w t) := by
  intro y hy
  simp only [removePair, List.mem_filter, decide_eq_true_eq] at hy ⊢
  refine ⟨hcl y hy.1, fun e => hy.2.2 ?_, fun e => hy.2.1 ?_⟩
  · rw [← e, hinv]
  · exact hinv.injective e

/-- No two consecutive entries of a stack are mates (the upper is not the mate of the lower). -/
def NoAdjacentMates (M : MapCode) : List (Fin M.dartCount) → Prop
  | a :: b :: r => a ≠ M.pairing b ∧ NoAdjacentMates M (b :: r)
  | _ => True

/-- The tail of a dart list with no adjacent mates has no adjacent mates. -/
theorem NoAdjacentMates.tail {a : Fin M.dartCount} {r : List (Fin M.dartCount)}
    (h : NoAdjacentMates M (a :: r)) : NoAdjacentMates M r := by
  rcases r with _ | ⟨b, r⟩
  · trivial
  · exact h.2

/-- In a list without adjacent mates, adjacent entries are not mates. -/
theorem noAdjacentMates_middle {p q : Fin M.dartCount} :
    ∀ (A B : List (Fin M.dartCount)), NoAdjacentMates M (A ++ [q, p] ++ B) → q ≠ M.pairing p
  | [], B, h => h.1
  | a :: A, B, h => noAdjacentMates_middle A B (NoAdjacentMates.tail (by simpa using h))

/-- **The stack ends empty** on a closed noncrossing duplicate-free word. -/
theorem capScan_stack_eq_nil (hfree : ∀ x, M.pairing x ≠ x)
    (hinv : Function.Involutive M.pairing) :
    ∀ (w st : List (Fin M.dartCount)), (st.reverse ++ w).Nodup → WordClosed M (st.reverse ++ w) →
      ChordWordNoncrossing M.pairing (st.reverse ++ w) →
      NoAdjacentMates M st → (capScan M st w).1 = []
  | [], st, hnd, hcl, hnc, hch => by
    simp only [capScan]
    by_contra hne
    simp only [List.append_nil] at hnd hcl hnc
    obtain ⟨a, -, l, r, hlr⟩ := exists_adjacentPair hfree hinv _ st.reverse rfl
      (by simpa using hne) hnd hcl hnc
    -- two adjacent entries of the reversed stack are consecutive on the stack
    have hrev : ∀ p q : Fin M.dartCount, st.reverse = l ++ [p, q] ++ r → q ≠ M.pairing p := by
      intro p q h
      have h' : st = r.reverse ++ [q, p] ++ l.reverse := by
        have := congrArg List.reverse h; simpa using this
      rw [h'] at hch
      exact noAdjacentMates_middle _ _ hch
    rcases hlr with h | h
    · exact hrev _ _ h rfl
    · exact hrev _ _ h (hinv a).symm
  | x :: w, [], hnd, hcl, hnc, _ => by
    simp only [capScan]
    exact capScan_stack_eq_nil hfree hinv w [x] (by simpa using hnd) (by simpa using hcl)
      (by simpa using hnc) trivial
  | x :: w, t :: st, hnd, hcl, hnc, hch => by
    simp only [capScan]
    by_cases hx : x = M.pairing t
    · simp only [hx, ↓reduceIte]
      subst hx
      have hword : (t :: st).reverse ++ M.pairing t :: w = st.reverse ++ [t, M.pairing t] ++ w := by
        simp
      rw [hword] at hnd hcl hnc
      have hrem := removePair_of_nodup hnd
      have hsub : st.reverse ++ w <+ st.reverse ++ [t, M.pairing t] ++ w :=
        List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl w)
      refine capScan_stack_eq_nil hfree hinv w st (hnd.sublist hsub) ?_ (hnc.sublist hsub) hch.tail
      rw [← hrem]
      exact wordClosed_removePair hinv hcl t
    · simp only [hx, ↓reduceIte]
      exact capScan_stack_eq_nil hfree hinv w (x :: t :: st) (by simpa using hnd)
        (by simpa using hcl) (by simpa using hnc) ⟨hx, hch⟩

/-- **The scan of a closed noncrossing word is a cap order of it.** -/
theorem isCapOrder_capScan_nil (hfree : ∀ x, M.pairing x ≠ x) (hinv : Function.Involutive M.pairing)
    {w : List (Fin M.dartCount)} (hnd : w.Nodup) (hcl : WordClosed M w)
    (hnc : ChordWordNoncrossing M.pairing w) : IsCapOrder M w (capScan M [] w).2 := by
  have h := isCapOrder_capScan w [] (by simpa using hnd)
    (capScan_stack_eq_nil hfree hinv w [] (by simpa using hnd) (by simpa using hcl)
      (by simpa using hnc) trivial)
  simpa using h

end SymPlGH.Geometry
