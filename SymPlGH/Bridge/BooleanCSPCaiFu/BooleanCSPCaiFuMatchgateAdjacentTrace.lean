module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotIdentity

/-!
# Adjacent diagonal trace preserves the ordered matchgate identities

In the two mixed identities for the quotient port word, the two
removed ports contribute opposite terms. Every surviving port has
its sign shifted by two positions. This gives the contraction used
in Cai–Fu §5.1 directly on the coefficient identities.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped symmDiff

variable {V W K : Type} [LinearOrder V] [LinearOrder W] [Field K]

/-- The matchgate identities pass to the trace over two adjacent ports. -/
theorem CaiFuMatchgateIdentities.adjacent_head_trace {table : Finset W → K}
    (identity : CaiFuMatchgateIdentities table)
    (port : V ↪o W) (p q : W) (order : p < q)
    (before : ∀ i, q < port i) (t : K) :
    CaiFuMatchgateIdentities (fun s =>
      table (s.map port.toEmbedding) + t * table (s.map port.toEmbedding ∪ {p, q})) := by
  classical
  let lift (s : Finset V) := s.map port.toEmbedding
  let pair : Finset W := {p, q}
  have tail (s : Finset V) (x : W) (member : x ∈ lift s) : q < x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp member
    exact before i
  have pure (s : Finset V) : Disjoint (lift s) pair := by
    apply Finset.disjoint_left.mpr
    intro x member inPair
    rcases Finset.mem_insert.mp inPair with eq | eq
    · exact order.asymm (by simpa only [eq] using tail s x member)
    · have eq' : x = q := Finset.mem_singleton.mp eq
      exact (lt_irrefl q) (eq' ▸ tail s x member)
  have inPairAt (x : W) : x ∈ pair ↔ x = p ∨ x = q := by simp [pair]
  have noHead (s : Finset V) : p ∉ lift s ∧ q ∉ lift s :=
    ⟨fun member => order.asymm (tail s p member), fun member => (lt_irrefl q) (tail s q member)⟩
  have headDisjoint (i : V) : port i ∉ pair := by
    rw [inPairAt]
    exact not_or.mpr ⟨(order.trans (before i)).ne.symm, (before i).ne.symm⟩
  have difference (a b : Finset V) : lift (a ∆ b) = lift a ∆ lift b := by
    ext x
    by_cases hx : ∃ i, port i = x
    · obtain ⟨i, rfl⟩ := hx
      have mapped (s : Finset V) : port i ∈ lift s ↔ i ∈ s :=
        Finset.mem_map' port.toEmbedding
      simp only [Finset.mem_symmDiff, mapped]
    · have absent (s : Finset V) : x ∉ lift s := fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
        exact hx ⟨i, hi⟩
      simp only [absent, Finset.mem_symmDiff, not_false_eq_true, false_and, or_self]
  have toggle (s : Finset V) (i : V) : lift (s ∆ {i}) = lift s ∆ {port i} := by
    rw [difference]
    simp [lift]
  have mixedDifference (a b : Finset V) :
      lift a ∆ (lift b ∪ pair) = lift (a ∆ b) ∪ pair := by
    rw [difference]
    ext x
    by_cases listed : x ∈ pair
    · have ha := fun hm => Finset.disjoint_left.mp (pure a) hm listed
      have hb := fun hm => Finset.disjoint_left.mp (pure b) hm listed
      simp only [Finset.mem_symmDiff, Finset.mem_union, listed]
      tauto
    · simp only [Finset.mem_symmDiff, Finset.mem_union, listed, or_false]
  have leftP (s : Finset V) : lift s ∆ {p} = lift s ∪ {p} := by
    ext x
    by_cases eq : x = p
    · subst x
      simp [Finset.mem_symmDiff, (noHead s).1]
    · simp [Finset.mem_symmDiff, eq]
  have leftQ (s : Finset V) : lift s ∆ {q} = lift s ∪ {q} := by
    ext x
    by_cases eq : x = q
    · subst x
      simp [Finset.mem_symmDiff, (noHead s).2]
    · simp [Finset.mem_symmDiff, eq]
  have bothP (s : Finset V) : (lift s ∪ pair) ∆ {p} = lift s ∪ {q} := by
    ext x
    by_cases eq : x = p
    · subst x
      simp [pair, Finset.mem_symmDiff, (noHead s).1, order.ne]
    · simp [inPairAt, Finset.mem_symmDiff, eq, or_comm]
  have bothQ (s : Finset V) : (lift s ∪ pair) ∆ {q} = lift s ∪ {p} := by
    ext x
    by_cases eq : x = q
    · subst x
      simp [pair, Finset.mem_symmDiff, (noHead s).2, order.ne.symm]
    · simp [inPairAt, Finset.mem_symmDiff, eq, or_comm]
  have bothTail (s : Finset V) (i : V) :
      (lift s ∪ pair) ∆ {port i} = lift (s ∆ {i}) ∪ pair := by
    rw [toggle]
    ext x
    by_cases eq : x = port i
    · subst x
      simp [Finset.mem_symmDiff, headDisjoint]
    · simp [Finset.mem_symmDiff, eq]
  have rankP (s : Finset V) : ((lift s ∪ pair).filter (· < p)).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x member
    obtain ⟨present, earlier⟩ := Finset.mem_filter.mp member
    rcases Finset.mem_union.mp present with hs | hp
    · exact (order.trans (tail s x hs)).not_gt earlier
    · rcases (inPairAt x).mp hp with rfl | rfl
      · exact (lt_irrefl _) earlier
      · exact order.asymm earlier
  have rankQ (s : Finset V) : ((lift s ∪ pair).filter (· < q)).card = 1 := by
    have onlyP : (lift s ∪ pair).filter (· < q) = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, inPairAt, Finset.mem_singleton]
      constructor
      · rintro ⟨hs | rfl | rfl, earlier⟩
        · exact ((tail s x hs).not_gt earlier).elim
        · rfl
        · exact ((lt_irrefl _) earlier).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), order⟩
    rw [onlyP, Finset.card_singleton]
  have tailRank (s : Finset V) (i : V) :
      ((lift s ∪ pair).filter (· < port i)).card = (s.filter (· < i)).card + 2 := by
    have pairFilter : pair.filter (· < port i) = pair := by
      apply Finset.filter_eq_self.mpr
      intro x member
      rcases (inPairAt x).mp member with rfl | rfl
      · exact order.trans (before i)
      · exact before i
    rw [Finset.filter_union, pairFilter,
      Finset.card_union_of_disjoint ((pure s).mono_left (Finset.filter_subset _ _))]
    have rank : ((lift s).filter (· < port i)).card = (s.filter (· < i)).card := by
      change ((s.map port.toEmbedding).filter (· < port i)).card = _
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext j
      simp [port.lt_iff_lt]
    rw [rank]
    simp [pair, order.ne]
  intro a b
  let sign (i : V) := (-1 : K) ^ ((a ∆ b).filter (· < i)).card
  let f0 (s : Finset V) := table (lift s)
  let f2 (s : Finset V) := table (lift s ∪ pair)
  have h0 : CaiFuMatchgateIdentities f0 := by
    simpa only [Finset.union_empty] using
      (identity.restrict port ∅ (by simp) : CaiFuMatchgateIdentities
        (fun s => table (lift s ∪ ∅)))
  have h2 : CaiFuMatchgateIdentities f2 := identity.restrict port pair headDisjoint
  let mixed (f g : Finset V → K) :=
    ∑ i ∈ a ∆ b, sign i * f (a ∆ {i}) * g (b ∆ {i})
  have toMap (s : Finset V) : lift s = s.map port.toEmbedding := rfl
  have samePort (i : V) : port.toEmbedding i = port i := rfl
  have crossRankP : (((a ∆ b).map port.toEmbedding ∪ {p, q}).filter (· < p)).card = 0 :=
    rankP (a ∆ b)
  have crossRankQ : (((a ∆ b).map port.toEmbedding ∪ {p, q}).filter (· < q)).card = 1 :=
    rankQ (a ∆ b)
  have crossTailRank (i : V) :
      (((a ∆ b).map port.toEmbedding ∪ {p, q}).filter (· < port i)).card =
        ((a ∆ b).filter (· < i)).card + 2 :=
    tailRank (a ∆ b) i
  let boundary := table (lift a ∪ {p}) * table (lift b ∪ {q}) -
    table (lift a ∪ {q}) * table (lift b ∪ {p})
  have mixedOne : mixed f0 f2 + boundary = 0 := by
    have h := identity (lift a) (lift b ∪ pair)
    rw [mixedDifference, Finset.sum_union (pure (a ∆ b)), toMap (a ∆ b), Finset.sum_map] at h
    simp only [samePort, pair, crossTailRank, pow_add, show (-1 : K) ^ 2 = 1 by ring,
      mul_one, ← toggle, bothTail, Finset.sum_pair order.ne, crossRankP,
      crossRankQ, pow_zero, pow_one, one_mul, neg_one_mul, leftP, leftQ, bothP, bothQ] at h
    dsimp only [mixed, sign, f0, f2, boundary]
    linear_combination h
  have mixedTwo : mixed f2 f0 - boundary = 0 := by
    have swapped : (lift a ∪ pair) ∆ lift b = lift (a ∆ b) ∪ pair := by
      rw [symmDiff_comm, mixedDifference, symmDiff_comm b a]
    have h := identity (lift a ∪ pair) (lift b)
    rw [swapped, Finset.sum_union (pure (a ∆ b)), toMap (a ∆ b), Finset.sum_map] at h
    simp only [samePort, pair, crossTailRank, pow_add, show (-1 : K) ^ 2 = 1 by ring,
      mul_one, ← toggle, bothTail, Finset.sum_pair order.ne, crossRankP,
      crossRankQ, pow_zero, pow_one, one_mul, neg_one_mul, leftP, leftQ, bothP, bothQ] at h
    dsimp only [mixed, sign, f0, f2, boundary]
    linear_combination h
  change mixed (fun s => f0 s + t * f2 s) (fun s => f0 s + t * f2 s) = 0
  have expand : mixed (fun s => f0 s + t * f2 s) (fun s => f0 s + t * f2 s) =
      mixed f0 f0 + t * (mixed f0 f2 + mixed f2 f0) + t ^ 2 * mixed f2 f2 := by
    simp only [mixed, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have pureZero : mixed f0 f0 = 0 := h0 a b
  have pureTwo : mixed f2 f2 = 0 := h2 a b
  rw [expand, pureZero, pureTwo, show mixed f0 f2 + mixed f2 f0 = 0 by
    linear_combination mixedOne + mixedTwo]
  ring

end SymPlGH.Bridge
