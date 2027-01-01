module

public import SymPlGH.Paper.Walk.Pairs

/-!
# The walk on the plane map: four edges at every new column vertex, and the chains

The consequences for the new column vertices in the walk lemma, after any
number of moves of the walk, in particular for the threaded gadget at the
end (the last inserted equality joins two rows and does not change the
column vertices):

* `walk_four_edges`: every new column vertex has exactly four solid darts,
  in two pairs of an edge and a conjugate edge;
* `walk_chains`: for the step with the darts `t, A, A', f` at its new column
  vertex there is a chain of at most three new column vertices
  (`Link`), from the pair `(t, A)` (the edges to `a_{n-1}`, `r_{n-1}`) to
  the pair `(A', f)` (the edges to `r_n`, `a_n`), in which consecutive
  vertices share the rows of a pair (`SameRows`), and each shared pair goes
  to the rows of the edges `A`, `A'` of a step made at a pair, that is, to
  `r_{s-1}`, `r_s`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted

variable {D₀ : Type} [DecidableEq D₀]

section Fixed

variable {s : State D₀} {vc : s.D → ℕ} {R : List s.D}

theorem link_of_cur (hvc : ∀ a b, s.T.left.SameCycle a b ↔ vc a = vc b) {c : Cst s.D}
    {p q : s.D × s.D} {u12 u34 : Bool} (C : ECur s vc R c p q u12 u34) : Link s c.j p q :=
  ⟨fun z => by rw [hvc]; exact C.K z, C.nd, C.sp.1, C.sp.2⟩

/-- The new column vertex of a step at a pair keeps its two original pairs,
and is a link also for the pairs `(f, t)` and `(A, A')`. -/
theorem link_frozen (hvc : ∀ a b, s.T.left.SameCycle a b ↔ vc a = vc b) {c : Cst s.D}
    (F : EFix s vc c) (hz : c.fz = true) {p q : s.D × s.D} {u12 u34 : Bool}
    (C : ECur s vc R c p q u12 u34) : Link s c.j (c.f, c.t) (c.A, c.A') := by
  obtain ⟨h1, h2⟩ := C.F hz
  obtain ⟨-, hp⟩ := C.P0 h1
  obtain ⟨-, hq⟩ := C.Q0 h2
  subst hp hq
  have hnd := C.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd
  refine ⟨fun z => ?_, ?_, ?_, ?_⟩
  · rw [hvc, C.K z]; simp only; tauto
  · have := C.nd
    exact (List.perm_append_singleton c.f [c.t, c.A, c.A']).nodup_iff.mp this
  · exact Ne.symm (F.sgtf hz)
  · rw [F.sgA, F.sgA']
    intro e
    exact F.sgtf hz (by simpa using e)

theorem link_swap {V : s.D} {x y : s.D × s.D} (L : Link s V x y) : Link s V y x := by
  obtain ⟨h1, h2, h3, h4⟩ := L
  refine ⟨fun z => (h1 z).trans (by tauto), ?_, h4, h3⟩
  exact (List.perm_append_comm (l₁ := [x.1, x.2]) (l₂ := [y.1, y.2])).nodup_iff.mp h2

theorem sameRows_refl (s : State D₀) (a : s.D × s.D) : SameRows s a a :=
  .inl ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.SameCycle.refl _ _⟩

theorem sameRows_AB (hvc : ∀ a b, s.T.left.SameCycle a b ↔ vc a = vc b) {c : Cst s.D}
    (F : EFix s vc c) : SameRows s (c.A, c.A') (c.B', c.B) :=
  .inr ⟨(hvc _ _).mpr F.rowA, (hvc _ _).mpr F.row_a'⟩

theorem sameRows_BA (hvc : ∀ a b, s.T.left.SameCycle a b ↔ vc a = vc b) {c : Cst s.D}
    (F : EFix s vc c) : SameRows s (c.B', c.B) (c.A, c.A') :=
  .inr ⟨(hvc _ _).mpr F.row_a'.symm, (hvc _ _).mpr F.rowA.symm⟩

end Fixed

variable (G : Gadget)

/-- **Every new column vertex has four edges**, in two pairs of an edge and a
conjugate edge. -/
theorem walk_four_edges {n : ℕ} {s : State G.D} (hs : walk G n = s) {c : Cst s.D} (hc : c ∈ s.cst) :
    ∃ x y, Link s c.j x y := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  obtain ⟨p, q, u12, u34, C⟩ := E.cur c hc
  exact ⟨p, q, link_of_cur I.W.parts.hvc C⟩

/-- **The chains** between the two pairs of the new column vertex of a step. -/
theorem walk_chains {n : ℕ} {s : State G.D} (hs : walk G n = s) {c : Cst s.D} (hc : c ∈ s.cst) :
    ∃ links : List (s.D × (s.D × s.D) × (s.D × s.D)), links.length ≤ 3 ∧
      (∀ L ∈ links, Link s L.1 L.2.1 L.2.2) ∧
      (∃ V y, links.head? = some (V, (c.t, c.A), y)) ∧
      (∃ V x, links.getLast? = some (V, x, (c.A', c.f))) ∧
      links.IsChain (fun L L' => SameRows s L.2.2 L'.2.1 ∧
        ∃ c' ∈ s.cst, c'.fz = true ∧ SameRows s L.2.2 (c'.A, c'.A')) := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  generalize walk G n = s at *
  have hvc := I.W.parts.hvc
  obtain ⟨p, q, u12, u34, C⟩ := E.cur c hc
  have Lc := link_of_cur hvc C
  cases u12 <;> cases u34
  · obtain ⟨-, hp⟩ := C.P0 rfl
    obtain ⟨-, hq⟩ := C.Q0 rfl
    refine ⟨[(c.j, p, q)], by simp, by simpa using Lc, ⟨c.j, q, by rw [hp]; rfl⟩,
      ⟨c.j, p, by rw [hq]; rfl⟩, List.isChain_singleton _⟩
  · obtain ⟨-, hp⟩ := C.P0 rfl
    obtain ⟨-, -, c2, hc2, hz2, hf2, ht2, hq⟩ := C.Q1 rfl
    obtain ⟨p2, q2, v1, v2, C2⟩ := E.cur c2 hc2
    have F2 := E.fix c2 hc2
    refine ⟨[(c.j, p, q), (c2.j, (c2.A, c2.A'), (c2.f, c2.t))], by simp, ?_, ⟨c.j, q, by rw [hp]; rfl⟩,
      ⟨c2.j, (c2.A, c2.A'), by rw [hf2, ht2]; rfl⟩, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact Lc
      · exact link_swap (link_frozen hvc F2 hz2 C2)
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      rw [hq]
      exact ⟨sameRows_BA hvc F2, c2, hc2, hz2, sameRows_BA hvc F2⟩
  · obtain ⟨-, -, c1, hc1, hz1, hf1, ht1, hp⟩ := C.P1 rfl
    obtain ⟨-, hq⟩ := C.Q0 rfl
    obtain ⟨p1, q1, v1, v2, C1⟩ := E.cur c1 hc1
    have F1 := E.fix c1 hc1
    refine ⟨[(c1.j, (c1.f, c1.t), (c1.A, c1.A')), (c.j, p, q)], by simp, ?_,
      ⟨c1.j, (c1.A, c1.A'), by rw [hf1, ht1]; rfl⟩, ⟨c.j, p, by rw [hq]; rfl⟩, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact link_frozen hvc F1 hz1 C1
      · exact Lc
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      rw [hp]
      exact ⟨sameRows_AB hvc F1, c1, hc1, hz1, sameRows_refl s _⟩
  · obtain ⟨-, -, c1, hc1, hz1, hf1, ht1, hp⟩ := C.P1 rfl
    obtain ⟨-, -, c2, hc2, hz2, hf2, ht2, hq⟩ := C.Q1 rfl
    obtain ⟨p1, q1, v1, v2, C1⟩ := E.cur c1 hc1
    obtain ⟨p2, q2, w1, w2, C2⟩ := E.cur c2 hc2
    have F1 := E.fix c1 hc1
    have F2 := E.fix c2 hc2
    refine ⟨[(c1.j, (c1.f, c1.t), (c1.A, c1.A')), (c.j, p, q), (c2.j, (c2.A, c2.A'), (c2.f, c2.t))],
      by simp, ?_, ⟨c1.j, (c1.A, c1.A'), by rw [hf1, ht1]; rfl⟩,
      ⟨c2.j, (c2.A, c2.A'), by rw [hf2, ht2]; rfl⟩, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl
      · exact link_frozen hvc F1 hz1 C1
      · exact Lc
      · exact link_swap (link_frozen hvc F2 hz2 C2)
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      rw [hp, hq]
      exact ⟨⟨sameRows_AB hvc F1, c1, hc1, hz1, sameRows_refl s _⟩,
        sameRows_BA hvc F2, c2, hc2, hz2, sameRows_BA hvc F2⟩

end SymPlGH.Paper.Walk
