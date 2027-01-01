module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten
public import SymPlGH.Even.Direct.LiveVertex
public import SymPlGH.Even.Direct.Degree.DegreeTwoState

/-!
# The corner nodes of a written state

Section 14 (the corners of the live map and of the fringe leaves) and Section 14. In
a written state the node with a corner label whose leg port is the leg name of a dart `i` of the live map is the corner
of `i`, and `i` is black (`WrittenData.cornerNodes`). For a white dart the leg name names no ribbon (the hypothesis
`white`, kept along the replay). For a black dart the leg ribbon has exactly two ports (`Macro.WellFormed.twice`): the
corner of `i`, and the end of the stem of `i`, a strip or the COPY node of its vertex; a third corner on it is
impossible.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Three distinct entries of a list containing `b` give `b` at least three times in the flattened list. -/
theorem three_le_count_flatMap {α β : Type} [DecidableEq α] [DecidableEq β] (L : List α) (f : α → List β) (b : β)
    {x y z : α} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (bx : b ∈ f x) (bY : b ∈ f y) (bz : b ∈ f z) : 3 ≤ (L.flatMap f).count b := by
  rw [List.count_flatMap]
  set g : α → ℕ := fun a => (f a).count b with hg
  change 3 ≤ (L.map g).sum
  have gx : 1 ≤ g x := List.count_pos_iff.mpr bx
  have gy : 1 ≤ g y := List.count_pos_iff.mpr bY
  have gz : 1 ≤ g z := List.count_pos_iff.mpr bz
  have e1 : (L.map g).sum = ∑ a ∈ L.toFinset, L.count a • g a := Finset.sum_list_map_count L g
  have e2 : ∑ a ∈ L.toFinset, g a ≤ ∑ a ∈ L.toFinset, L.count a • g a := by
    refine Finset.sum_le_sum fun a ha => ?_
    have : 1 ≤ L.count a := List.count_pos_iff.mpr (List.mem_toFinset.mp ha)
    rw [smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ this
  have hsub : ({x, y, z} : Finset α) ⊆ L.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
  have e3 : ∑ a ∈ ({x, y, z} : Finset α), g a ≤ ∑ a ∈ L.toFinset, g a :=
    Finset.sum_le_sum_of_subset hsub
  have e4 : ∑ a ∈ ({x, y, z} : Finset α), g a = g x + g y + g z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  rw [e1]
  omega

/-- The end of a nonempty chain is a port of one of its strips. -/
theorem exists_linkEnd_port (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), links ≠ [] →
    ∃ u ∈ linkNodes label prev links, u.1 = .inl label ∧ linkEnd prev links ∈ u.2.map Prod.fst
  | _, [], h => absurd rfl h
  | prev, (y₁, y₂, next, fromRoot) :: rest, _ => by
    by_cases hr : rest = []
    · subst hr
      refine ⟨if fromRoot then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev,
        List.mem_cons_self, ?_, ?_⟩
      · split <;> rfl
      · simp only [linkEnd]
        split <;> simp [stripNode]
    · obtain ⟨u, hu, hl, hp⟩ := exists_linkEnd_port label next rest hr
      exact ⟨u, List.mem_cons_of_mem _ hu, hl, by simpa [linkEnd] using hp⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner nodes of a written state** (Section 14): a node with a corner label whose first port is the leg name of
a dart of the live map is the corner of that dart, and the dart is black. -/
theorem WrittenData.cornerNodes {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ m.ribbonNames) :
    ∀ i < M.count, ∀ v ∈ m.2.2, (∃ b, v.1 = .inl (T.L.corner b)) →
      v.2.head?.map Prod.fst = some (legName (M.name i)) → M.black i = true ∧ v = M.cornerOf T.L hostIn i := by
  intro i hi v hv ⟨b, hb⟩ hhead
  have hport : legName (M.name i) ∈ v.2.map Prod.fst := by
    cases hv2 : v.2 with
    | nil => rw [hv2] at hhead; simp at hhead
    | cons p ps =>
      rw [hv2] at hhead
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
      simp [← hhead]
  have hname : legName (M.name i) ∈ m.ribbonNames := by
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hport
    have := W.wf.ports v hv p hp
    rw [hpe] at this
    exact this
  cases hbl : M.black i with
  | false => exact absurd hname (white i hi hbl)
  | true =>
    refine ⟨rfl, ?_⟩
    by_contra hne
    have iB : i ∈ M.blackDarts := (M.mem_blackDarts i).mpr ⟨hi, hbl⟩
    have inNodes : ∀ u, u ∈ M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
        physical ++ old → u ∈ m.2.2 := fun u hu => W.nodes.symm.subset hu
    -- the corner of `i`
    have hc : M.cornerOf T.L hostIn i ∈ m.2.2 :=
      inNodes _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem iB)))))
    have hcport : legName (M.name i) ∈ (M.cornerOf T.L hostIn i).2.map Prod.fst := by
      simp [LiveMap.cornerOf, cornerNode]
    have hclab : ∃ b', (M.cornerOf T.L hostIn i).1 = .inl (T.L.corner b') := ⟨M.shore i, rfl⟩
    -- a node at the end of the stem of `i`, labelled by a strip or COPY
    obtain ⟨u, hu, hulab, huport⟩ : ∃ u ∈ m.2.2, (u.1 = .inl (T.strip (M.shore i)) ∨ u.1 = .inl T.L.copy) ∧
        legName (M.name i) ∈ u.2.map Prod.fst := by
      by_cases hs : stem i = []
      · have hroot : root i = legName (M.name i) := by
          have := W.ends i iB
          rw [hs] at this
          exact this
        have Vrep : M.vertex i ∈ M.vertexReps := W.coloured.vertex_mem_reps i hi
        have hmem : root i ∈ legs (M.vertex i) := by
          refine (W.copyLegs _ Vrep).symm.subset (List.mem_map_of_mem ?_)
          exact List.mem_filter.mpr ⟨iB, by simp⟩
        refine ⟨copyNode T.L (legs (M.vertex i)), inNodes _ ?_, Or.inr rfl, ?_⟩
        · simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem Vrep))))
        · rw [← hroot]
          simp [copyNode, hmem]
      · obtain ⟨u, hu, hl, hp⟩ := exists_linkEnd_port (T.strip (M.shore i)) (root i) (stem i) hs
        refine ⟨u, inNodes _ ?_, Or.inl hl, by rw [← W.ends i iB]; exact hp⟩
        simp only [List.mem_append]
        refine Or.inl (Or.inr (W.phys.symm.subset (List.mem_flatMap.mpr ⟨i, iB, List.mem_append_left _ hu⟩)))
    -- three distinct nodes on the leg ribbon
    have labNe : ∀ (w : MacroVertex), (∃ b', w.1 = .inl (T.L.corner b')) → w ≠ u := by
      rintro w ⟨b', hw⟩ rfl
      have hcop := T.distinct
      have hstr := T.stripDistinct.2 (M.shore i)
      rcases hulab with h | h <;> rw [h] at hw <;> simp only [Sum.inl.injEq] at hw <;>
        cases b' <;> simp only [PhysicalLabels.corner] at hw <;> simp_all
      · exact hcop.copyP hw
      · exact hcop.copyQ hw
    have three := three_le_count_flatMap m.2.2 (fun v => v.2.map Prod.fst) (legName (M.name i)) hv hc hu hne
      (labNe v ⟨b, hb⟩) (labNe _ hclab) hport hcport huport
    have two := W.wf.twice _ hname
    omega

/-- **The corner nodes of a written state** in the form of a `Shape` (Section 14): with the coloured live map, its
coherent shores, no host passage among the physical nodes and the leg names of the white darts naming no ribbon. -/
theorem Shape.cornerNodes {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ m.1.ribbonNames) :
    ∀ i < M.count, ∀ v ∈ m.1.2.2, (∃ b, v.1 = .inl (T.L.corner b)) →
      v.2.head?.map Prod.fst = some (legName (M.name i)) → M.black i = true ∧ v = M.cornerOf T.L hostIn i := by
  obtain ⟨root, stem, fringe, W⟩ := shape.writtenData col sh noPass
  exact W.cornerNodes T white

end SymPlGH.Record.Direct
