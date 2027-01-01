module

public import SymPlGH.Even.Direct.LiveDegreeTwo

/-!
# The vertices of a live map

Lemma 14.23 (one root tree, a COPY node, at every core vertex). The
vertex of a dart is the least dart of its rotation orbit (`LiveMap.vertex`). On a live map whose rotation
maps its darts injectively into themselves every orbit is a cycle of length at most the number of
darts, so the vertex is the least dart reachable by any power of the rotation, it is reached, and it
is the same for a dart and its rotation successor.

* `foldl_min_mem`, `foldl_min_le`.
* `LiveMap.Coloured.iterate_lt`, `LiveMap.Coloured.exists_period`, `LiveMap.Coloured.mem_orbit`.
* `LiveMap.Coloured.vertex_le`, `LiveMap.Coloured.vertex_reached`, `LiveMap.Coloured.vertex_rot`,
  `LiveMap.Coloured.vertex_iterate`, `LiveMap.Coloured.vertex_lt`, `LiveMap.Coloured.vertex_vertex`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- Folding `min` from `a` gives `a` or a member of the list. -/
theorem foldl_min_mem : ∀ (L : List ℕ) (a : ℕ), L.foldl min a = a ∨ L.foldl min a ∈ L
  | [], a => Or.inl rfl
  | b :: L, a => by
      simp only [List.foldl_cons]
      rcases foldl_min_mem L (min a b) with h | h
      · rw [h]
        rcases min_choice a b with e | e
        · exact Or.inl e
        · exact Or.inr (by rw [e]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Folding `min` from `a` gives a value at most `a` and every member. -/
theorem foldl_min_le : ∀ (L : List ℕ) (a : ℕ), L.foldl min a ≤ a ∧ ∀ y ∈ L, L.foldl min a ≤ y
  | [], a => ⟨le_refl a,fun _ h => absurd h List.not_mem_nil⟩
  | b :: L, a => by
      simp only [List.foldl_cons]
      obtain ⟨h₁,h₂⟩ := foldl_min_le L (min a b)
      refine ⟨le_trans h₁ (min_le_left a b),fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans h₁ (min_le_right _ _)
      · exact h₂ y hy

namespace LiveMap

variable {M : LiveMap}

/-- In a coloured map iterating the rotation stays among the darts. -/
theorem Coloured.iterate_lt (h : M.Coloured) (i : ℕ) (hi : i < M.count) : ∀ k, M.rot^[k] i < M.count
  | 0 => hi
  | k + 1 => by rw [Function.iterate_succ_apply']; exact h.rotLt _ (Coloured.iterate_lt h i hi k)

/-- Every rotation orbit is a cycle of length at most the number of darts. -/
theorem Coloured.exists_period (h : M.Coloured) (i : ℕ) (hi : i < M.count) :
    ∃ p, 0 < p ∧ p ≤ M.count ∧ M.rot^[p] i = i := by
  have maps : ∀ k ∈ Finset.range (M.count + 1), M.rot^[k] i ∈ Finset.range M.count := fun k _ =>
    Finset.mem_range.mpr (h.iterate_lt i hi k)
  obtain ⟨a,ha,b,hb,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  simp only [Finset.mem_range] at ha hb
  have cancel : ∀ (a b : ℕ), a < b → M.rot^[a] i = M.rot^[b] i → M.rot^[b - a] i = i := by
    intro a b lt
    induction a generalizing b with
    | zero => intro e; simpa using e.symm
    | succ a ih =>
        intro e
        obtain ⟨c,rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1,by omega⟩
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
        have := h.rotInj _ (h.iterate_lt i hi a) _ (h.iterate_lt i hi c) e
        have := ih c (by omega) this
        rwa [show c + 1 - (a + 1) = c - a by omega]
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact ⟨b - a,by omega,by omega,cancel a b lt eq⟩
  · exact ⟨a - b,by omega,by omega,cancel b a lt eq.symm⟩

/-- Every power of the rotation is reached by one of the first `count + 1` powers. -/
theorem Coloured.mem_orbit (h : M.Coloured) (i : ℕ) (hi : i < M.count) (n : ℕ) :
    M.rot^[n] i ∈ (List.range (M.count + 1)).map fun k => M.rot^[k] i := by
  obtain ⟨p,pp,pc,per⟩ := h.exists_period i hi
  have mod : M.rot^[n] i = M.rot^[n % p] i := by
    conv_lhs => rw [← Nat.mod_add_div n p,Function.iterate_add_apply]
    congr 1
    induction n / p with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,Function.iterate_add_apply,per,ih]
  rw [mod]
  exact List.mem_map.mpr ⟨n % p,List.mem_range.mpr (by have := Nat.mod_lt n pp; omega),rfl⟩

/-- The vertex of a dart is at most every iterate of the rotation. -/
theorem Coloured.vertex_le (h : M.Coloured) (i : ℕ) (hi : i < M.count) (n : ℕ) : M.vertex i ≤ M.rot^[n] i :=
  (foldl_min_le _ i).2 _ (h.mem_orbit i hi n)

/-- The vertex of a dart is reached by iterating the rotation. -/
theorem Coloured.vertex_reached (_h : M.Coloured) (i : ℕ) : ∃ n, M.rot^[n] i = M.vertex i := by
  rcases foldl_min_mem ((List.range (M.count + 1)).map fun k => M.rot^[k] i) i with e | e
  · exact ⟨0,e.symm⟩
  · obtain ⟨k,-,hk⟩ := List.mem_map.mp e
    exact ⟨k,hk⟩

/-- Two darts with the same rotation orbit have the same vertex. -/
theorem Coloured.vertex_iterate (h : M.Coloured) (i : ℕ) (hi : i < M.count) (n : ℕ) :
    M.vertex (M.rot^[n] i) = M.vertex i := by
  have hn := h.iterate_lt i hi n
  obtain ⟨p,pp,pc,per⟩ := h.exists_period i hi
  -- `i` is reached from `rot^[n] i`
  have back : M.rot^[p * n - n] (M.rot^[n] i) = i := by
    rw [← Function.iterate_add_apply,show p * n - n + n = p * n by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have : n ≤ p * n := Nat.le_mul_of_pos_left n pp
        omega]
    induction n with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,Function.iterate_add_apply,per]; exact ih (h.iterate_lt i hi q)
  apply le_antisymm
  · obtain ⟨k,hk⟩ := h.vertex_reached i
    have e : M.vertex i = M.rot^[k + (p * n - n)] (M.rot^[n] i) := by
      rw [Function.iterate_add_apply,back,hk]
    rw [e]
    exact h.vertex_le _ hn _
  · obtain ⟨k,hk⟩ := h.vertex_reached (M.rot^[n] i)
    rw [← hk,← Function.iterate_add_apply]
    exact h.vertex_le i hi _

/-- A dart and its rotation have the same vertex. -/
theorem Coloured.vertex_rot (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.vertex (M.rot i) = M.vertex i :=
  h.vertex_iterate i hi 1

/-- The vertex of a dart is a dart. -/
theorem Coloured.vertex_lt (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.vertex i < M.count := by
  obtain ⟨k,hk⟩ := h.vertex_reached i
  rw [← hk]; exact h.iterate_lt i hi k

/-- The vertex of a vertex is itself. -/
theorem Coloured.vertex_vertex (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.vertex (M.vertex i) = M.vertex i := by
  obtain ⟨k,hk⟩ := h.vertex_reached i
  rw [← hk,h.vertex_iterate i hi k]
  exact hk.symm

/-- The vertex of a dart is a vertex representative. -/
theorem Coloured.vertex_mem_reps (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.vertex i ∈ M.vertexReps := by
  simp only [vertexReps,darts,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨h.vertex_lt i hi,h.vertex_vertex i hi⟩

/-- Two darts at one vertex of degree two: the black darts at the vertex of `dz` are `dz` alone. -/
theorem Coloured.blackAt_degreeTwo (h : M.Coloured) (dz : ℕ) (hz : dz < M.count) (rr : M.rot (M.rot dz) = dz)
    (black : M.black dz = true) (j : ℕ) (hj : j < M.count) (vj : M.vertex j = M.vertex dz) (bj : M.black j = true) :
    j = dz := by
  -- the orbit of `dz` is `{dz, rot dz}`; `j` lies on it
  obtain ⟨k,hk⟩ := h.vertex_reached j
  obtain ⟨l,hl⟩ := h.vertex_reached dz
  obtain ⟨p,pp,pc,per⟩ := h.exists_period j hj
  have two : ∀ n, M.rot^[n] dz = dz ∨ M.rot^[n] dz = M.rot dz := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with e | e <;> rw [e]
        · exact Or.inr rfl
        · exact Or.inl rr
  -- `j = rot^[m] dz` for some `m`
  have jReach : ∃ m, M.rot^[m] dz = j := by
    refine ⟨(p * (k + 1) - k) + l,?_⟩
    rw [Function.iterate_add_apply,hl,← vj,← hk,← Function.iterate_add_apply]
    have : p * (k + 1) - k + k = p * (k + 1) := by
      have : k ≤ p * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ pp)
      omega
    rw [this]
    clear hk vj
    induction k + 1 with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,Function.iterate_add_apply,per,ih]
  obtain ⟨m,hm⟩ := jReach
  rcases two m with e | e
  · rw [← hm,e]
  · rw [← hm,e] at bj
    rw [h.black_rot dz hz,black] at bj
    cases bj

end LiveMap

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

/-- A duplicate-free list is a sublist of its distinct elements followed by the others. -/
theorem perm_split (l sub : List ℕ) (ndl : l.Nodup) (nds : sub.Nodup) (h : ∀ x ∈ sub, x ∈ l) :
    l.Perm (sub ++ l.filter fun x => decide (x ∉ sub)) := by
  refine (List.perm_ext_iff_of_nodup ndl (List.nodup_append.mpr ⟨nds,ndl.filter _,?_⟩)).mpr fun x => ?_
  · intro a ha b hb e
    subst e
    simp only [List.mem_filter,decide_eq_true_eq] at hb
    exact hb.2 ha
  · simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · intro hx
      by_cases hs : x ∈ sub
      · exact Or.inl hs
      · exact Or.inr ⟨hx,hs⟩
    · rintro (hs | ⟨hx,_⟩)
      · exact h x hs
      · exact hx

/-- The black darts have no repeats. -/
theorem LiveMap.blackDarts_nodup (M : LiveMap) : M.blackDarts.Nodup :=
  (List.nodup_range).filter _

/-- The vertex representatives have no repeats. -/
theorem LiveMap.vertexReps_nodup (M : LiveMap) : M.vertexReps.Nodup :=
  (List.nodup_range).filter _

/-- A number is a black dart exactly when it is a dart and black. -/
theorem LiveMap.mem_blackDarts (M : LiveMap) (i : ℕ) : i ∈ M.blackDarts ↔ i < M.count ∧ M.black i = true := by
  simp [LiveMap.blackDarts,LiveMap.darts]

end SymPlGH.Record.Direct
