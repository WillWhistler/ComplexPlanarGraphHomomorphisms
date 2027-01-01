module

public import PlanarHom.GraphComponentConnectivity

/-!
# Propagation of shores along a connected graph

Every label `j` carries a permutation `π j` of the two shores, such that its
nonzero entries go from a shore `s` to the shore `π j s`. A shore assignment
`τ` is consistent (`Consistent`) if every edge `(u, v, j)` has
`τ v = π j (τ u)`. On a connected graph a consistent assignment is determined
by its value at the vertex `0`, and it is computed by the component
algorithm on the double cover (`cover`): the vertex `(v, t)` is numbered
`2 v + t`, and every edge `(u, v, j)` gives the two edges
`(u, t) — (v, π j t)`. The assignment of root shore `s` reads, at `v`, whether
`2 v + 1` lies in the part of `s` (`shoreOf`); it equals every consistent
assignment with `τ 0 = s` (`shoreOf_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.GraphComponentCode

variable {b : ℕ} (π : Fin b → Equiv.Perm (Fin 2))

/-- The shore permutation of a label, on numerical labels. -/
def piN (j : ℕ) (s : Fin 2) : Fin 2 := if h : j < b then π ⟨j, h⟩ s else s

/-- Each shore permutation is injective. -/
theorem piN_injective (j : ℕ) : Function.Injective (piN π j) := by
  intro s t h
  unfold piN at h
  split_ifs at h with hj
  · exact (π ⟨j, hj⟩).injective h
  · exact h

/-- The two lifts of an edge to the double cover. -/
def coverEdge (e : ℕ × (ℕ × ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  [(2 * e.1, (2 * e.2.1 + (piN π e.2.2 0).val, 0)), (2 * e.1 + 1, (2 * e.2.1 + (piN π e.2.2 1).val, 0))]

/-- **The double cover.** -/
def cover (g : MixedCode) : MixedCode :=
  ⟨2 * g.vertices, g.edges.flatMap (coverEdge π), []⟩

/-- The part of the root shore `s` in the double cover. -/
def rootPart (g : MixedCode) (s : Fin 2) : List ℕ :=
  ((parts (cover π g)).find? (fun xs => xs.contains s.val)).getD []

/-- **The shore assignment of root shore `s`.** -/
def shoreOf (g : MixedCode) (s : Fin 2) (v : ℕ) : Fin 2 :=
  if (rootPart π g s).contains (2 * v + 1) then 1 else 0

/-- Every edge follows the shore permutation of its label. -/
def Consistent (τ : ℕ → Fin 2) (g : MixedCode) : Prop :=
  ∀ e ∈ g.edges, τ e.2.1 = piN π e.2.2 (τ e.1)

/-- The double cover of a valid graph is a valid graph over one label. -/
theorem cover_valid {g : MixedCode} {u : ℕ} {b' : ℕ} (hg : g.Valid b' u) : (cover π g).Valid 1 0 := by
  refine ⟨fun e he => ?_, fun _ h => by simp [cover] at h⟩
  obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp he
  obtain ⟨h1, h2, -⟩ := hg.1 e₀ he₀
  have hp0 := (piN π e₀.2.2 0).isLt
  have hp1 := (piN π e₀.2.2 1).isLt
  simp only [coverEdge, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> simp only [cover] <;> omega

/-- Along the double cover, consistent shores are kept. -/
theorem cover_reach_shore {τ : ℕ → Fin 2} {g : MixedCode} (hτ : Consistent π τ g) {x y : ℕ}
    (h : Reach (cover π g).edges x y) (hx : x % 2 = (τ (x / 2)).val) : y % 2 = (τ (y / 2)).val := by
  induction h with
  | refl => exact hx
  | @tail y z _ hadj ih =>
    obtain ⟨_, e', he', hyz⟩ := hadj
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp he'
    have hc := hτ e he
    have inj := piN_injective π e.2.2
    simp only [coverEdge, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have p0 := (piN π e.2.2 0).isLt
    have p1 := (piN π e.2.2 1).isLt
    have tu := (τ e.1).isLt
    rcases hmem with rfl | rfl <;> rcases hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only at h1 h2 <;> subst h1 h2
    all_goals first
      | (have q1 : (2 * e.1) / 2 = e.1 := by omega
         have q2 : (2 * e.2.1 + (piN π e.2.2 0).val) / 2 = e.2.1 := by omega
         rw [q1] at ih
         rw [q2, hc]
         have : (τ e.1).val = 0 := by omega
         have h0 : τ e.1 = 0 := Fin.ext this
         rw [h0]; omega)
      | (have q1 : (2 * e.1 + 1) / 2 = e.1 := by omega
         have q2 : (2 * e.2.1 + (piN π e.2.2 1).val) / 2 = e.2.1 := by omega
         rw [q1] at ih
         rw [q2, hc]
         have : (τ e.1).val = 1 := by omega
         have h0 : τ e.1 = 1 := Fin.ext this
         rw [h0]; omega)
      | (have q1 : (2 * e.1) / 2 = e.1 := by omega
         have q2 : (2 * e.2.1 + (piN π e.2.2 0).val) / 2 = e.2.1 := by omega
         rw [q2, hc] at ih
         rw [q1]
         have hh : piN π e.2.2 0 = piN π e.2.2 (τ e.1) := Fin.ext (by omega)
         rw [← inj hh]; omega)
      | (have q1 : (2 * e.1 + 1) / 2 = e.1 := by omega
         have q2 : (2 * e.2.1 + (piN π e.2.2 1).val) / 2 = e.2.1 := by omega
         rw [q2, hc] at ih
         rw [q1]
         have hh : piN π e.2.2 1 = piN π e.2.2 (τ e.1) := Fin.ext (by omega)
         rw [← inj hh]; omega)

/-- Paths lift to the double cover along a consistent assignment. -/
theorem reach_lift {τ : ℕ → Fin 2} {g : MixedCode} (hτ : Consistent π τ g) {u w : ℕ}
    (h : Reach g.edges u w) : Reach (cover π g).edges (2 * u + (τ u).val) (2 * w + (τ w).val) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w _ hadj ih =>
    refine ih.tail ?_
    obtain ⟨hne, e, he, hvw⟩ := hadj
    have hc := hτ e he
    have tv := (τ v).isLt
    have tw := (τ w).isLt
    refine ⟨by omega, ?_⟩
    rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      have tu := (τ e.1).isLt
      by_cases h0 : τ e.1 = 0
      · refine ⟨(2 * e.1, (2 * e.2.1 + (piN π e.2.2 0).val, 0)),
          List.mem_flatMap.mpr ⟨e, he, by simp [coverEdge]⟩, Or.inl ⟨?_, ?_⟩⟩
        · simp [h0]
        · simp only [hc, h0]
      · have h1 : τ e.1 = 1 := by omega
        refine ⟨(2 * e.1 + 1, (2 * e.2.1 + (piN π e.2.2 1).val, 0)),
          List.mem_flatMap.mpr ⟨e, he, by simp [coverEdge]⟩, Or.inl ⟨?_, ?_⟩⟩
        · simp [h1]
        · simp only [hc, h1]
    · subst h1 h2
      have tu := (τ e.1).isLt
      by_cases h0 : τ e.1 = 0
      · refine ⟨(2 * e.1, (2 * e.2.1 + (piN π e.2.2 0).val, 0)),
          List.mem_flatMap.mpr ⟨e, he, by simp [coverEdge]⟩, Or.inr ⟨?_, ?_⟩⟩
        · simp [h0]
        · simp only [hc, h0]
      · have h1 : τ e.1 = 1 := by omega
        refine ⟨(2 * e.1 + 1, (2 * e.2.1 + (piN π e.2.2 1).val, 0)),
          List.mem_flatMap.mpr ⟨e, he, by simp [coverEdge]⟩, Or.inr ⟨?_, ?_⟩⟩
        · simp [h1]
        · simp only [hc, h1]

/-- Membership in the root part is reachability in the double cover. -/
theorem mem_rootPart_iff {g : MixedCode} {u b' : ℕ} (hg : g.Valid b' u) (hn : 0 < g.vertices)
    (s : Fin 2) (y : ℕ) : y ∈ rootPart π g s ↔ Reach (cover π g).edges s.val y := by
  have hcv := cover_valid π hg
  have hs : s.val < (cover π g).vertices := by
    have := s.isLt; simp only [cover]; omega
  rw [← together_iff_reach (cover π g) hcv s.val y hs]
  obtain ⟨xs, hxs, hsx⟩ := vertex_mem_part (cover π g) s.val hs
  have hsome : ((parts (cover π g)).find? (fun xs => xs.contains s.val)).isSome :=
    List.find?_isSome.mpr ⟨xs, hxs, by simpa using hsx⟩
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp hsome
  have hysm : ys ∈ parts (cover π g) := List.mem_of_find?_eq_some hys
  have hsy : s.val ∈ ys := by simpa using List.find?_some hys
  have hroot : rootPart π g s = ys := by unfold rootPart; rw [hys]; rfl
  rw [hroot]
  constructor
  · intro hy; exact ⟨ys, hysm, hsy, hy⟩
  · rintro ⟨zs, hzs, hsz, hyz⟩
    rw [part_eq_of_common (cover π g) ys zs hysm hzs s.val hsy hsz]
    exact hyz

/-- **A consistent assignment on a connected graph is the propagated one.** -/
theorem shoreOf_eq {τ : ℕ → Fin 2} {g : MixedCode} {u b' : ℕ} (hg : g.Valid b' u) (hn : 0 < g.vertices)
    (conn : ∀ v < g.vertices, Reach g.edges 0 v) (hτ : Consistent π τ g) {v : ℕ} (hv : v < g.vertices) :
    shoreOf π g (τ 0) v = τ v := by
  have lift := reach_lift π hτ (conn v hv)
  simp only [Nat.mul_zero, Nat.zero_add] at lift
  unfold shoreOf
  have tv := (τ v).isLt
  by_cases h1 : τ v = 1
  · rw [h1] at lift
    have : (rootPart π g (τ 0)).contains (2 * v + 1) = true := by
      simpa using (mem_rootPart_iff π hg hn (τ 0) _).mpr lift
    rw [this, h1]; rfl
  · have h0 : τ v = 0 := by
      apply Fin.ext; have := Fin.val_ne_of_ne h1; simp at this ⊢; omega
    have hnot : (rootPart π g (τ 0)).contains (2 * v + 1) = false := by
      by_contra hc
      simp only [Bool.not_eq_false, List.contains_iff_mem] at hc
      have hr := (mem_rootPart_iff π hg hn (τ 0) _).mp (by simpa using hc)
      have := cover_reach_shore π hτ hr (by
        have h := (τ 0).isLt
        have q : (τ 0).val / 2 = 0 := by omega
        rw [q]; omega)
      have q : (2 * v + 1) / 2 = v := by omega
      rw [q, h0] at this
      omega
    rw [hnot, h0]; rfl

end SymPlGH.Hardness.Sorted.ShoreRewrite
