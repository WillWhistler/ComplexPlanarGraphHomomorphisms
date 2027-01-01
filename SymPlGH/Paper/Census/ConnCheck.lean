module

public import SymPlGH.Paper.Census.OperationsBasic

/-!
# Connectivity of a graph code, checked

The vertices reached from `0` grow by the other ends of the edge occurrences at reached
vertices (`reachStep`); after as many rounds as there are vertices, the code is connected when
every vertex is reached (`connCheck`, `connected_of_connCheck`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- One round: the reached vertices and the other ends of the edge occurrences at them. -/
def reachStep (g : GraphCode) (R : List ℕ) : List ℕ :=
  R ++ g.edges.flatMap fun p => (if p.1 ∈ R then [p.2] else []) ++ (if p.2 ∈ R then [p.1] else [])

/-- The vertices reached from `0` after `k` rounds. -/
def reached (g : GraphCode) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => reachStep g (reached g k)

/-- **The connectivity check.** -/
def connCheck (g : GraphCode) : Bool :=
  decide (0 < g.vertices) && (List.range g.vertices).all fun v => decide (v ∈ reached g g.vertices)

theorem reached_spec (g : GraphCode) (hg : g.Valid) (h0 : 0 < g.vertices) :
    ∀ k, ∀ v ∈ reached g k, ∃ hv : v < g.vertices,
      Relation.ReflTransGen (g.toGraph hg).EdgeStep ⟨0, h0⟩ ⟨v, hv⟩ := by
  have hval := (valid_iff_mem g).mp hg
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [reached, List.mem_singleton] at hv
    subst hv
    exact ⟨h0, .refl⟩
  | succ k ih =>
    intro v hv
    simp only [reached, reachStep, List.mem_append, List.mem_flatMap] at hv
    rcases hv with hv | ⟨p, hp, hv⟩
    · exact ih v hv
    · rcases hv with hv | hv
      · by_cases h1 : p.1 ∈ reached g k
        · simp only [h1, ite_true, List.mem_singleton] at hv
          subst hv
          obtain ⟨h1v, hr⟩ := ih p.1 h1
          refine ⟨(hval p hp).2, hr.tail ?_⟩
          exact (toGraph_edgeStep_iff g hg _ _).mpr ⟨p, hp, .inl ⟨rfl, rfl⟩⟩
        · simp [h1] at hv
      · by_cases h2 : p.2 ∈ reached g k
        · simp only [h2, ite_true, List.mem_singleton] at hv
          subst hv
          obtain ⟨h2v, hr⟩ := ih p.2 h2
          refine ⟨(hval p hp).1, hr.tail ?_⟩
          exact (toGraph_edgeStep_iff g hg _ _).mpr ⟨p, hp, .inr ⟨rfl, rfl⟩⟩
        · simp [h2] at hv

/-- **The check is sound.** -/
theorem connected_of_connCheck (g : GraphCode) (hg : g.Valid) (h : connCheck g = true) :
    Connected g := by
  unfold connCheck at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  have hsymm : ∀ {a b : Fin g.vertices}, (g.toGraph hg).EdgeStep a b →
      (g.toGraph hg).EdgeStep b a := by
    intro a b hab
    obtain ⟨e, he⟩ := hab
    exact ⟨e, he.symm⟩
  have hrev : ∀ {a b : Fin g.vertices}, Relation.ReflTransGen (g.toGraph hg).EdgeStep a b →
      Relation.ReflTransGen (g.toGraph hg).EdgeStep b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsymm hbc)).trans ih
  have hr : ∀ v : Fin g.vertices, Relation.ReflTransGen (g.toGraph hg).EdgeStep ⟨0, h0⟩ v := by
    intro v
    have hv := hall v.val (List.mem_range.mpr v.2)
    rw [decide_eq_true_eq] at hv
    obtain ⟨_, hr⟩ := reached_spec g hg h0 _ v.val hv
    exact hr
  refine ⟨hg, ⟨⟨0, h0⟩⟩, fun u v => ?_⟩
  exact (hrev (hr u)).trans (hr v)

end SymPlGH.Paper.Census
