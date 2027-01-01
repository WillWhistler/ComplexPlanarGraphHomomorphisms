module

public import SymPlGH.Statement.PlanarCountingCore

/-!
# Shore assignments on connected multigraphs

A proper Boolean shore assignment gives opposite values to the endpoints
of every edge occurrence. On a connected nonempty multigraph, any two
proper assignments agree everywhere or differ everywhere. Loops make
the proper-side predicate false.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- Two vertices are joined by an edge, in either direction. -/
def MultiGraph.EdgeStep {V E : Type} (G : MultiGraph V E)
    (u v : V) : Prop :=
  ∃ edge : E,
    (G.src edge = u ∧ G.dst edge = v) ∨
      (G.src edge = v ∧ G.dst edge = u)

/-- Every two vertices are joined by a path of edges. -/
def MultiGraph.Preconnected {V E : Type} (G : MultiGraph V E) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.EdgeStep u v

/-- A shore assignment in which every edge joins different shores. -/
def MultiGraph.ProperSide {V E : Type}
    (G : MultiGraph V E) (side : V → Bool) : Prop :=
  ∀ edge : E, side (G.src edge) ≠ side (G.dst edge)

/-- Two proper side assignments agree at one end of an edge exactly when they agree at the other. -/
theorem MultiGraph.ProperSide.agreement_iff_at_edge
    {V E : Type} {G : MultiGraph V E}
    {first second : V → Bool}
    (hfirst : G.ProperSide first)
    (hsecond : G.ProperSide second) (edge : E) :
    (first (G.src edge) = second (G.src edge)) ↔
      (first (G.dst edge) = second (G.dst edge)) := by
  have hf := hfirst edge
  have hs := hsecond edge
  cases hfs : first (G.src edge) <;>
    cases hfd : first (G.dst edge) <;>
    cases hss : second (G.src edge) <;>
    cases hsd : second (G.dst edge) <;>
    simp_all

/-- Two proper side assignments agree at adjacent vertices together. -/
theorem MultiGraph.ProperSide.agreement_iff_of_step
    {V E : Type} {G : MultiGraph V E}
    {first second : V → Bool}
    (hfirst : G.ProperSide first)
    (hsecond : G.ProperSide second)
    {u v : V} (hstep : G.EdgeStep u v) :
    (first u = second u) ↔ (first v = second v) := by
  obtain ⟨edge, hforward | hback⟩ := hstep
  · rcases hforward with ⟨rfl, rfl⟩
    exact hfirst.agreement_iff_at_edge hsecond edge
  · rcases hback with ⟨rfl, rfl⟩
    exact (hfirst.agreement_iff_at_edge hsecond edge).symm

/-- Two proper side assignments that agree at a vertex agree at every vertex reachable from it. -/
theorem MultiGraph.ProperSide.agreement_of_reachable
    {V E : Type} {G : MultiGraph V E}
    {first second : V → Bool}
    (hfirst : G.ProperSide first)
    (hsecond : G.ProperSide second)
    {u v : V} (hpath : Relation.ReflTransGen G.EdgeStep u v)
    (hu : first u = second u) : first v = second v := by
  induction hpath with
  | refl => exact hu
  | tail hpath hstep ih =>
      exact (hfirst.agreement_iff_of_step hsecond hstep).mp ih

/-- On a nonempty connected graph, the only other proper shore
assignment is the global complement. -/
theorem MultiGraph.ProperSide.eq_or_compl_of_preconnected
    {V E : Type} [Nonempty V] {G : MultiGraph V E}
    {first second : V → Bool}
    (hfirst : G.ProperSide first)
    (hsecond : G.ProperSide second)
    (hconnected : G.Preconnected) :
    second = first ∨ second = (fun vertex => !first vertex) := by
  classical
  let root : V := Classical.choice inferInstance
  by_cases hroot : second root = first root
  · left
    funext vertex
    exact (hfirst.agreement_of_reachable hsecond
      (hconnected root vertex) hroot.symm).symm
  · right
    funext vertex
    have hneq : first vertex ≠ second vertex := by
      intro heq
      have hsame := hfirst.agreement_of_reachable hsecond
        (hconnected vertex root) heq
      exact hroot hsame.symm
    cases hf : first vertex <;>
      cases hs : second vertex <;>
      simp_all

end PlanarCounting.Statement
