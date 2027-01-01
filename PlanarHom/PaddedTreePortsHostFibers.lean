module

public import PlanarHom.PaddedTreePortsRootedOrder
public import PlanarHom.PlanarTreeSupportDisjoint

/-!
# Exact host fibers of padded port paths

The rooted tree of auxiliary leg edges at a host contains exactly the
vertices whose owner is that host. This is the incidence fiber condition
for simultaneous contraction of the padded paths.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {B V Ei Et : Type*} (M : MultiGraph B Ei) (T : MultiGraph V Et)
  (host : B → V) (depth : V → ℕ) (boundary : ℕ)
  [Finite B]

theorem paddedHostTreeVertexSet_iff
    (hinside : ∀ v, depth v < boundary) (v : V)
    (w : B ⊕ (V ⊕ paddedLegNode host depth boundary)) :
    w ∈ (glueAtBoundary M (paddedTreePorts T host depth boundary)).rootedEdgeVertexSet
        (.inr (.inl v))
        (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v) ↔
      paddedTreeOwner host depth boundary w = v := by
  let G := glueAtBoundary M (paddedTreePorts T host depth boundary)
  let es := paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v
  simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨f, hf, hsrc | hdst⟩)
    · rfl
    · obtain ⟨pk, rfl, hv⟩ :=
        (mem_paddedHostTreeEdges host depth boundary v f).mp hf
      rw [hsrc]
      change paddedTreeOwner host depth boundary
          ((paddedTreePorts T host depth boundary).src (.inr pk)) = v
      rw [paddedTreeOwner_leg_src T host depth boundary pk]
      exact hv
    · obtain ⟨pk, rfl, hv⟩ :=
        (mem_paddedHostTreeEdges host depth boundary v f).mp hf
      rw [hdst]
      change paddedTreeOwner host depth boundary
          ((paddedTreePorts T host depth boundary).dst (.inr pk)) = v
      rw [paddedTreeOwner_leg_dst T host depth boundary pk]
      exact hv
  · intro hw
    cases w with
    | inl p =>
        change host p = v at hw
        have hbound := hinside (host p)
        let pk : paddedLegEdge host depth boundary :=
          ⟨(p, boundary - 1), by
            change depth (host p) ≤ boundary - 1 ∧
              boundary - 1 < boundary
            omega⟩
        have hd : boundary - 1 + 1 = boundary := by omega
        right
        refine ⟨.inr (.inr pk), ?_, Or.inr ?_⟩
        · exact (mem_paddedHostTreeEdges host depth boundary v _).mpr
            ⟨pk, rfl, hw⟩
        · simp [glueAtBoundary, paddedTreePorts, pk, hd]
    | inr w =>
        cases w with
        | inl u =>
            change u = v at hw
            subst u
            exact Or.inl rfl
        | inr node =>
            rcases node with ⟨⟨p, k⟩, hk⟩
            change host p = v at hw
            change depth (host p) < k ∧ k < boundary at hk
            let pk : paddedLegEdge host depth boundary :=
              ⟨(p, k - 1), by
                change depth (host p) ≤ k - 1 ∧ k - 1 < boundary
                omega⟩
            have hkpos : 1 ≤ k := by omega
            have hd : k ≠ boundary := by omega
            right
            refine ⟨.inr (.inr pk), ?_, Or.inr ?_⟩
            · exact (mem_paddedHostTreeEdges host depth boundary v _).mpr
                ⟨pk, rfl, hw⟩
            · simp [glueAtBoundary, paddedTreePorts, pk, hd,
                Nat.sub_add_cancel hkpos]

/-- Different original hosts own disjoint rooted path trees. -/
theorem paddedHostTreeVertexSets_disjoint
    (hinside : ∀ v, depth v < boundary)
    {v w : V} (hvw : v ≠ w) :
    Disjoint
      ((glueAtBoundary M (paddedTreePorts T host depth boundary)).rootedEdgeVertexSet
        (.inr (.inl v))
        (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v))
      ((glueAtBoundary M (paddedTreePorts T host depth boundary)).rootedEdgeVertexSet
        (.inr (.inl w))
        (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary w)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hv := (paddedHostTreeVertexSet_iff M T host depth boundary
    hinside v x).mp hx
  have hw := (paddedHostTreeVertexSet_iff M T host depth boundary
    hinside w x).mp hy
  exact hvw (hv.symm.trans hw)

/-- The quotient's nonsingleton fibers are exactly the host path trees. -/
theorem paddedTreeOwner_eq_iff_hostTrees
    (hinside : ∀ v, depth v < boundary)
    (x y : B ⊕ (V ⊕ paddedLegNode host depth boundary)) :
    paddedTreeOwner host depth boundary x =
      paddedTreeOwner host depth boundary y ↔
      x = y ∨ ∃ v : V,
        x ∈ (glueAtBoundary M (paddedTreePorts T host depth boundary)).rootedEdgeVertexSet
          (.inr (.inl v))
          (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v) ∧
        y ∈ (glueAtBoundary M (paddedTreePorts T host depth boundary)).rootedEdgeVertexSet
          (.inr (.inl v))
          (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v) := by
  constructor
  · intro h
    right
    refine ⟨paddedTreeOwner host depth boundary x, ?_, ?_⟩
    · exact (paddedHostTreeVertexSet_iff M T host depth boundary
        hinside _ x).mpr rfl
    · exact (paddedHostTreeVertexSet_iff M T host depth boundary
        hinside _ y).mpr h.symm
  · rintro (rfl | ⟨v, hx, hy⟩)
    · rfl
    · exact ((paddedHostTreeVertexSet_iff M T host depth boundary
        hinside v x).mp hx).trans
        ((paddedHostTreeVertexSet_iff M T host depth boundary
          hinside v y).mp hy).symm

end PlanarHom.MultiGraph
