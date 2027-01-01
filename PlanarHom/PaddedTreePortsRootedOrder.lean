module

public import PlanarHom.PaddedTreePortsQuotient
public import PlanarHom.RootedInsertionOrderByDepth

/-!
# A rooted insertion order for padded port paths

At each original host, the auxiliary leg edges form a rooted tree: each
port has its own path, and different paths meet only at that host. Sorting
the leg edges by their destination depth gives an insertion order suitable
for simultaneous geometric contraction.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {B V E : Type*} (host : B → V) (depth : V → ℕ)
  (boundary : ℕ)

/-- The bounded path-edge type is finite when the port type is finite. -/
instance paddedLegEdge_finite [Finite B] :
    Finite (paddedLegEdge host depth boundary) := by
  apply Finite.of_injective
    (fun pk : paddedLegEdge host depth boundary =>
      (pk.val.1, (⟨pk.val.2, pk.property.2⟩ : Fin boundary)))
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun x : B × Fin boundary => x.1) h
  · exact congrArg (fun x : B × Fin boundary => x.2.val) h

instance paddedLegNode_finite [Finite B] :
    Finite (paddedLegNode host depth boundary) := by
  apply Finite.of_injective
    (fun pk : paddedLegNode host depth boundary =>
      (pk.val.1, (⟨pk.val.2, pk.property.2⟩ : Fin boundary)))
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun x : B × Fin boundary => x.1) h
  · exact congrArg (fun x : B × Fin boundary => x.2.val) h

def legDepthLE (a b : paddedLegEdge host depth boundary) : Bool :=
  decide (a.val.2 ≤ b.val.2)

private theorem legDepthLE_trans (a b c : paddedLegEdge host depth boundary)
    (hab : legDepthLE host depth boundary a b = true)
    (hbc : legDepthLE host depth boundary b c = true) :
    legDepthLE host depth boundary a c = true := by
  simp only [legDepthLE, decide_eq_true_eq] at *
  omega

private theorem legDepthLE_total (a b : paddedLegEdge host depth boundary) :
    (legDepthLE host depth boundary a b ||
      legDepthLE host depth boundary b a) = true := by
  simp only [legDepthLE, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- All leg edges owned by one original vertex, sorted from that vertex
outward to the common boundary. -/
noncomputable def paddedLegHostOrder [Finite B] (v : V) :
    List (paddedLegEdge host depth boundary) := by
  classical
  letI : Fintype (paddedLegEdge host depth boundary) := Fintype.ofFinite _
  exact ((Finset.univ.filter (fun pk => host pk.val.1 = v)).toList).mergeSort
    (legDepthLE host depth boundary)

theorem mem_paddedLegHostOrder [Finite B] (v : V)
    (pk : paddedLegEdge host depth boundary) :
    pk ∈ paddedLegHostOrder host depth boundary v ↔
      host pk.val.1 = v := by
  classical
  unfold paddedLegHostOrder
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

theorem paddedLegHostOrder_nodup [Finite B] (v : V) :
    (paddedLegHostOrder host depth boundary v).Nodup := by
  classical
  unfold paddedLegHostOrder
  exact (List.mergeSort_perm _ _).symm.nodup (Finset.nodup_toList _)

theorem paddedLegHostOrder_sorted [Finite B] (v : V) :
    (paddedLegHostOrder host depth boundary v).Pairwise
      (fun a b => a.val.2 ≤ b.val.2) := by
  classical
  letI : Fintype (paddedLegEdge host depth boundary) := Fintype.ofFinite _
  unfold paddedLegHostOrder
  have h := List.pairwise_mergeSort
    (legDepthLE_trans host depth boundary)
    (legDepthLE_total host depth boundary)
    (Finset.univ.filter (fun pk : paddedLegEdge host depth boundary =>
      host pk.val.1 = v)).toList
  exact h.imp (by intro a b hab; exact of_decide_eq_true hab)

/-- The source depth of a leg edge is its integer path index. -/
theorem paddedLeg_src_depth (T : MultiGraph V E)
    (pk : paddedLegEdge host depth boundary) :
    paddedTreeDepth host depth boundary
        ((paddedTreePorts T host depth boundary).src (.inr pk)) =
      pk.val.2 := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  by_cases hs : k = depth (host p)
  · simp [paddedTreePorts, paddedTreeDepth, hs]
  · simp [paddedTreePorts, paddedTreeDepth, hs]

/-- The destination depth is the next integer line. -/
theorem paddedLeg_dst_depth (T : MultiGraph V E)
    (pk : paddedLegEdge host depth boundary) :
    paddedTreeDepth host depth boundary
        ((paddedTreePorts T host depth boundary).dst (.inr pk)) =
      pk.val.2 + 1 := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  by_cases hd : k + 1 = boundary
  · simp [paddedTreePorts, paddedTreeDepth, hd]
  · simp [paddedTreePorts, paddedTreeDepth, hd]

/-- Every noninitial path edge has its immediately preceding path edge. -/
theorem paddedLeg_predecessor (T : MultiGraph V E)
    (pk : paddedLegEdge host depth boundary)
    (hnoninitial : depth (host pk.val.1) < pk.val.2) :
    ∃ prev : paddedLegEdge host depth boundary,
      prev.val.1 = pk.val.1 ∧
      (paddedTreePorts T host depth boundary).dst (.inr prev) =
        (paddedTreePorts T host depth boundary).src (.inr pk) := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  change depth (host p) ≤ k ∧ k < boundary at hk
  change depth (host p) < k at hnoninitial
  let prev : paddedLegEdge host depth boundary :=
    ⟨(p, k - 1), by
      change depth (host p) ≤ k - 1 ∧ k - 1 < boundary
      omega⟩
  refine ⟨prev, rfl, ?_⟩
  have hs : k ≠ depth (host p) := by omega
  have hd : k ≠ boundary := by omega
  have hkpos : 1 ≤ k := by omega
  simp [paddedTreePorts, prev, hs, hd, Nat.sub_add_cancel hkpos]

variable {Ei : Type*} (M : MultiGraph B Ei) (T : MultiGraph V E)

/-- The leg edges at one host, viewed as occurrences of the complete glued
graph. Inside and original tree occurrences are omitted. -/
noncomputable def paddedHostTreeEdges [Finite B] (v : V) :
    List (Ei ⊕ (E ⊕ paddedLegEdge host depth boundary)) :=
  (paddedLegHostOrder host depth boundary v).map
    (fun pk => .inr (.inr pk))

theorem mem_paddedHostTreeEdges [Finite B] (v : V)
    (f : Ei ⊕ (E ⊕ paddedLegEdge host depth boundary)) :
    f ∈ paddedHostTreeEdges (Ei := Ei) (E := E) host depth boundary v ↔
      ∃ pk : paddedLegEdge host depth boundary,
        f = .inr (.inr pk) ∧ host pk.val.1 = v := by
  simp only [paddedHostTreeEdges, List.mem_map]
  constructor
  · rintro ⟨pk, hpk, rfl⟩
    exact ⟨pk, rfl,
      (mem_paddedLegHostOrder host depth boundary v pk).mp hpk⟩
  · rintro ⟨pk, rfl, hv⟩
    exact ⟨pk,
      (mem_paddedLegHostOrder host depth boundary v pk).mpr hv, rfl⟩

theorem paddedHostTreeEdges_nodup [Finite B] (v : V) :
    (paddedHostTreeEdges (Ei := Ei) (E := E) host depth boundary v).Nodup := by
  unfold paddedHostTreeEdges
  exact (paddedLegHostOrder_nodup host depth boundary v).map
    (by intro a b h; exact Sum.inr.inj (Sum.inr.inj h))

theorem paddedHostTreeEdges_sorted [Finite B] (v : V) :
    (paddedHostTreeEdges (Ei := Ei) (E := E) host depth boundary v).Pairwise
      (fun a b =>
        paddedTreeDepth host depth boundary
            ((glueAtBoundary M (paddedTreePorts T host depth boundary)).dst a) ≤
          paddedTreeDepth host depth boundary
            ((glueAtBoundary M (paddedTreePorts T host depth boundary)).dst b)) := by
  unfold paddedHostTreeEdges
  rw [List.pairwise_map]
  apply (paddedLegHostOrder_sorted host depth boundary v).imp
  intro a b hab
  change paddedTreeDepth host depth boundary
      ((paddedTreePorts T host depth boundary).dst (.inr a)) ≤
    paddedTreeDepth host depth boundary
      ((paddedTreePorts T host depth boundary).dst (.inr b))
  rw [paddedLeg_dst_depth host depth boundary T a,
    paddedLeg_dst_depth host depth boundary T b]
  omega

/-- The actual path-edge list at a host is a rooted insertion order in the
glued graph. The original tree's destination injectivity is enough to give
distinct targets for all padded edges. -/
theorem paddedHostTreeEdges_rootedOrder [Finite B]
    (hTdst : Function.Injective T.dst) (v : V) :
    (glueAtBoundary M (paddedTreePorts T host depth boundary)).RootedInsertionOrder
      (.inr (.inl v))
      (paddedHostTreeEdges (Ei := Ei) (E := E) host depth boundary v) := by
  let G := glueAtBoundary M (paddedTreePorts T host depth boundary)
  let es := paddedHostTreeEdges (Ei := Ei) (E := E) host depth boundary v
  apply G.rootedInsertionOrder_of_depth
    (paddedTreeDepth host depth boundary) (.inr (.inl v)) es
  · intro f hf
    obtain ⟨pk, rfl, _⟩ :=
      (mem_paddedHostTreeEdges host depth boundary v f).mp hf
    change paddedTreeDepth host depth boundary
        ((paddedTreePorts T host depth boundary).dst (.inr pk)) =
      paddedTreeDepth host depth boundary
        ((paddedTreePorts T host depth boundary).src (.inr pk)) + 1
    rw [paddedLeg_dst_depth host depth boundary T pk,
      paddedLeg_src_depth host depth boundary T pk]
  · exact paddedHostTreeEdges_sorted host depth boundary M T v
  · intro f hf
    obtain ⟨pk, rfl, hv⟩ :=
      (mem_paddedHostTreeEdges host depth boundary v f).mp hf
    by_cases hinit : pk.val.2 = depth (host pk.val.1)
    · left
      rcases pk with ⟨⟨p, k⟩, hk⟩
      change k = depth (host p) at hinit
      change host p = v at hv
      simp [G, glueAtBoundary, paddedTreePorts, hinit, hv]
    · right
      have hnext : depth (host pk.val.1) < pk.val.2 := by
        have hk := pk.property.1
        omega
      obtain ⟨prev, hprev, hsrc⟩ :=
        paddedLeg_predecessor host depth boundary T pk hnext
      refine ⟨.inr (.inr prev), ?_, ?_⟩
      · exact (mem_paddedHostTreeEdges host depth boundary v _).mpr
          ⟨prev, rfl, (congrArg host hprev).trans hv⟩
      · exact hsrc
  · intro f hf
    obtain ⟨pk, rfl, _⟩ :=
      (mem_paddedHostTreeEdges host depth boundary v f).mp hf
    rcases pk with ⟨⟨p, k⟩, hk⟩
    by_cases hd : k + 1 = boundary
    · simp [G, glueAtBoundary, paddedTreePorts, hd]
    · simp [G, glueAtBoundary, paddedTreePorts, hd]
  · have hinj : Function.Injective
        (fun pk : paddedLegEdge host depth boundary =>
          G.dst (.inr (.inr pk))) := by
      intro pk qk h
      have h' :
          (paddedTreePorts T host depth boundary).dst (.inr pk) =
          (paddedTreePorts T host depth boundary).dst (.inr qk) := h
      have hh := paddedTreePorts_dst_injective T host depth boundary hTdst h'
      exact Sum.inr.inj hh
    simp only [es, paddedHostTreeEdges, List.map_map, Function.comp_def]
    exact (paddedLegHostOrder_nodup host depth boundary v).map hinj

end PlanarHom.MultiGraph
