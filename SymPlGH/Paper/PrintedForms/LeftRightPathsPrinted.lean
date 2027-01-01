module

public import SymPlGH.Paper.OrderEight.PlanarCommonEdges

/-!
# Lemma 50.9: left-right paths

The left-right paths of a plane multigraph `G` (the strands of its medial graph, with the two
branches through the middle of each edge) have four properties. For a set `𝒫` of paths, `X_𝒫` is
the set of the edges at which exactly one of the two branches belongs to a path of `𝒫`, and
`cr(P, P')` is the number of edges at which one branch belongs to `P` and the other to `P'`.

* (i) For every set `𝒫` of paths there is a harmonic vector whose cut is `X_𝒫`.
* (ii) The cut of every harmonic vector is `X_𝒫` for some `𝒫`.
* (iii) For distinct paths `P`, `P'` the number `cr(P, P')` is even.
* (iv) For every `k ≥ 1` and all sets `𝒫₁, …, 𝒫_k` of paths,
  `|X_{𝒫₁} ∩ ⋯ ∩ X_{𝒫_k}| = ∑_{{P,P'}} cr(P,P') ∏_j [exactly one of P, P' is in 𝒫_j]`;
  for `k = 0`, with the intersection of no sets read as the set of all edges, the identity can
  fail.

The failure at `k = 0` is shown on the graph with two vertices and one edge between them: the
only harmonic vectors are the constants, whose cut is empty, so the two branches of the edge
belong to one path; the right-hand side is then `0`, and the left-hand side is `1`.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper.OrderEight Finset

/-! ### Indicators of sets of paths -/

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem indicator_add_eq_one_iff {S : Type} (T : S → ZMod 2) (Ps : Finset S)
    (hT : ∀ s, T s = 1 ↔ s ∈ Ps) (x y : S) :
    T x + T y = 1 ↔ ExactlyOneIn Ps x y := by
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one (T x) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (T y) with hy | hy
  · have hx' : x ∉ Ps := fun h => h01 (hx ▸ (hT x).2 h)
    have hy' : y ∉ Ps := fun h => h01 (hy ▸ (hT y).2 h)
    simp only [hx, hy, add_zero, ExactlyOneIn, hx', hy', false_and, or_self,
      iff_false]
    exact h01
  · have hx' : x ∉ Ps := fun h => h01 (hx ▸ (hT x).2 h)
    have hy' : y ∈ Ps := (hT y).1 hy
    simp only [hx, hy, zero_add, ExactlyOneIn, hx', hy', true_iff]
    exact Or.inr ⟨trivial, not_false⟩
  · have hx' : x ∈ Ps := (hT x).1 hx
    have hy' : y ∉ Ps := fun h => h01 (hy ▸ (hT y).2 h)
    simp only [hx, hy, add_zero, ExactlyOneIn, hx', hy', true_iff]
    exact Or.inl ⟨trivial, not_false⟩
  · have hx' : x ∈ Ps := (hT x).1 hx
    have hy' : y ∈ Ps := (hT y).1 hy
    simp only [hx, hy, two, ExactlyOneIn, hx', hy', not_true, and_false, or_self, iff_false]
    exact h01

/-! ### The graph with one edge -/

/-- Two vertices joined by one edge. -/
def oneEdgeGraph : MultiGraph (Fin 2) Unit where
  src _ := 0
  dst _ := 1

/-- The graph with one edge is plane: the segment from `(0, 0)` to `(1, 0)`. -/
theorem oneEdgeGraph_isPlane : oneEdgeGraph.IsPlane := by
  refine ⟨⟨![((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))], ?_,
    fun _ => ⟨fun t => ((t : ℝ), (0 : ℝ)), by fun_prop⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all
  · intro e; simp [oneEdgeGraph]
  · intro e; simp [oneEdgeGraph]
  · intro e f s t _ _ h
    refine ⟨Subsingleton.elim e f, ?_⟩
    have := congrArg Prod.fst h
    exact Subtype.ext this
  · intro e t ht v h
    have h1 := congrArg Prod.fst h
    simp only [ContinuousMap.coe_mk] at h1
    fin_cases v
    · simp at h1; exact (ne_of_gt ht.1) (congrArg Subtype.val h1)
    · simp at h1; exact (ne_of_lt ht.2) (congrArg Subtype.val h1)

/-- In every strand description of the graph with one edge, the two branches of the edge are one
strand. -/
theorem first_eq_second_oneEdge (X : StrandDescription oneEdgeGraph) :
    X.first () = X.second () := by
  classical
  by_contra hne
  obtain ⟨y, hy, hcut⟩ := X.exists_harmonic fun s => if s = X.first () then 1 else 0
  have h1 : cutVec oneEdgeGraph y () = 1 := by
    rw [hcut]
    simp [Ne.symm hne]
  have h0 : cutVec oneEdgeGraph y () = 0 := by
    have := congrFun hy 0
    simpa [laplacian, ends, oneEdgeGraph, cutVec] using this
  rw [h0] at h1
  exact absurd h1 (by decide)

open Classical in
/-- **Lemma 50.9 (left-right paths).** For a plane multigraph `G` with its left-right paths:
(i) for every set `𝒫` of paths there is a harmonic vector `y` whose cut is `X_𝒫`; (ii) the cut
of every harmonic vector is `X_𝒫` for some `𝒫`; (iii) for distinct paths `P`, `P'` the number
`cr(P, P')` is even; (iv) for every `k ≥ 1` and all sets `𝒫₁, …, 𝒫_k` of paths,
`|X_{𝒫₁} ∩ ⋯ ∩ X_{𝒫_k}| = ∑_{{P,P'}} cr(P,P') ∏_j [exactly one of P, P' is in 𝒫_j]`, the sum
over the unordered pairs of distinct paths; and for `k = 0`, with the intersection of no sets
read as the set of all edges, the identity can fail: it fails for the plane graph with two
vertices and one edge. -/
theorem leftRightPaths_printed_core :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (G : MultiGraph V E) (hG : G.IsPlane),
      let X := strandDescriptionOfPlane G hG
      (∀ Ps : Finset X.Strand, ∃ y : V → ZMod 2, IsHarmonic G y ∧
        ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut X.first X.second Ps) ∧
      (∀ y : V → ZMod 2, IsHarmonic G y → ∃ Ps : Finset X.Strand,
        ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut X.first X.second Ps) ∧
      (∀ P P' : X.Strand, P ≠ P' → Even (crossingNumber X.first X.second P P')) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ Ps : Fin k → Finset X.Strand,
        (univ.filter fun e => ∀ j, e ∈ branchCut X.first X.second (Ps j)).card =
          ∑ z ∈ (univ : Finset (Sym2 X.Strand)).filter (fun z => ¬ z.IsDiag),
            commonEdgeTermSym2 X.first X.second Ps z)) ∧
    ∃ hG : oneEdgeGraph.IsPlane,
      let X := strandDescriptionOfPlane oneEdgeGraph hG
      ∀ Ps : Fin 0 → Finset X.Strand,
        (univ.filter fun e => ∀ j, e ∈ branchCut X.first X.second (Ps j)).card ≠
          ∑ z ∈ (univ : Finset (Sym2 X.Strand)).filter (fun z => ¬ z.IsDiag),
            commonEdgeTermSym2 X.first X.second Ps z := by
  classical
  refine ⟨fun G hG => ?_, oneEdgeGraph_isPlane, ?_⟩
  · intro X
    refine ⟨fun Ps => ?_, fun y hy => ?_, fun P P' h => X.crossing_even P P' h,
      fun k hk Ps => card_branchCut_all_fin hk X.first X.second Ps⟩
    · let T : X.Strand → ZMod 2 := fun s => if s ∈ Ps then 1 else 0
      have hT : ∀ s, T s = 1 ↔ s ∈ Ps := by
        intro s
        by_cases hs : s ∈ Ps
        · simp [T, hs]
        · simp only [T, hs, ite_false, iff_false]; decide
      obtain ⟨y, hy, hcut⟩ := X.exists_harmonic T
      refine ⟨y, hy, fun e => ?_⟩
      rw [hcut, indicator_add_eq_one_iff T Ps hT]
      simp [branchCut]
    · obtain ⟨T, hT⟩ := (X.harmonic_iff y).mp hy
      refine ⟨univ.filter fun s => T s = 1, fun e => ?_⟩
      rw [hT, indicator_add_eq_one_iff T (univ.filter fun s => T s = 1) (fun s => by simp)]
      simp [branchCut]
  · intro X Ps
    have hfs := first_eq_second_oneEdge X
    have hlhs : (univ.filter fun e => ∀ j, e ∈ branchCut X.first X.second (Ps j)).card = 1 := by
      simp
    have hrhs : ∑ z ∈ (univ : Finset (Sym2 X.Strand)).filter (fun z => ¬ z.IsDiag),
        commonEdgeTermSym2 X.first X.second Ps z = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      induction z using Sym2.ind with
      | _ P P' =>
      simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at hz
      have hpn : ∀ Q Q' : X.Strand, Q ≠ Q' → pairNumber X.first X.second (Q, Q') = 0 := by
        intro Q Q' hQ
        unfold pairNumber
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ h
        rw [Prod.mk.injEq] at h
        apply hQ
        rw [← h.1, ← h.2]
        exact hfs
      simp only [commonEdgeTermSym2, Sym2.lift_mk, commonEdgeTerm, crossingNumber,
        hpn P P' hz, hpn P' P (Ne.symm hz), add_zero, zero_mul]
    rw [hlhs, hrhs]
    exact one_ne_zero

end SymPlGH.Paper.PrintedForms
