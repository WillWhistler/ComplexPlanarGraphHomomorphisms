module

public import PlanarHom.RegularBipartiteOccurrenceHall
public import PlanarHom.GraphDegreeSemantics

/-!
# Perfect matching in a cubic bipartite occurrence multigraph

The graph uses its original edge occurrence type. In particular,
parallel edges remain distinct, and an empty graph has the empty
perfect matching. The proof orients each occurrence between the two
shores and applies the checked finite Hall counting lemma.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E]
    (G : MultiGraph V E) (side : V → Bool)
    (hproper : ∀ e, side (G.src e) ≠ side (G.dst e))

omit [Fintype V] in
/-- The all-occurrence selected degree is the ordinary incidence degree. -/
theorem selectedDegree_univ_eq_degree (v : V) :
    G.selectedDegree Finset.univ v = G.degree v := by
  classical
  simp only [selectedDegree, degree, Finset.card_filter]
  rw [← Finset.sum_add_distrib]

/-- The false-shore end of an original edge occurrence. -/
noncomputable def cubicLeftEndpoint
    (hproper : ∀ e, side (G.src e) ≠ side (G.dst e))
    (e : E) :
    {v : V // side v = false} := by
  classical
  by_cases hs : side (G.src e) = false
  · exact ⟨G.src e, hs⟩
  · refine ⟨G.dst e, ?_⟩
    have hp := hproper e
    cases hsrc : side (G.src e) <;>
      cases hdst : side (G.dst e) <;> simp_all

/-- The true-shore end of an original edge occurrence. -/
noncomputable def cubicRightEndpoint
    (hproper : ∀ e, side (G.src e) ≠ side (G.dst e))
    (e : E) :
    {v : V // side v = true} := by
  classical
  by_cases hs : side (G.src e) = true
  · exact ⟨G.src e, hs⟩
  · refine ⟨G.dst e, ?_⟩
    have hp := hproper e
    cases hsrc : side (G.src e) <;>
      cases hdst : side (G.dst e) <;> simp_all

omit [Fintype V] [Fintype E] in
private theorem cubicLeftEndpoint_incidence
    (e : E) (v : {v : V // side v = false}) :
    (if G.src e = v.val then 1 else 0) +
      (if G.dst e = v.val then 1 else 0) =
        if G.cubicLeftEndpoint side hproper e = v then 1 else 0 := by
  by_cases hs : side (G.src e) = false
  · have hd : side (G.dst e) = true := by
      have hp := hproper e
      cases hdst : side (G.dst e) <;> simp_all
    have hne : G.dst e ≠ v.val := by
      intro h
      have hv := v.property
      rw [← h] at hv
      simp [hd] at hv
    simp [cubicLeftEndpoint, hs, hne, Subtype.ext_iff]
  · have hsrc : side (G.src e) = true := by
      cases h : side (G.src e) <;> simp_all
    have hne : G.src e ≠ v.val := by
      intro h
      have hv := v.property
      rw [← h] at hv
      simp [hsrc] at hv
    simp [cubicLeftEndpoint, hs, hne, Subtype.ext_iff]

omit [Fintype V] [Fintype E] in
private theorem cubicRightEndpoint_incidence
    (e : E) (v : {v : V // side v = true}) :
    (if G.src e = v.val then 1 else 0) +
      (if G.dst e = v.val then 1 else 0) =
        if G.cubicRightEndpoint side hproper e = v then 1 else 0 := by
  by_cases hs : side (G.src e) = true
  · have hd : side (G.dst e) = false := by
      have hp := hproper e
      cases hdst : side (G.dst e) <;> simp_all
    have hne : G.dst e ≠ v.val := by
      intro h
      have hv := v.property
      rw [← h] at hv
      simp [hd] at hv
    simp [cubicRightEndpoint, hs, hne, Subtype.ext_iff]
  · have hsrc : side (G.src e) = false := by
      cases h : side (G.src e) <;> simp_all
    have hne : G.src e ≠ v.val := by
      intro h
      have hv := v.property
      rw [← h] at hv
      simp [hsrc] at hv
    simp [cubicRightEndpoint, hs, hne, Subtype.ext_iff]

omit [Fintype V] [Fintype E] in
/-- The number of original occurrences meeting a false-shore vertex
is its ordinary multigraph degree. -/
theorem cubicLeftFiber_selectedDegree (M : Finset E)
    (v : {v : V // side v = false}) :
    (M.filter (fun e => G.cubicLeftEndpoint side hproper e = v)).card =
      G.selectedDegree M v.val := by
  classical
  rw [Finset.card_filter]
  simp only [selectedDegree]
  apply Finset.sum_congr rfl
  intro e _
  have h := G.cubicLeftEndpoint_incidence side hproper e v
  by_cases he : G.cubicLeftEndpoint side hproper e = v <;>
    simpa [he] using h.symm

omit [Fintype V] [Fintype E] in
/-- The analogous exact occurrence count on the true shore. -/
theorem cubicRightFiber_selectedDegree (M : Finset E)
    (v : {v : V // side v = true}) :
    (M.filter (fun e => G.cubicRightEndpoint side hproper e = v)).card =
      G.selectedDegree M v.val := by
  classical
  rw [Finset.card_filter]
  simp only [selectedDegree]
  apply Finset.sum_congr rfl
  intro e _
  have h := G.cubicRightEndpoint_incidence side hproper e v
  by_cases he : G.cubicRightEndpoint side hproper e = v <;>
    simpa [he] using h.symm

/-- Cubic bipartite multigraphs have an occurrence-labelled perfect
matching, including the empty graph. No simple-graph quotient is used. -/
theorem existsPerfectMatching_of_cubic_bipartite
    (side : V → Bool) (hproper : ∀ e, side (G.src e) ≠ side (G.dst e))
    (hcubic : ∀ v, G.selectedDegree Finset.univ v = 3) :
    ∃ M : Finset E, G.PerfectMatching M := by
  classical
  have hleft (v : {v : V // side v = false}) :
      (cubicLeftFiber (G.cubicLeftEndpoint side hproper) v).card = 3 := by
    convert (G.cubicLeftFiber_selectedDegree side hproper Finset.univ v).trans
      (hcubic v.val) using 1
    congr 1
    ext e
    simp [cubicLeftFiber]
  have hright (v : {v : V // side v = true}) :
      (cubicRightFiber (G.cubicRightEndpoint side hproper) v).card = 3 := by
    convert (G.cubicRightFiber_selectedDegree side hproper Finset.univ v).trans
      (hcubic v.val) using 1
    congr 1
    ext e
    simp [cubicRightFiber]
  obtain ⟨M, hML, hMR⟩ :=
    cubicBipartiteOccurrence_existsPerfectSelection
      (G.cubicLeftEndpoint side hproper) (G.cubicRightEndpoint side hproper)
      hleft hright
  refine ⟨M, ?_⟩
  intro v
  cases hs : side v with
  | false =>
      let vv : {v : V // side v = false} := ⟨v, hs⟩
      have h := G.cubicLeftFiber_selectedDegree side hproper M vv
      have hh : (M.filter (fun e => G.cubicLeftEndpoint side hproper e = vv)).card = 1 := by
        convert hML vv using 1
        congr 1
        ext e
        simp
      exact h.symm.trans hh
  | true =>
      let vv : {v : V // side v = true} := ⟨v, hs⟩
      have h := G.cubicRightFiber_selectedDegree side hproper M vv
      have hh : (M.filter (fun e => G.cubicRightEndpoint side hproper e = vv)).card = 1 := by
        convert hMR vv using 1
        congr 1
        ext e
        simp
      exact h.symm.trans hh

omit [Fintype E] in
/-- A perfect occurrence matching pays for the even vertex-count
certificate required by the Pfaffian selector. -/
theorem even_vertex_card_of_perfectMatching
    (M : Finset E) (hM : G.PerfectMatching M) :
    ∃ m : ℕ, Fintype.card V = 2 * m := by
  refine ⟨M.card, ?_⟩
  have hsum := G.sum_selectedDegree M
  change (∀ v, G.selectedDegree M v = 1) at hM
  simp_rw [hM] at hsum
  simpa using hsum

end PlanarHom.MultiGraph
