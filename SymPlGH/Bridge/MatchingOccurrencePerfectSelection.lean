module

public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties
public import PlanarHom.OccurrencePfaffianPairings

/-!
# Exact occurrence matching as a Pfaffian edge selection

The two matching interfaces differ only in vertex naming and the use of
an ordered edge record. Incidence has to be preserved on selected labelled
edge occurrences; unselected loops and placeholders are irrelevant.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- A perfect matching of a multigraph gives a perfect selection. -/
theorem matchingPerfectSelection_of_multigraph
    {V : Type} {e m : ℕ} {K : Type}
    (G : PlanarHom.MultiGraph V (Fin e))
    (selected : Finset (Fin e)) (hselected : G.PerfectMatching selected)
    (vertex : V ≃ Fin (2 * m))
    (edges : Fin e → Edge K (2 * m))
    (hsource : ∀ row ∈ selected,
      (edges row).source = vertex (G.src row))
    (htarget : ∀ row ∈ selected,
      (edges row).target = vertex (G.dst row)) :
    IsPerfectSelection edges selected := by
  intro target
  let source := vertex.symm target
  have hdegree := hselected source
  have hexists : ∃ row ∈ selected,
      G.src row = source ∨ G.dst row = source := by
    by_contra h
    push Not at h
    have hzero : G.selectedDegree selected source = 0 := by
      apply Finset.sum_eq_zero
      intro row hrow
      simp [(h row hrow).1, (h row hrow).2]
    omega
  obtain ⟨row, hrow, hhost⟩ := hexists
  have hv : vertex source = target := vertex.apply_symm_apply target
  refine ⟨⟨row, hrow⟩, ?_, ?_⟩
  · rcases hhost with hs | ht
    · left
      calc
        target = vertex source := hv.symm
        _ = vertex (G.src row) := congrArg vertex hs.symm
        _ = (edges row).source := (hsource row hrow).symm
    · right
      calc
        target = vertex source := hv.symm
        _ = vertex (G.dst row) := congrArg vertex ht.symm
        _ = (edges row).target := (htarget row hrow).symm
  · intro other hother
    have hotherHost : G.src other.val = source ∨
        G.dst other.val = source := by
      rcases hother with hs | ht
      · left
        apply vertex.injective
        calc
          vertex (G.src other.val) = (edges other.val).source :=
            (hsource other.val other.property).symm
          _ = target := hs.symm
          _ = vertex source := hv.symm
      · right
        apply vertex.injective
        calc
          vertex (G.dst other.val) = (edges other.val).target :=
            (htarget other.val other.property).symm
          _ = target := ht.symm
          _ = vertex source := hv.symm
    have hfirst : 0 < G.endpointCount row source := by
      rcases hhost with hs | ht
      · simp [PlanarHom.MultiGraph.endpointCount, hs]
      · simp [PlanarHom.MultiGraph.endpointCount, ht]
    have hsecond : 0 < G.endpointCount other.val source := by
      rcases hotherHost with hs | ht
      · simp [PlanarHom.MultiGraph.endpointCount, hs]
      · simp [PlanarHom.MultiGraph.endpointCount, ht]
    exact Subtype.ext (hselected.eq_of_endpointCount_pos G
      other.property hrow hsecond hfirst)

/-- Conversely, the Pfaffian perfect-selection predicate is exactly a
perfect occurrence matching in the graph of its ordered edge records. -/
theorem multigraphPerfectMatching_of_matchingPerfectSelection
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hselected : IsPerfectSelection edges selected) :
    (PlanarHom.MultiGraph.mk
      (fun row => (edges row).source)
      (fun row => (edges row).target)).PerfectMatching selected := by
  intro vertex
  obtain ⟨⟨row, hrow⟩, hincident, hunique⟩ := hselected vertex
  unfold PlanarHom.MultiGraph.selectedDegree
  rw [Finset.sum_eq_single_of_mem row hrow]
  · rcases hincident with hsource | htarget
    · have hother : (edges row).target ≠ vertex := by
        intro h
        exact (edges row).distinct (hsource.symm.trans h.symm)
      simp [hsource.symm, hother]
    · have hother : (edges row).source ≠ vertex := by
        intro h
        exact (edges row).distinct (h.trans htarget)
      simp [hother, htarget.symm]
  · intro other hother hne
    have hsource : (edges other).source ≠ vertex := by
      intro h
      have heq := congrArg Subtype.val
        (hunique ⟨other, hother⟩ (Or.inl h.symm))
      exact hne heq
    have htarget : (edges other).target ≠ vertex := by
      intro h
      have heq := congrArg Subtype.val
        (hunique ⟨other, hother⟩ (Or.inr h.symm))
      exact hne heq
    simp [hsource, htarget]

end SymPlGH.Bridge
