module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphParity
public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties
public import SymPlGH.Algorithm.Pfaffian.MatchingSymmetricDifference

/-!
# A difference of perfect selections has even incidence

These statements use labelled edges, so parallel edges remain distinct.
They apply to any finite graph whose selected rows have distinct
endpoints. Unselected loop rows are harmless.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- The characteristic vector of a finite set of labelled rows. -/
def rowSetBits {E : Type*} (selected : Finset E) : E → ZMod 2 := by
  classical
  exact fun row => if row ∈ selected then 1 else 0

variable {V E : Type*} [Fintype V] [Fintype E]
variable [DecidableEq V] [DecidableEq E]

omit [Fintype E] in
/-- The indicator vector of a selection is `1` on the selected rows and `0` elsewhere. -/
@[simp] theorem rowSetBits_apply (selected : Finset E) (row : E) :
    rowSetBits selected row = if row ∈ selected then 1 else 0 := by
  by_cases hrow : row ∈ selected <;> simp [rowSetBits, hrow]

omit [Fintype E] in
/-- Symmetric difference is addition of row indicators modulo two. -/
theorem rowSetBits_symmDiff (first second : Finset E) :
    rowSetBits (first ∆ second) =
      rowSetBits first + rowSetBits second := by
  funext row
  by_cases hfirst : row ∈ first <;>
    by_cases hsecond : row ∈ second <;>
      simp [rowSetBits, Finset.mem_symmDiff, hfirst, hsecond,
        Pi.add_apply, CharTwo.add_self_eq_zero]

omit [Fintype V] in
/-- Selecting exactly one incident non-loop row at each vertex makes
the incidence vector constantly one. -/
theorem edgeParityMap_rowSetBits_eq_one
    (source target : E → V) (selected : Finset E)
    (hnonloop : ∀ row ∈ selected, source row ≠ target row)
    (hperfect : ∀ vertex : V,
      ∃! row : {row : E // row ∈ selected},
        vertex = source row.val ∨ vertex = target row.val) :
    edgeParityMap source target (rowSetBits selected) = 1 := by
  funext vertex
  obtain ⟨chosen, hchosen, hunique⟩ := hperfect vertex
  change (∑ row : E,
      endpointIncidence source target vertex row * rowSetBits selected row) = 1
  rw [Finset.sum_eq_single chosen.val]
  · have hdistinct := hnonloop chosen.val chosen.property
    rcases hchosen with hsource | htarget
    · have hnot : target chosen.val ≠ vertex := by
        intro heq
        exact hdistinct (hsource.symm.trans heq.symm)
      simp [endpointIncidence, rowSetBits, chosen.property,
        hsource.symm, hnot]
    · have hnot : source chosen.val ≠ vertex := by
        intro heq
        exact hdistinct (heq.trans htarget)
      simp [endpointIncidence, rowSetBits, chosen.property,
        htarget.symm, hnot]
  · intro row _ hne
    by_cases hselected : row ∈ selected
    · have hnot : ¬ (vertex = source row ∨ vertex = target row) := by
        intro hincident
        have heq := hunique ⟨row, hselected⟩ hincident
        exact hne (congrArg Subtype.val heq)
      push Not at hnot
      simp [endpointIncidence, rowSetBits, hselected,
        Ne.symm hnot.1, Ne.symm hnot.2]
    · simp [rowSetBits, hselected]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

omit [Fintype V] in
/-- The symmetric difference of two perfect selections is a mod-two
cycle in the labelled-edge incidence complex. -/
theorem edgeParityMap_symmDiff_perfect_eq_zero
    (source target : E → V) (first second : Finset E)
    (hnonloopFirst : ∀ row ∈ first, source row ≠ target row)
    (hnonloopSecond : ∀ row ∈ second, source row ≠ target row)
    (hfirst : ∀ vertex : V,
      ∃! row : {row : E // row ∈ first},
        vertex = source row.val ∨ vertex = target row.val)
    (hsecond : ∀ vertex : V,
      ∃! row : {row : E // row ∈ second},
        vertex = source row.val ∨ vertex = target row.val) :
    edgeParityMap source target (rowSetBits (first ∆ second)) = 0 := by
  rw [rowSetBits_symmDiff, map_add,
    edgeParityMap_rowSetBits_eq_one source target first hnonloopFirst hfirst,
    edgeParityMap_rowSetBits_eq_one source target second hnonloopSecond hsecond]
  funext vertex
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

/-- The ordinary perfect-matching interface supplies the hypotheses
for the finite incidence theorem. -/
theorem matchingSymmDiff_primalParity_zero
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    edgeParityMap (fun row => (edges row).source)
      (fun row => (edges row).target)
        (rowSetBits (first ∆ second)) = 0 := by
  apply edgeParityMap_symmDiff_perfect_eq_zero
    (fun row => (edges row).source)
    (fun row => (edges row).target) first second
  · intro row _
    exact (edges row).distinct
  · intro row _
    exact (edges row).distinct
  · intro vertex
    simpa only [Edge.Incident] using hfirst vertex
  · intro vertex
    simpa only [Edge.Incident] using hsecond vertex

/-- A labelled toggle that preserves a perfect selection has even
incidence at every vertex. -/
theorem matchingFlip_primalParity_zero
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first cycleRows : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hflipped : IsPerfectSelection edges (first ∆ cycleRows)) :
    edgeParityMap (fun row => (edges row).source)
      (fun row => (edges row).target)
        (rowSetBits cycleRows) = 0 := by
  have hcancel : first ∆ (first ∆ cycleRows) = cycleRows := by
    ext row
    simp only [Finset.mem_symmDiff]
    tauto
  simpa only [hcancel] using
    matchingSymmDiff_primalParity_zero edges first
      (first ∆ cycleRows) hfirst hflipped

/-- At any touched vertex, a matching-preserving toggle contains
exactly the old and new selected edge rows. -/
theorem matchingFlip_incident_iff_pair
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first cycleRows : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hflipped : IsPerfectSelection edges (first ∆ cycleRows))
    (vertex : Fin (2 * m)) (row : Fin e)
    (hincident : (edges row).Incident vertex) :
    row ∈ cycleRows ↔
      perfectEdgeAtVertex edges first hfirst vertex ≠
          perfectEdgeAtVertex edges (first ∆ cycleRows) hflipped vertex ∧
        (row = perfectEdgeAtVertex edges first hfirst vertex ∨
          row = perfectEdgeAtVertex edges (first ∆ cycleRows)
            hflipped vertex) := by
  have hcancel : first ∆ (first ∆ cycleRows) = cycleRows := by
    ext item
    simp only [Finset.mem_symmDiff]
    tauto
  conv_lhs => rw [← hcancel]
  exact mem_symmDiff_incident_iff
    edges first (first ∆ cycleRows) hfirst hflipped vertex row hincident

omit [Fintype V] in
/-- Incidence parity pulls back along an embedding of vertices,
provided the endpoints agree on the selected rows. Endpoints of
unselected rows may differ arbitrarily. -/
theorem edgeParityMap_rowSetBits_eq_zero_of_vertexEmbedding
    {W : Type*} [Fintype W] [DecidableEq W]
    (embedding : W ↪ V)
    (source target : E → V) (source' target' : E → W)
    (selected : Finset E)
    (hsource : ∀ row ∈ selected,
      embedding (source' row) = source row)
    (htarget : ∀ row ∈ selected,
      embedding (target' row) = target row)
    (hzero : edgeParityMap source target
      (rowSetBits selected) = 0) :
    edgeParityMap source' target' (rowSetBits selected) = 0 := by
  funext vertex
  have hvertex := congrFun hzero (embedding vertex)
  change (∑ row,
      endpointIncidence source target (embedding vertex) row *
        rowSetBits selected row) = 0 at hvertex
  change (∑ row,
      endpointIncidence source' target' vertex row *
        rowSetBits selected row) = 0
  rw [← hvertex]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hrow : row ∈ selected
  · have hs := hsource row hrow
    have ht := htarget row hrow
    simp only [endpointIncidence, ← hs, ← ht]
    simp only [embedding.injective.eq_iff]
  · simp [rowSetBits, hrow]

end
end SymPlGH.Algorithm.Pfaffian
