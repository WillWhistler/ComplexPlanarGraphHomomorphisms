module

public import SymPlGH.Bridge.Numeric.NumericUndirectedReachabilityCorrect
public import SymPlGH.Bridge.Numeric.NumericReachableMinimumProgram

/-!
# A costed minimum name for an undirected component

The bounded incidence scan supplies the complete component as a numeric
row. A source-paid framed minimum fold selects a valid connected vertex
whose ID is no larger than any other connected vertex. Relating this
minimum to another library's chosen root convention is a separate
comparison theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericUndirectedComponentRootProgram := natBitEncoding
abbrev NumericUndirectedComponentRootProgram.Row := listBitEncoding N_numericUndirectedComponentRootProgram
open NumericUndirectedComponentRootProgram
abbrev NumericUndirectedComponentRootProgram.Edge := prodBitEncoding N_numericUndirectedComponentRootProgram N_numericUndirectedComponentRootProgram
abbrev NumericUndirectedComponentRootProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedComponentRootProgram.Data := prodBitEncoding Edges Row
abbrev NumericUndirectedComponentRootProgram.Input := prodBitEncoding Data N_numericUndirectedComponentRootProgram

/-- Return the least reached numeric name after one physical scan per
vertex. This is a polynomial-time standard two-tape program. -/
noncomputable def numericUndirectedComponentRootProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × ℕ) ℕ
      Input N_numericUndirectedComponentRootProgram := by
  let start : Program _ _ Input N_numericUndirectedComponentRootProgram := projectSecond Data N_numericUndirectedComponentRootProgram
  exact numericReachedMinimumProgram.comp
    (start.fanout numericUndirectedReachabilityProgram)

/-- The component root program finds the root of the component of the start. -/
@[simp] theorem numericUndirectedComponentRootProgram_run
    (edges : List (ℕ × ℕ)) (vertices : List ℕ)
    (start : ℕ) :
    numericUndirectedComponentRootProgram.run
        ((edges, vertices), start) =
      (numericUndirectedReachabilityProgram.run
        ((edges, vertices), start)).foldl min start := by
  simp [numericUndirectedComponentRootProgram]

private theorem foldl_min_mem_or_seed
    (seed : ℕ) (values : List ℕ) :
    values.foldl min seed = seed ∨
      values.foldl min seed ∈ values := by
  induction values generalizing seed with
  | nil => exact Or.inl rfl
  | cons value rest ih =>
      simp only [List.foldl_cons]
      rcases ih (min seed value) with hseed | hrest
      · by_cases h : seed ≤ value
        · left
          simpa only [min_eq_left h] using hseed
        · right
          have hle : value ≤ seed := le_of_lt (Nat.lt_of_not_ge h)
          simpa only [List.mem_cons, min_eq_right hle]
            using Or.inl hseed
      · exact Or.inr (List.mem_cons_of_mem value hrest)

private theorem foldl_min_le_of_mem
    (seed : ℕ) (values : List ℕ) (value : ℕ)
    (hvalue : value ∈ values) :
    values.foldl min seed ≤ value := by
  induction values generalizing seed with
  | nil => simp at hvalue
  | cons head rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hvalue with rfl | hrest
      · exact (numericMinimumPrefix_le (min seed value) rest).trans
          (min_le_right seed value)
      · exact ih (min seed head) hrest

/-- The program returns an actual vertex of the start's component,
and its numeric ID is least among all vertices in that component. -/
theorem numericUndirectedComponentRootProgram_correct
    {n m : ℕ} (source target : Fin m → Fin n)
    (vertices : List ℕ) (hvertices : vertices.length = n)
    (start : Fin n) :
    let root := numericUndirectedComponentRootProgram.run
      ((numericUndirectedEdgeRows source target, vertices),
        start.val)
    (∃ chosen : Fin n,
      chosen.val = root ∧
        Relation.EqvGen (EndpointStep source target)
          start chosen) ∧
      (∀ vertex : Fin n,
        Relation.EqvGen (EndpointStep source target)
          start vertex → root ≤ vertex.val) := by
  let reached := numericUndirectedReachabilityProgram.run
    ((numericUndirectedEdgeRows source target, vertices),
      start.val)
  have hstart : start.val ∈ reached := by
    change start.val ∈ numericUndirectedReachabilityProgram.run
      ((numericUndirectedEdgeRows source target, vertices), start.val)
    rw [numericUndirectedReachabilityProgram_run, hvertices]
    exact numericUndirectedReachedAt_start_mem
      source target start n
  have hrootMem : reached.foldl min start.val ∈ reached :=
    (foldl_min_mem_or_seed start.val reached).elim
      (fun h => by rw [h]; exact hstart) id
  have hrootConnected :=
    numericUndirectedReachedAt_sound source target start n
      (reached.foldl min start.val) (by
        change reached.foldl min start.val ∈
          numericUndirectedReachabilityProgram.run
            ((numericUndirectedEdgeRows source target, vertices),
              start.val) at hrootMem
        rw [numericUndirectedReachabilityProgram_run,
          hvertices] at hrootMem
        exact hrootMem)
  rw [numericUndirectedComponentRootProgram_run]
  refine ⟨hrootConnected, ?_⟩
  intro vertex hconnected
  have hmem : vertex.val ∈ reached :=
    (numericUndirectedReachabilityProgram_connected
      source target vertices hvertices start vertex).mpr hconnected
  exact foldl_min_le_of_mem start.val reached vertex.val hmem

/-- The finite path solver's `first listed candidate` convention is
the least numeric vertex of the connected component when the candidate
row is `finRange`. -/
theorem componentRoot_finRange_le_of_connected
    {n m : ℕ} (source target : Fin m → Fin n)
    (start vertex : Fin n)
    (hconnected : Relation.EqvGen
      (EndpointStep source target) start vertex) :
    (componentRoot source target
      (List.finRange m) (List.finRange n)
      (by intro candidate; simp) start).val ≤ vertex.val := by
  let selected := componentRoot source target
    (List.finRange m) (List.finRange n)
    (by intro candidate; simp) start
  let predicate := componentRootPredicate source target
    (List.finRange m) start
  have hsome : (componentRootSearch source target
      (List.finRange m) (List.finRange n) start).isSome :=
    componentRootSearch_isSome source target
      (List.finRange m) (List.finRange n)
      (by intro candidate; simp) start
  have hfound :
      (List.finRange n).find? predicate = some selected := by
    change componentRootSearch source target
      (List.finRange m) (List.finRange n) start = some selected
    exact (Option.some_get hsome).symm
  change (List.ofFn (fun candidate : Fin n => candidate)).find?
      predicate = some selected at hfound
  obtain ⟨_, index, hindex, hbefore⟩ :=
    List.find?_ofFn_eq_some.mp hfound
  have hindex' : index = selected := hindex
  subst index
  have hvertex : predicate vertex = true := by
    exact (pathTableAt_isSome_iff_connected
      source target (List.finRange m)
      (by intro row; simp) vertex start).mpr hconnected.symm
  by_contra hnot
  have hlt : vertex < selected := Fin.lt_def.mpr
    (Nat.lt_of_not_ge hnot)
  exact hbefore vertex hlt hvertex

/-- The costed minimum-of-reached program and the semantic
component-root search choose the same numeric root on every finite
endpoint graph. -/
theorem numericUndirectedComponentRootProgram_eq_componentRoot
    {n m : ℕ} (source target : Fin m → Fin n)
    (vertices : List ℕ) (hvertices : vertices.length = n)
    (start : Fin n) :
    numericUndirectedComponentRootProgram.run
        ((numericUndirectedEdgeRows source target, vertices),
          start.val) =
      (componentRoot source target
        (List.finRange m) (List.finRange n)
        (by intro candidate; simp) start).val := by
  let selected := componentRoot source target
    (List.finRange m) (List.finRange n)
    (by intro candidate; simp) start
  obtain ⟨⟨chosen, hchosen, hconnected⟩, hleast⟩ :=
    numericUndirectedComponentRootProgram_correct
      source target vertices hvertices start
  have hselected : Relation.EqvGen
      (EndpointStep source target) start selected :=
    (componentRoot_connected source target
      (List.finRange m) (List.finRange n)
      (by intro row; simp)
      (by intro candidate; simp) start).symm
  have hfirst : chosen.val ≤ selected.val := by
    rw [hchosen]
    exact hleast selected hselected
  have hsecond : selected.val ≤ chosen.val :=
    componentRoot_finRange_le_of_connected
      source target start chosen hconnected
  exact hchosen.symm.trans (Nat.le_antisymm hfirst hsecond)

end SymPlGH.Bridge
