module

public import SymPlGH.Paper.Witnesses.PinnedShoreProgram

/-!
# Correctness of the machine for pinned inputs with shores

Pinned one-face evaluation of sorted sheets, for the one-face theorem of Section 48. On the raw
record of a pinned input with
shores the side table reads the side `not shore` of every vertex
(`lookup_sideTable`), the side lists are the increasing lists of the two shores
(`sideList_false`, `sideList_true`), and with a proper shore the computed code
is the numbered two-sorted graph (`numericCode_raw`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.PlanarityParitySolver
open scoped BigOperators

variable {l r : ℕ}

theorem lookup_assignment_of_mem (xs : List (ℕ × Bool)) (k : ℕ) (b : Bool)
    (hnd : (xs.map Prod.fst).Nodup) (hm : (k, b) ∈ xs) : lookup xs k = b := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    obtain ⟨u, c⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [lookup]
    rcases List.mem_cons.mp hm with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · have hk : k ≠ u := by
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨(k, b), h, rfl⟩)
      simp only [hk, ite_false]
      exact ih hnd.2 h

variable (si : PinnedShoreInput l r)

theorem sideTable_shorePairs :
    sideTable (shorePairs si.shore) = List.ofFn fun v => (v.val, si.side v) := by
  unfold sideTable shorePairs PinnedShoreInput.side
  rw [List.map_ofFn]
  congr 1
  funext v
  simp only [Function.comp_apply]
  cases si.shore v <;> simp

theorem lookup_sideTable (v : Fin si.input.graph.vertices) :
    lookup (sideTable (shorePairs si.shore)) v.val = si.side v := by
  rw [sideTable_shorePairs]
  apply lookup_assignment_of_mem
  · rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr fun a b h => Fin.ext h
  · exact List.mem_ofFn.mpr ⟨v, rfl⟩

theorem shorePairs_length : (shorePairs si.shore).length = si.input.graph.vertices :=
  List.length_ofFn

theorem sideList_false :
    sideList (shorePairs si.shore).length (sideTable (shorePairs si.shore)) false =
      ((leftVertexSet si.input.planeGraph si.side).sort (· ≤ ·)).map Fin.val := by
  unfold sideList
  rw [shorePairs_length, range_filter_eq_finset_sort_map]
  congr 2
  apply Finset.filter_congr
  intro v _
  rw [lookup_sideTable]
  cases si.side v <;> simp

theorem sideList_true :
    sideList (shorePairs si.shore).length (sideTable (shorePairs si.shore)) true =
      (((leftVertexSet si.input.planeGraph si.side)ᶜ).sort (· ≤ ·)).map Fin.val := by
  unfold sideList
  rw [shorePairs_length, range_filter_eq_finset_sort_map]
  congr 2
  unfold leftVertexSet
  rw [Finset.compl_filter]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lookup_sideTable]
  cases si.side v <;> simp

variable (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore)

/-- **The computed code is the numbered graph**: with a proper shore, the
numeric code of the raw record is the two-sorted graph numbered by shores. -/
theorem numericCode_raw : numericCode si.raw = (si.twoSorted hs).val := by
  change numericCode si.raw = numberedCode si.input.planeGraph si.side
  unfold numericCode numberedCode PinnedShoreInput.raw
  simp only
  have hproper := si.is_proper_side hs
  rw [SymPlGH.TwoSorted.GraphCode.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [sideList_false, List.length_map, Finset.length_sort]
    rfl
  · rw [sideList_true, List.length_map, Finset.length_sort]
    rfl
  · unfold sideContext
    rw [sideList_false, sideList_true]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hi : i < si.input.graph.edges.length := by simpa using h1
    let e : Fin si.input.graph.edges.length := ⟨i, hi⟩
    have hsrc : (si.input.planeGraph.val.toGraph
        (Classical.choose si.input.planeGraph.property)).src e =
        ⟨(si.input.graph.edges[i]'hi).1, (si.input.valid e).1⟩ := rfl
    have hdst : (si.input.planeGraph.val.toGraph
        (Classical.choose si.input.planeGraph.property)).dst e =
        ⟨(si.input.graph.edges[i]'hi).2, (si.input.valid e).2⟩ := rfl
    have hne := hproper e
    change si.side ((si.input.planeGraph.val.toGraph _).src e) ≠
      si.side ((si.input.planeGraph.val.toGraph _).dst e) at hne
    rw [hsrc, hdst] at hne
    unfold bipartiteNumberEdge
    simp only
    rw [show lookup (sideTable (shorePairs si.shore)) (si.input.graph.edges[i]'hi).1 =
      si.side ⟨(si.input.graph.edges[i]'hi).1, (si.input.valid e).1⟩ from
        lookup_sideTable si ⟨_, (si.input.valid e).1⟩]
    unfold orientedGraph edgeFlip MultiGraph.reorient
    simp only [PlanarCounting.Statement.GraphCode.toGraph, List.get_eq_getElem]
    by_cases hS : si.side ⟨(si.input.graph.edges[i]'hi).1, (si.input.valid e).1⟩ = true
    · have hD : si.side ⟨(si.input.graph.edges[i]'hi).2, (si.input.valid e).2⟩ = false := by
        cases h : si.side ⟨(si.input.graph.edges[i]'hi).2, (si.input.valid e).2⟩ <;> simp_all
      simp only [hS, ite_true]
      rw [leftTagNumber_eq_vertexList_idxOf _ _ _ hD, rightTagNumber_eq_vertexList_idxOf _ _ _ hS]
    · have hS' : si.side ⟨(si.input.graph.edges[i]'hi).1, (si.input.valid e).1⟩ = false := by
        simpa using hS
      have hD : si.side ⟨(si.input.graph.edges[i]'hi).2, (si.input.valid e).2⟩ = true := by
        cases h : si.side ⟨(si.input.graph.edges[i]'hi).2, (si.input.valid e).2⟩ <;> simp_all
      simp only [hS', Bool.false_eq_true, ite_false]
      rw [leftTagNumber_eq_vertexList_idxOf _ _ _ hS', rightTagNumber_eq_vertexList_idxOf _ _ _ hD]

/-! ### The rows and the tests -/

section Rows

variable (si : PinnedShoreInput l r)

theorem pinColours_pinPairs (v : Fin si.input.graph.vertices) :
    pinColours si.input.pinPairs v.val =
      (si.input.pins.filter fun p => decide (p.1 = v)).map fun p => p.2.val := by
  unfold pinColours PinnedFaceInput.pinPairs
  rw [List.filter_map, List.map_map]
  congr 1

theorem take_pinColours (v : Fin si.input.graph.vertices) :
    (pinColours si.input.pinPairs v.val).take 1 = ((si.input.firstPin v).map Fin.val).toList := by
  rw [List.take_one, pinColours_pinPairs, List.head?_map, List.head?_filter]
  unfold PinnedFaceInput.firstPin
  rw [Option.map_map]
  rfl

theorem isLeftColour_eq (c : Fin (l + r)) : isLeftColour c = decide (c.val < l) := by
  induction c using Fin.addCases with
  | left x => simp [isLeftColour]
  | right y => simp [isLeftColour]

theorem leftRow_raw (w : {v // si.shore v = true}) :
    leftRow (l := l) (pinColours si.input.pinPairs w.1.val) =
        (si.leftPin w).toList.map Fin.val := by
  unfold leftRow PinnedShoreInput.leftPin
  rw [take_pinColours]
  cases si.input.firstPin w.1 with
  | none => rfl
  | some c =>
    induction c using Fin.addCases with
    | left x => simp
    | right y => simp

theorem rightRow_raw (w : {v // si.shore v = false}) :
    rightRow (l := l) (pinColours si.input.pinPairs w.1.val) =
        (si.rightPin w).toList.map Fin.val := by
  unfold rightRow PinnedShoreInput.rightPin
  rw [take_pinColours]
  cases si.input.firstPin w.1 with
  | none => rfl
  | some c =>
    induction c using Fin.addCases with
    | left x => simp
    | right y => simp

theorem leftEquiv_get (k : Fin (leftVertexCount si.input.planeGraph si.side)) :
    (si.leftEquiv k).1 = ((leftVertexSet si.input.planeGraph si.side).sort (· ≤ ·))[k.val]'(by
      rw [Finset.length_sort]; exact k.isLt) := by
  exact (Finset.coe_orderIsoOfFin_apply _ rfl k).trans (Finset.orderEmbOfFin_apply _ rfl k)

theorem rightEquiv_get (k : Fin (rightVertexCount si.input.planeGraph si.side)) :
    (si.rightEquiv k).1 = (((leftVertexSet si.input.planeGraph si.side)ᶜ).sort (· ≤ ·))[k.val]'(by
      rw [Finset.length_sort]; exact k.isLt) := by
  exact (Finset.coe_orderIsoOfFin_apply _ rfl k).trans (Finset.orderEmbOfFin_apply _ rfl k)

variable {F : ExactFieldPresentation} {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
variable (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore)

/-- **The computed rows are the mark rows of the pinned input.** -/
theorem rowsOf_raw : rowsOf (l := l) si.raw = ((si.toPinned D hs).val.publicRecord).2 := by
  unfold rowsOf PinnedShoreInput.raw FieldedInput.publicRecord
  simp only
  rw [sideList_false, sideList_true]
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem (by simp [Finset.length_sort]; rfl)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hk : i < leftVertexCount si.input.planeGraph si.side := by
      simpa [Finset.length_sort, leftVertexCount] using h1
    rw [← leftEquiv_get si ⟨i, hk⟩, leftRow_raw]
    change _ = (((si.leftPin (si.leftEquiv ⟨i, hk⟩)).toList.map _).map Fin.val)
    rw [List.map_map]
    rfl
  · apply List.ext_getElem (by simp [Finset.length_sort]; rfl)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hk : i < rightVertexCount si.input.planeGraph si.side := by
      simpa [Finset.length_sort, rightVertexCount] using h1
    rw [← rightEquiv_get si ⟨i, hk⟩, rightRow_raw]
    change _ = (((si.rightPin (si.rightEquiv ⟨i, hk⟩)).toList.map _).map Fin.val)
    rw [List.map_map]
    rfl

end Rows

/-! ### The tests -/

section Tests

variable (si : PinnedShoreInput l r)

theorem head?_pinColours (v : Fin si.input.graph.vertices) :
    (pinColours si.input.pinPairs v.val).head? = (si.input.firstPin v).map Fin.val := by
  rw [pinColours_pinPairs, List.head?_map, List.head?_filter]
  unfold PinnedFaceInput.firstPin
  rw [Option.map_map]
  rfl

theorem lookup_raw (v : Fin si.input.graph.vertices) :
    lookup (sideTable si.raw.2.2) v.val = !si.shore v :=
  lookup_sideTable si v

theorem badEdges_raw :
    badEdges si.raw = [] ↔ IsProperShore (codeGraph si.input.graph si.input.valid) si.shore := by
  unfold badEdges
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h e he
    have hm := h (si.input.graph.edges.get e) (List.get_mem _ _)
    have h1 := lookup_raw si ⟨(si.input.graph.edges.get e).1, (si.input.valid e).1⟩
    have h2 := lookup_raw si ⟨(si.input.graph.edges.get e).2, (si.input.valid e).2⟩
    change ¬ (lookup (sideTable si.raw.2.2) (si.input.graph.edges.get e).1 ==
      lookup (sideTable si.raw.2.2) (si.input.graph.edges.get e).2) = true at hm
    rw [h1, h2] at hm
    apply hm
    have he' : si.shore ⟨(si.input.graph.edges.get e).1, (si.input.valid e).1⟩ =
        si.shore ⟨(si.input.graph.edges.get e).2, (si.input.valid e).2⟩ := he
    rw [he']
    simp
  · intro h x hx
    obtain ⟨e, rfl⟩ := List.get_of_mem hx
    have h1 := lookup_raw si ⟨(si.input.graph.edges.get e).1, (si.input.valid e).1⟩
    have h2 := lookup_raw si ⟨(si.input.graph.edges.get e).2, (si.input.valid e).2⟩
    change ¬ (lookup (sideTable si.raw.2.2) (si.input.graph.edges.get e).1 ==
      lookup (sideTable si.raw.2.2) (si.input.graph.edges.get e).2) = true
    rw [h1, h2]
    have := h e
    intro hb
    apply this
    have hb' : si.shore ⟨(si.input.graph.edges.get e).1, (si.input.valid e).1⟩ =
        si.shore ⟨(si.input.graph.edges.get e).2, (si.input.valid e).2⟩ := by simpa using hb
    exact hb'

theorem badPins_raw :
    badPins (l := l) si.raw = [] ↔ ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1 := by
  unfold badPins PinnedShoreInput.raw PinnedFaceInput.pinPairs
  rw [List.filter_eq_nil_iff, List.forall_mem_map]
  refine forall₂_congr fun p _ => ?_
  have h1 : lookup (sideTable (shorePairs si.shore)) p.1.val = !si.shore p.1 :=
    lookup_sideTable si p.1
  simp only [h1, isLeftColour_eq]
  cases si.shore p.1 <;> cases decide (p.2.val < l) <;> simp

theorem clashPins_raw : clashPins si.raw = [] ↔ si.input.PinsAgree := by
  unfold clashPins PinnedShoreInput.raw
  rw [List.filter_eq_nil_iff]
  unfold PinnedFaceInput.pinPairs
  rw [List.forall_mem_map]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
  constructor
  · intro h p hp p' hp' he
    have a := h p hp
    have b := h p' hp'
    rw [he] at a
    exact Fin.ext (a.symm.trans b)
  · intro h p hp
    show (pinColours si.input.pinPairs p.1.val).headD 0 = p.2.val
    rw [List.headD_eq_head?_getD, head?_pinColours, si.input.firstPin_of_mem h hp]
    rfl

/-- **The tests of the machine**: the shore is proper, every pin names a colour
of the shore of its vertex, and the pins agree. -/
theorem validTest_raw :
    validTest (l := l) si.raw = true ↔
      IsProperShore (codeGraph si.input.graph si.input.valid) si.shore ∧
        (∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1) ∧ si.input.PinsAgree := by
  unfold validTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, badEdges_raw, badPins_raw, clashPins_raw,
      and_assoc]

end Tests

end SymPlGH.Paper.Witnesses
