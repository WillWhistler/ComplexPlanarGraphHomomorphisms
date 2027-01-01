module

public import SymPlGH.Problem.Rooted.RootedTreeAssembly
public import PlanarHom.OccurrenceKasteleynTreePortWords
public import PlanarHom.RootedOccurrenceTreeBoundaryLabels

/-!
# The node expansion of the geometric contour

The child replacement in an actual rotation row agrees with the
word defined by the geometric fan chart. At a branch, the first
port is the incoming occurrence and is retained before the others.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.RootedOccurrenceTree PlanarHom.PlanarityLRRealization
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : MultiGraph V E}

/-- The darts of a row after the parent dart, cyclically. -/
def afterParentDarts {A : Type} [DecidableEq A] (row : List A) (parent : A) : List A :=
  row.drop (row.idxOf parent+1) ++ row.take (row.idxOf parent)

/-- The parent followed by the darts after it is a permutation of the row. -/
theorem parentCons_perm_row {A : Type} [DecidableEq A] (row : List A) (parent : A)
    (present : parent ∈ row) : (parent :: afterParentDarts row parent).Perm row := by
  have index := List.idxOf_lt_length_iff.mpr present
  have split := List.take_append_drop (row.idxOf parent) row
  rw [List.drop_eq_getElem_cons index,List.getElem_idxOf index] at split
  have perm : (parent :: afterParentDarts row parent).Perm
      (row.take (row.idxOf parent) ++ parent :: row.drop (row.idxOf parent+1)) :=
    (List.perm_append_comm :
      ((parent :: row.drop (row.idxOf parent+1)) ++ row.take (row.idxOf parent)).Perm _)
  simpa only [split] using perm

private theorem flatMap_afterParentDarts {A B : Type} [DecidableEq A]
    (row : List A) (parent : A) (block : A → List B) :
    (afterParentDarts row parent).flatMap block = afterParentInputs row parent block := by
  simp only [afterParentDarts,afterParentInputs,List.flatMap_append]

/-- The complete contour words of the children. -/
def completeChildWords (children : List (E × RootedOccurrenceTree V E))
    (words : ∀ c ∈ children, List (Dart E)) (c : E × RootedOccurrenceTree V E) :
    List (Dart E) := if h : c ∈ children then words c h else []

omit [Fintype V] [Fintype E] in
/-- For a child in the list, the complete child word is its given word. -/
theorem completeChildWords_mem (children : List (E × RootedOccurrenceTree V E))
    (words : ∀ c ∈ children, List (Dart E)) (c : E × RootedOccurrenceTree V E)
    (hc : c ∈ children) : completeChildWords children words c = words c hc := by
  simp [completeChildWords,hc]

omit [Fintype V] [Fintype E] in
private theorem childContourBlock_eq_wordBlock {v : V}
    (children : List (E × RootedOccurrenceTree V E)) (valid : (node v children).Valid G)
    (words : ∀ c ∈ children, List (Dart E)) (a : HostDart G v) (omitted : Option E)
    (kept : omitted ≠ some a.val.1) :
    childContourBlock children (completeChildWords children words) a.val =
      childWordBlock children words omitted a := by
  simp only [childWordBlock,ite_eq_right kept]
  by_cases present : ∃ t, (a.val.1,t) ∈ children
  · let c := (a.val.1,Classical.choose present)
    have member : c ∈ children := Classical.choose_spec present
    rw [childContourBlock_of_member children (completeChildWords children words)
      (child_edges_nodup valid) a.val c member rfl,completeChildWords_mem _ _ c member]
    rw [dite_eq_left present]
  · rw [dite_eq_right present]
    apply childContourBlock_absent
    rintro ⟨e,T⟩ here same
    exact present ⟨T,by simpa only [same] using here⟩

variable {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {positive : Bool}
variable {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
variable (charts : ∀ v, HostFanChart F v)

/-- For a valid tree rooted at `v`, expanding the dart row of the chart at `v` by the child words
    gives the root word expansion. -/
theorem rootContourExpansion_eq (v : V) (children : List (E × RootedOccurrenceTree V E))
    (valid : (node v children).Valid G) (words : ∀ c ∈ children, List (Dart E)) :
    childContourExpansion children (completeChildWords children words) (charts v).dartRow =
      rootWordExpansion charts v children words := by
  unfold childContourExpansion HostFanChart.dartRow rootWordExpansion
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  exact childContourBlock_eq_wordBlock children valid words a none (by simp)

omit [DecidableEq E] in
def fanDartDecidableEq (v : V) : DecidableEq (HostDart G v) := by
  letI : DecidableEq E := Classical.decEq E
  infer_instance

omit [DecidableEq E] in
/-- Cut the host row at its incoming occurrence, keeping the
occurrence first for its later tree join. -/
def branchHostRow (v : V) (parent : E) (target : G.dst parent = v) : List (HostDart G v) := by
  letI := fanDartDecidableEq (G := G) v
  let root : HostDart G v := ⟨(parent,false),target⟩
  exact root :: afterParentDarts (charts v).row root

omit [DecidableEq E] in
/-- The branch host row is a permutation of the row of the vertex chart. -/
theorem branchHostRow_perm (v : V) (parent : E) (target : G.dst parent = v) :
    (branchHostRow charts v parent target).Perm (charts v).row := by
  exact @parentCons_perm_row _ (fanDartDecidableEq (G := G) v)
    _ _ ((charts v).mem_row _)

omit [DecidableEq E] in
/-- The branch tail darts avoid the selected darts. -/
theorem branchTailDarts_away (v : V) (parent : E) (target : G.dst parent = v)
    (source : G.src parent ≠ v) (a : HostDart G v)
    (mem : a ∈ (branchHostRow charts v parent target).tail) : a.val.1 ≠ parent := by
  let root : HostDart G v := ⟨(parent,false),target⟩
  let tail := @afterParentDarts _ (fanDartDecidableEq (G := G) v) (charts v).row root
  have noRepeat : root ∉ tail := by
    have clean := (branchHostRow_perm charts v parent target).nodup_iff.mpr (charts v).row_nodup
    exact (List.nodup_cons.mp clean).1
  obtain ⟨⟨e,flag⟩,host⟩ := a
  intro same
  change e = parent at same
  subst e
  cases flag
  · exact noRepeat mem
  · exact source host

/-- For a valid branch at `v` whose parent edge is not a loop, expanding the host row without its
    first dart by the child words gives the node word expansion. -/
theorem branchResidualExpansion_eq (v : V)
    (children : List (E × RootedOccurrenceTree V E)) (valid : (node v children).Valid G)
    (words : ∀ c ∈ children, List (Dart E)) (parent : E) (target : G.dst parent = v)
    (source : G.src parent ≠ v) :
    childContourExpansion children (completeChildWords children words)
        ((branchHostRow charts v parent target).tail.map Subtype.val) =
    nodeWordExpansion charts v children words parent target
    := by
  unfold childContourExpansion
  rw [List.flatMap_map]
  let parentDart : HostDart G v := ⟨(parent,false),target⟩
  let eqDart := fanDartDecidableEq (G := G) v
  let rotated := @afterParentDarts _ eqDart (charts v).row parentDart
  change List.flatMap _ rotated =
    @afterParentInputs _ _ eqDart (charts v).row parentDart _
  rw [← @flatMap_afterParentDarts _ _ eqDart]
  apply List.flatMap_congr
  intro a ha
  exact childContourBlock_eq_wordBlock children valid words a (some parent)
    (fun h => branchTailDarts_away charts v parent target source a ha (Option.some.inj h).symm)

/-- For a valid branch at `v` entered by `parent` from outside, expanding the branch host row by
    the child words gives the backward parent dart followed by the node word expansion. -/
theorem branchContourExpansion_eq (v : V) (children : List (E × RootedOccurrenceTree V E))
    (valid : (node v children).Valid G) (words : ∀ c ∈ children, List (Dart E))
    (parent : E) (target : G.dst parent = v) (external : G.src parent ∉ (node v children).vertices) :
    childContourExpansion children (completeChildWords children words)
        ((branchHostRow charts v parent target).map Subtype.val) =
      (parent,false) :: nodeWordExpansion charts v children words parent target := by
  have source : G.src parent ≠ v :=
    fun same => external (same.symm ▸ (node v children).root_mem_vertices)
  change childContourExpansion children (completeChildWords children words)
    ((parent,false) :: (branchHostRow charts v parent target).tail.map Subtype.val) = _
  change childContourBlock children (completeChildWords children words) (parent,false) ++
    childContourExpansion children (completeChildWords children words)
      ((branchHostRow charts v parent target).tail.map Subtype.val) = _
  rw [childContourBlock_absent children (completeChildWords children words) (parent,false)
    (fun c hc => Ne.symm (child_edge_ne_external_parent valid parent external c hc)),
    branchResidualExpansion_eq charts v children valid words parent target source]
  rfl

end SymPlGH
