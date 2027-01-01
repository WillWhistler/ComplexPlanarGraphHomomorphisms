module

public import SymPlGH.Problem.Original.OriginalChildContour
public import SymPlGH.Problem.Numbered.NumberedRimCapMeasurements
public import SymPlGH.Problem.Placed.PlacedBodyTreeRead
public import SymPlGH.Problem.Selected.SelectedRibbonWinding

/-!
# Follow the full original rooted forest contour

Start at the measured gap of the root plate. Each original branch
replaces its own outgoing dart in that contour with the ordered
row at the head. The open labels at the end keep their original
names, including both ends of each unused parallel edge or loop.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlaneOrientation SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

abbrev MeasuredForestContour.Outgoing (v : V) := {a : Dart E // (G.dartPair a).1 = v}
open MeasuredForestContour

def MeasuredForestContour.capAt {v : V} (a : Outgoing (G := G) v) : C(I,Plane) :=
  (S a.val.1).capArc a.val.2

/-- The measured root row contains each of its original outgoing ports exactly. -/
theorem capRow_mem {v : V} (row : NumberedRimCapMeasure (C v).chart (capAt C S (v := v))) (a : Dart E) :
    a ∈ List.ofFn (fun i => (row.label i).val) ↔ (G.dartPair a).1 = v := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (row.label i).property
  · intro h
    obtain ⟨i,read⟩ := row.label.surjective ⟨a,h⟩
    exact List.mem_ofFn.mpr ⟨i,congrArg Subtype.val read⟩

/-- The selected root begins at the measured original gap. -/
def basedRootRim {v : V} (row : NumberedRimCapMeasure (C v).chart (capAt C S (v := v))) :
    BasedRimWord (originalDartCutPoint C) D.support (frontier (C v).disk)
      (roundRimPoint (C v).chart row.base) (List.ofFn (fun i => (row.label i).val)) := by
  let name : Fin (Nat.card (Outgoing (G := G) v)) → Dart E := fun i => (row.label i).val
  let word := List.ofFn name
  let index (i : Fin word.length) : Fin (Nat.card (Outgoing (G := G) v)) :=
    i.cast List.length_ofFn
  let time (i : Fin word.length) := row.centre (index i)
  let path : Path (roundRimPoint (C v).chart row.base) (roundRimPoint (C v).chart row.base) :=
    ⟨roundRimTraversal (C v).chart row.base,roundRimTraversal_zero _ _,roundRimTraversal_one _ _⟩
  refine ⟨path,roundRimTraversal_injOn_before_end _ _,roundRimTraversal_range _ _,
    time,fun _ _ prior => row.centres_ordered prior,fun i => row.centre_inside (index i),?_,?_⟩
  · intro i
    change roundRimTraversal (C v).chart row.base (row.centre (index i)) =
      originalDartCutPoint C ((List.ofFn name).get i)
    rw [← row.centreRead]
    change (S (name (index i)).1).capArc (name (index i)).2 half = _
    rw [show (List.ofFn name).get i = name (index i) from List.getElem_ofFn _]
    exact (S (name (index i)).1).capArc_half (name (index i)).2
  · have cutRead (a : Outgoing (G := G) v) :
        D.dartPath a.val ((C v).cut a) = originalDartCutPoint C a.val := by
      rcases a with ⟨a,h⟩
      subst v
      rfl
    rw [inter_comm,(C v).frontier_exact]
    apply Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      exact ⟨a.val,(capRow_mem C S row a.val).mpr a.property,(cutRead a).symm⟩
    · rintro _ ⟨a,live,rfl⟩
      let atV : Outgoing (G := G) v := ⟨a,(capRow_mem C S row a).mp live⟩
      exact ⟨atV,cutRead atV⟩

/-- The measured gap is away from every cap used in later grafts. -/
theorem basedRootRim_off_all_caps {v : V}
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (row : NumberedRimCapMeasure (C v).chart (capAt C S (v := v))) (d : Dart E) :
    roundRimPoint (C v).chart row.base ∉ range ((S d.1).capArc d.2) := by
  rintro ⟨t,hit⟩
  by_cases atV : (G.dartPair d).1 = v
  · obtain ⟨i,nam⟩ := row.label.surjective ⟨d,atV⟩
    have inCap : roundRimPoint (C v).chart row.base ∈ range (capAt C S (row.label i)) := by
      rw [nam]
      exact ⟨t,hit⟩
    obtain ⟨s,inside,read⟩ := row.rangeRead i inCap
    have onTime : Inside s := by
      change (0 : I) < s ∧ s < (1 : I)
      exact ⟨(show (0 : I) < row.first i from (row.firstInside i).1).trans_le inside.1,
        inside.2.trans_lt (show row.last i < (1 : I) from (row.lastInside i).2)⟩
    exact roundRimTraversal_off_base (C v).chart row.base onTime (read.trans (roundRimTraversal_zero _ _).symm)
  · have capRim := (S d.1).capArc_on_frontier d.2 t
    have here : roundRimPoint (C v).chart row.base ∈ frontier (C (G.dartPair d).1).disk :=
      hit ▸ capRim
    have closed := fun w : V => (homeomorphicClosedDisk_isCompact (C w).chart).isClosed
    exact Set.disjoint_left.mp (verticesApart atV) ((closed _).closure_subset here.1)
      ((closed _).closure_subset (roundRimPoint_frontier (C v).chart row.base).1)

private theorem sameDart_or_mate {a d : Dart E} (same : a.1 = d.1) :
    a = d ∨ a = (d.1,!d.2) := by
  rcases a with ⟨e,b⟩
  rcases d with ⟨f,c⟩
  change e = f at same
  subst f
  cases b <;> cases c
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem mate_tail (d : Dart E) : (G.dartPair (d.1,!d.2)).1 = (G.dartPair d).2 := by
  rcases d with ⟨e,s⟩
  cases s <;> rfl

/-- The sewn roster retains exactly the unused original ports. -/
theorem attach_roster {F : SelectedSubgraph G} {d : Dart E}
    (tail : (G.dartPair d).1 ∈ F.vertices) (head : (G.dartPair d).2 ∉ F.vertices)
    (front child back : List (Dart E))
    (distinct : (front ++ d :: back).Nodup)
    (oldNames : ∀ a, a ∈ front ++ d :: back ↔ (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges)
    (childNames : ∀ a, a ∈ child ↔ (G.dartPair a).1 = (G.dartPair d).2 ∧ a ≠ (d.1,!d.2)) :
    ∀ a, a ∈ front ++ (child ++ back) ↔
      (G.dartPair a).1 ∈ (F.attachOccurrence d.1).vertices ∧ a.1 ∉ (F.attachOccurrence d.1).edges := by
  have oldParts (a : Dart E) :
      (a ∈ front ∨ a ∈ back) ↔ (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges ∧ a.1 ≠ d.1 := by
    constructor
    · intro earlier
      have inOld : a ∈ front ++ d :: back := List.mem_append.mpr
        (earlier.imp id (List.mem_cons_of_mem d))
      obtain ⟨atOld,openOld⟩ := (oldNames a).mp inOld
      refine ⟨atOld,openOld,?_⟩
      intro same
      rcases sameDart_or_mate same with isDart | isMate
      · subst a
        obtain ⟨_,tailDistinct,apart⟩ := List.nodup_append.mp distinct
        rcases earlier with inFront | inBack
        · exact apart d inFront d (List.mem_cons_self ..) rfl
        · exact (List.nodup_cons.mp tailDistinct).1 inBack
      · subst a
        exact head (mate_tail (G := G) d ▸ atOld)
    · rintro ⟨atOld,openOld,away⟩
      rcases List.mem_append.mp ((oldNames a).mpr ⟨atOld,openOld⟩) with inFront | inTail
      · exact Or.inl inFront
      · exact Or.inr ((List.mem_cons.mp inTail).resolve_left (fun h => away (congrArg Prod.fst h)))
  have newParts (a : Dart E) :
      a ∈ child ↔ (G.dartPair a).1 = (G.dartPair d).2 ∧ a.1 ∉ F.edges ∧ a.1 ≠ d.1 := by
    rw [childNames]
    constructor
    · rintro ⟨atHead,away⟩
      have prior : a.1 ∉ F.edges := by
        intro present
        apply head
        rw [← atHead]
        rcases a with ⟨e,s⟩
        cases s
        · exact F.target_mem e present
        · exact F.source_mem e present
      refine ⟨atHead,prior,?_⟩
      intro same
      rcases sameDart_or_mate same with rfl | rfl
      · exact head (atHead ▸ tail)
      · exact away rfl
    · rintro ⟨atHead,_,away⟩
      refine ⟨atHead,fun h => ?_⟩
      have read := congrArg (fun a : Dart E => a.1) h
      exact away read
  intro a
  rw [F.attachOccurrence_vertices_at_head d tail]
  change a ∈ front ++ (child ++ back) ↔
    (G.dartPair a).1 ∈ F.vertices ∪ {(G.dartPair d).2} ∧ a.1 ∉ Insert.insert d.1 F.edges
  simp only [List.mem_append,mem_union,mem_singleton_iff,mem_insert_iff,not_or]
  have logical : (a ∈ front ∨ a ∈ child ∨ a ∈ back) ↔ ((a ∈ front ∨ a ∈ back) ∨ a ∈ child) := by tauto
  rw [logical,oldParts,newParts]
  tauto

private theorem contourLength {base : Plane} {rim : Set Plane} {word : List (Dart E)}
    (W : BasedRimWord (originalDartCutPoint C) D.support rim base word) (F : SelectedSubgraph G)
    (names : ∀ a, a ∈ word ↔ (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges) :
    word.length = Nat.card {a : Dart E // (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges} := by
  let pick (i : Fin word.length) : {a : Dart E // (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges} :=
    ⟨word.get i,(names _).mp (List.get_mem _ _)⟩
  have injective : Function.Injective pick :=
    fun _ _ h => (List.nodup_iff_injective_get.mp W.nodup) (congrArg Subtype.val h)
  have onto : Function.Surjective pick := by
    intro a
    obtain ⟨i,read⟩ := List.mem_iff_get.mp ((names a.val).mpr a.property)
    exact ⟨i,Subtype.ext read⟩
  simpa only [Nat.card_fin] using Nat.card_congr (Equiv.ofBijective pick ⟨injective,onto⟩)

end PlanarHom.MultiGraph.PlaneDrawing
