module

public import SymPlGH.Problem.OrientedMeasuredBodyGraft
public import SymPlGH.Problem.Measured.MeasuredForestContour
public import SymPlGH.Problem.Numbered.NumberedBodyForestChoice
public import SymPlGH.Problem.Rooted.RootedBodyRosterProgram

/-!
# Follow the generated original forest in the literal drawing

Every paid edit uses the first eligible original dart in the
current word. Its head is fresh. The measured successor from
the same strip proves that the emitted splice is the physical
one, and the same chosen root gap is kept to the end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Set unitInterval PlanarHom PlanarHom.MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing
open PlanarityLRRealization PlaneOrientation SymPlGH.Source
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

private theorem reachable_of_inclusion {F T : SelectedSubgraph G}
    (sites : F.vertices ⊆ T.vertices) (edges : F.edges ⊆ T.edges)
    {u v : V} (path : F.Reachable u v) : T.Reachable u v := by
  induction path with
  | refl v h => exact .refl v (sites h)
  | forward e h => exact .forward e (edges h)
  | backward e h => exact .backward e (edges h)
  | trans _ _ first second => exact first.trans second

private theorem reachable_symm {T : SelectedSubgraph G} {u v : V}
    (path : T.Reachable u v) : T.Reachable v u := by
  induction path with
  | refl v live => exact .refl v live
  | forward e live => exact .backward e live
  | backward e live => exact .forward e live
  | trans _ _ first second => exact second.trans first

private theorem selected_of_completeEdges {F T : SelectedSubgraph G}
    (sites : F.vertices ⊆ T.vertices) (edges : F.edges ⊆ T.edges) (complete : T.edges ⊆ F.edges)
    (root : V) (live : root ∈ F.vertices) (spans : ∀ v ∈ T.vertices, T.Reachable root v) : F = T := by
  have vertices : F.vertices = T.vertices := Subset.antisymm sites (by
    intro v atV
    have follow {x y : V} (p : T.Reachable x y) : x ∈ F.vertices → y ∈ F.vertices := by
      induction p with
      | refl _ _ => exact id
      | forward e h => exact fun _ => F.target_mem e (complete h)
      | backward e h => exact fun _ => F.source_mem e (complete h)
      | trans _ _ first second => exact second ∘ first
    exact follow (spans v atV) live)
  have occurrences := Subset.antisymm edges complete
  cases F
  cases T
  cases vertices
  cases occurrences
  rfl

private theorem grow_remaining_length [DecidableEq E] (selected : List E) (distinct : selected.Nodup)
    (F : SelectedSubgraph G) (e : E) (visible : e ∈ selected) (unused : e ∉ F.edges) :
    (selected.filter (fun f => decide (f ∉ (F.attachOccurrence e).edges))).length + 1 =
      (selected.filter (fun f => decide (f ∉ F.edges))).length := by
  classical
  let left := selected.filter (fun f => decide (f ∉ F.edges))
  have inLeft : e ∈ left := List.mem_filter.mpr ⟨visible,decide_eq_true unused⟩
  have reshape : selected.filter (fun f => decide (f ∉ (F.attachOccurrence e).edges)) = left.erase e := by
    rw [(distinct.filter _).erase_eq_filter]
    rw [List.filter_filter]
    apply congrArg (fun test => selected.filter test)
    funext f
    simp only [SelectedSubgraph.attachOccurrence,mem_insert_iff,not_or]
    by_cases equal : f = e <;> by_cases old : f ∈ F.edges <;> simp [equal,old]
  rw [reshape,List.length_erase_of_mem inLeft]
  have pos : 0 < left.length := List.length_pos_iff.mpr (List.ne_nil_of_mem inLeft)
  change left.length - 1 + 1 = left.length
  omega

variable [DecidableEq E]

/-- Each generated forest edit contracts the indicated original cap
and reads the same placed head along its printed successor. -/
inductive NumberedBodyGraftTrace (number : E ↪ ℕ) (original : RotationRows G)
    (T : SelectedSubgraph G) :
    SelectedSubgraph G → List (Dart E) → List BodyEdit → List (Dart E) → Prop
  | done (final : List (Dart E)) : NumberedBodyGraftTrace number original T T final [] final
  | graft (part : SelectedSubgraph G) (d : Dart E) (chosen : d.1 ∈ T.edges)
      (tail : (G.dartPair d).1 ∈ part.vertices) (head : (G.dartPair d).2 ∉ part.vertices)
      (front child back : List (Dart E)) (branch : OriginalRibbonBranch C S d child)
      (successor : ((d.1,!d.2) :: child).formPerm = (original.row (G.dartPair d).2).formPerm)
      {history : List BodyEdit} {final : List (Dart E)}
      (later : NumberedBodyGraftTrace number original T (part.attachOccurrence d.1)
        (front ++ (child ++ back)) history final) :
      NumberedBodyGraftTrace number original T part (front ++ d :: back)
        ((front.length,1,child.map (bodyPortNumber number)) :: history) final

variable [Finite V] [Finite E]

/-- The original forest roster and semantic state follow the actual
grafts selected by the paid first-choice scan. -/
theorem exists_generatedMeasuredForestContour_with
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (stripSupport : ∀ e, D.support ∩ (S e).closedStrip = range (edgeCorePath C e))
    (T : SelectedSubgraph G) (root : V) (rootLive : root ∈ T.vertices)
    (forest : NamedEdgeForest G.src G.dst T.edges)
    (spans : ∀ v ∈ T.vertices, T.Reachable root v)
    (number : E ↪ ℕ) (original : RotationRows G) (vertices : List V) (unique : vertices.Nodup)
    (allOwners : ∀ v ∈ T.vertices, v ∈ vertices)
    (selected : List E) (distinct : selected.Nodup) (selection : ∀ e, e ∈ selected ↔ e ∈ T.edges)
    (rows : ∀ v, NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))
    (printed : ∀ v ∈ T.vertices, original.row v ~r List.ofFn (fun i => ((rows v).label i).val))
    (coherent : ∀ v ∈ T.vertices, planeSign (C v).chart = planeSign (C root).chart)
    (initial : NumberedRimCapMeasure (C root).chart (outgoingRibbonCap S root))
    (P : SelectedSubgraph G → List (Dart E) → Prop)
    (start : P (SelectedSubgraph.singletonOwner root) (List.ofFn (fun i => (initial.label i).val)))
    (graft : ∀ F : SelectedSubgraph G, F.vertices ⊆ T.vertices → F.edges ⊆ T.edges →
      ∀ d : Dart E, d.1 ∈ T.edges → (G.dartPair d).1 ∈ F.vertices → (G.dartPair d).2 ∉ F.vertices →
      ∀ front child back : List (Dart E), OriginalRibbonBranch C S d child →
        (∀ a, a ∈ front ++ (child ++ back) ↔ (G.dartPair a).1 ∈ (F.attachOccurrence d.1).vertices ∧
          a.1 ∉ (F.attachOccurrence d.1).edges) →
        P F (front ++ d :: back) → P (F.attachOccurrence d.1) (front ++ (child ++ back))) :
    let rootRow := List.ofFn (fun i => (initial.label i).val)
    let context := (selected.map number,numberedBodyRotations number original vertices)
    let computed := numberedBodyForestRoster (context,rootRow.map (bodyPortNumber number))
    ∃ (H : Plane ≃ₜ Plane) (word : List (Dart E))
      (W : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk H))
        (roundRimPoint (C root).chart initial.base) word),
      homeomorphicClosedDisk H = selectedRibbon C S T ∧
      (∀ a, a ∈ word ↔ (G.dartPair a).1 ∈ T.vertices ∧ a.1 ∉ T.edges) ∧
      (∀ a, rootRow.head? = some a → a.1 ∉ T.edges → word.head? = some a) ∧
      W.HasWinding (planeSign (C root).chart) ∧ P T word ∧
      computed.1 = word.map (bodyPortNumber number) ∧
      NumberedBodyGraftTrace C S number original T (SelectedSubgraph.singletonOwner root) rootRow computed.2 word := by
  classical
  dsimp only
  let context := (selected.map number,numberedBodyRotations number original vertices)
  let initialWord := List.ofFn (fun i => (initial.label i).val)
  let base := roundRimPoint (C root).chart initial.base
  let sign := planeSign (C root).chart
  let port := bodyPortNumber number
  have avoid (d : Dart E) : base ∉ range ((S d.1).capArc d.2) :=
    basedRootRim_off_all_caps C S verticesApart initial d
  let goal (fuel : List ℕ) (F : SelectedSubgraph G) (word : List (Dart E)) :=
    let computed := generatedBodyRoster numberedNextBodyGraft (context,word.map port,fuel)
    ∃ (H : Plane ≃ₜ Plane) (out : List (Dart E))
      (W : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk H)) base out),
      homeomorphicClosedDisk H = selectedRibbon C S T ∧
      (∀ a, a ∈ out ↔ (G.dartPair a).1 ∈ T.vertices ∧ a.1 ∉ T.edges) ∧
      (∀ a, initialWord.head? = some a → a.1 ∉ T.edges → out.head? = some a) ∧
      W.HasWinding sign ∧ P T out ∧ computed.1 = out.map port ∧
      NumberedBodyGraftTrace C S number original T F word computed.2 out
  have run (fuel : List ℕ) (F : SelectedSubgraph G) (word : List (Dart E))
      (H : Plane ≃ₜ Plane) (W : BasedRimWord (originalDartCutPoint C) D.support
        (frontier (homeomorphicClosedDisk H)) base word)
      (shape : homeomorphicClosedDisk H = selectedRibbon C S F)
      (sites : F.vertices ⊆ T.vertices) (edges : F.edges ⊆ T.edges)
      (live : root ∈ F.vertices) (reaches : ∀ v ∈ F.vertices, F.Reachable root v)
      (names : ∀ a, a ∈ word ↔ (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges)
      (keepHead : ∀ a, initialWord.head? = some a → a.1 ∉ T.edges → word.head? = some a)
      (signed : W.HasWinding sign) (payload : P F word)
      (count : fuel.length = (selected.filter (fun e => decide (e ∉ F.edges))).length) : goal fuel F word := by
    induction fuel generalizing F word H with
    | nil =>
      have done : T.edges ⊆ F.edges := by
        intro e atT
        by_contra missing
        have there : e ∈ selected.filter (fun e => decide (e ∉ F.edges)) :=
          List.mem_filter.mpr ⟨(selection e).mpr atT,decide_eq_true missing⟩
        rw [List.length_nil] at count
        exact (List.not_mem_nil (a := e)) (List.length_eq_zero_iff.mp count.symm ▸ there)
      have same := selected_of_completeEdges sites edges done root live spans
      subst F
      exact ⟨H,word,W,shape,names,keepHead,signed,payload,rfl,.done word⟩
    | cons marker fuel ih =>
      have unfinished : ¬ T.edges ⊆ F.edges := by
        intro all
        have none : selected.filter (fun e => decide (e ∉ F.edges)) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro e there
          obtain ⟨atT,off⟩ := List.mem_filter.mp there
          exact (of_decide_eq_true off) (all ((selection e).mp atT))
        rw [none,List.length_cons,List.length_nil] at count
        omega
      have connected : ∀ v ∈ F.vertices, ∀ w ∈ F.vertices, F.Reachable v w :=
        fun v hv w hw => (reachable_symm (reaches v hv)).trans (reaches w hw)
      obtain ⟨d,onWord,atT,tail,head,choice⟩ := numbered_body_forest_choice number T F selected selection forest edges
        connected root live spans word names unfinished
      obtain ⟨front,back,split⟩ := List.append_of_mem onWord
      subst word
      have headThere : (G.dartPair d).2 ∈ T.vertices := by
        rcases d with ⟨e,s⟩
        cases s
        · exact T.source_mem e atT
        · exact T.target_mem e atT
      have mate : (G.dartPair (d.1,!d.2)).1 = (G.dartPair d).2 := by
        rcases d with ⟨e,s⟩
        cases s <;> rfl
      have headRow := printed _ (mate.symm ▸ headThere)
      obtain ⟨L,child,branch,N,placed,nextSigned,readChild⟩ :=
        exists_selectedRibbon_attachOrientedMeasured C S verticesApart stripsApart stripSupport original rows
          F d headRow (coherent _ (sites tail)) (coherent _ (mate.symm ▸ headThere))
          tail head H shape W signed (avoid d)
      let next := F.attachOccurrence d.1
      let newWord := front ++ (child ++ back)
      have newNames := attach_roster tail head front child back W.nodup names branch.ports
      have nextSites : next.vertices = F.vertices ∪ {(G.dartPair d).2} :=
        F.attachOccurrence_vertices_at_head d tail
      have contains : F.vertices ⊆ next.vertices := nextSites.symm ▸ subset_union_left
      have hasHead : (G.dartPair d).2 ∈ next.vertices := by
        rw [nextSites]; exact Set.mem_union_right _ rfl
      have nextAtT : next.vertices ⊆ T.vertices := by
        rw [nextSites]
        exact union_subset sites (singleton_subset_iff.mpr headThere)
      have nextEdges : next.edges ⊆ T.edges := fun e present =>
        (mem_insert_iff.mp present).elim (fun same => same ▸ atT) (fun old => edges old)
      have nextReach (v : V) (atV : v ∈ next.vertices) : next.Reachable root v := by
        rw [nextSites] at atV
        rcases atV with prior | atHead
        · exact reachable_of_inclusion contains (fun _ old => Or.inr old) (reaches _ prior)
        · rw [mem_singleton_iff.mp atHead]
          have old := reachable_of_inclusion contains (fun _ here => Or.inr here) (reaches _ tail)
          have step : next.Reachable (G.dartPair d).1 (G.dartPair d).2 := by
            rcases d with ⟨e,s⟩
            cases s
            · exact .backward e (mem_insert _ _)
            · exact .forward e (mem_insert _ _)
          exact old.trans step
      have haveHead (a : Dart E) (atA : initialWord.head? = some a) (unselected : a.1 ∉ T.edges) :
          newWord.head? = some a := by
        have prev := keepHead a atA unselected
        cases front with
        | nil =>
          have same : d = a := Option.some.inj prev
          exact (unselected (same ▸ atT)).elim
        | cons b front => exact prev
      have justOne := grow_remaining_length selected distinct F d.1 ((selection _).mpr atT) ((names _).mp onWord).2
      have fuelSize : fuel.length = (selected.filter (fun e => decide (e ∉ next.edges))).length := by
        rw [List.length_cons] at count
        exact Nat.add_right_cancel (count.trans justOne.symm)
      have numeric := writeBodyRoster_numberedNextBodyGraft_of_measured number original vertices unique selected
        (allOwners _ headThere) branch readChild front back W.nodup choice
      have use := ih next newWord L N placed nextAtT nextEdges (contains live) nextReach newNames haveHead
        nextSigned (graft F sites edges d atT tail head front child back branch newNames payload) fuelSize
      obtain ⟨K,final,rim,covered,kept,first,orient,state,roster,trace⟩ := use
      have nextEdit := (numberedNextBodyGraft_at_choice number d selected _ _ choice).trans
        (numberedBodyGraft_of_measured number original vertices unique (allOwners _ headThere)
          branch readChild front back W.nodup)
      refine ⟨K,final,rim,covered,kept,first,orient,state,?_,?_⟩
      · rw [generatedBodyRoster_cons]
        change (generatedBodyRoster numberedNextBodyGraft
          (context,writeBodyRoster ((front ++ d :: back).map port,
            numberedNextBodyGraft (context,(front ++ d :: back).map port)),fuel)).1 = _
        rw [numeric]
        exact roster
      · rw [generatedBodyRoster_cons]
        change NumberedBodyGraftTrace C S number original T F (front ++ d :: back)
          (numberedNextBodyGraft (context,(front ++ d :: back).map port) ::
            (generatedBodyRoster numberedNextBodyGraft
              (context,writeBodyRoster ((front ++ d :: back).map port,
                numberedNextBodyGraft (context,(front ++ d :: back).map port)),fuel)).2) final
        rw [numeric,nextEdit]
        exact .graft F d atT tail head front child back branch readChild trace
  let F : SelectedSubgraph G := SelectedSubgraph.singletonOwner root
  let rim := basedRootRim C S initial
  have shape : homeomorphicClosedDisk (C root).chart = selectedRibbon C S F := by
    ext p
    simp [F,selectedRibbon,SelectedSubgraph.singletonOwner]
  have names (a : Dart E) : a ∈ initialWord ↔ (G.dartPair a).1 ∈ F.vertices ∧ a.1 ∉ F.edges := by
    rw [capRow_mem C S initial]
    simp [F,SelectedSubgraph.singletonOwner]
  have rootHere : root ∈ F.vertices := rfl
  have rooted (v : V) (here : v ∈ F.vertices) : F.Reachable root v := by
    have only : v = root := here
    subst v
    exact .refl root rootHere
  have signed : rim.HasWinding sign := rim.hasWinding_of_chart (C root).chart initial.base rfl (fun _ => rfl)
  have count : (selected.map number).length = (selected.filter (fun e => decide (e ∉ F.edges))).length := by
    simp [F,SelectedSubgraph.singletonOwner]
  exact run (selected.map number) F initialWord (C root).chart rim shape
    (fun _ here => mem_singleton_iff.mp here ▸ rootLive) (empty_subset _) rootHere rooted names
    (fun _ reads _ => reads) signed start count

end SymPlGH
