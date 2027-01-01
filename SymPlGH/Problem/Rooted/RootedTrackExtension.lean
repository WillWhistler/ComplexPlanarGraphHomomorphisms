module

public import SymPlGH.Problem.AttachedArcComplement
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import SymPlGH.Source.NamedEdgeForest

/-!
# Rooted extensions by original forest tracks

An original forest path may only join two already placed sites
by a path that stays in the placed fragment. Every remaining
component attached to that fragment therefore grows one new
endpoint at a time. Attaching each occurrence preserves the
connectivity of the region containing the added tracks.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Kasteleyn PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationWheel
open Set Relation SymPlGH.Source unitInterval

variable {V E : Type} {G : MultiGraph V E}

/-- Keep the selected subgraph and attach the original edge with
both of its original endpoints. -/
def SelectedSubgraph.attachOccurrence (S : SelectedSubgraph G) (e : E) : SelectedSubgraph G where
  edges := Insert.insert e S.edges
  vertices := Insert.insert (G.src e) (Insert.insert (G.dst e) S.vertices)
  source_mem a := by
    rintro (same | old)
    · exact Or.inl (congrArg G.src same)
    · exact Or.inr (Or.inr (S.source_mem a old))
  target_mem a := by
    rintro (same | old)
    · exact Or.inr (Or.inl (congrArg G.dst same))
    · exact Or.inr (Or.inr (S.target_mem a old))

private theorem endpoints_old_if_path_closed (T : SelectedSubgraph G) (K : Set V)
    (stays : ∀ e ∈ T.edges, G.src e ∈ K ↔ G.dst e ∈ K)
    {x y : V} (path : T.Reachable x y) : x ∈ K ↔ y ∈ K := by
  induction path with
  | refl v _ => exact Iff.rfl
  | forward e live => exact stays e live
  | backward e live => exact (stays e live).symm
  | trans _ _ first later => exact first.trans later

private theorem attached_forest_paths (forest : Set E) (S : SelectedSubgraph G)
    (holds : ∀ x ∈ S.vertices, ∀ y ∈ S.vertices, NamedEdgeConnected G.src G.dst forest x y →
      NamedEdgeConnected G.src G.dst (S.edges ∩ forest) x y)
    (a : Dart E) (use : a.1 ∈ forest) (tail : (G.dartPair a).1 ∈ S.vertices) :
    ∀ x ∈ (S.attachOccurrence a.1).vertices, ∀ y ∈ (S.attachOccurrence a.1).vertices, NamedEdgeConnected G.src G.dst forest x y →
      NamedEdgeConnected G.src G.dst ((S.attachOccurrence a.1).edges ∩ forest) x y := by
  let dst := (G.dartPair a).2
  let src := (G.dartPair a).1
  let A := S.attachOccurrence a.1
  have newTree : (A.edges ∩ forest) ⊆ forest := inter_subset_right
  have oldTree : (S.edges ∩ forest) ⊆ A.edges ∩ forest := fun _ h => ⟨Or.inr h.1,h.2⟩
  have step : NamedEdgeConnected G.src G.dst (A.edges ∩ forest) src dst := by
    have link : NamedEdgeConnected G.src G.dst (A.edges ∩ forest) (G.src a.1) (G.dst a.1) :=
      EqvGen.rel _ _ ⟨a.1,⟨Or.inl rfl,use⟩,rfl,rfl⟩
    rcases a with ⟨e,dir⟩
    cases dir
    · exact EqvGen.symm _ _ link
    · exact link
  have read (z : V) (inNew : z ∈ A.vertices) :
      ∃ v ∈ S.vertices, NamedEdgeConnected G.src G.dst (A.edges ∩ forest) v z := by
    rcases inNew with first | last | old
    · rcases a with ⟨e,dir⟩
      cases dir
      · exact ⟨src,tail,first ▸ step⟩
      · exact ⟨src,tail,first ▸ EqvGen.refl _⟩
    · rcases a with ⟨e,dir⟩
      cases dir
      · exact ⟨src,tail,last ▸ EqvGen.refl _⟩
      · exact ⟨src,tail,last ▸ step⟩
    · exact ⟨z,old,EqvGen.refl _⟩
  intro x hx y hy conn
  obtain ⟨x₀,fromX,toX⟩ := read x hx
  obtain ⟨y₀,fromY,toY⟩ := read y hy
  have oldConnected : NamedEdgeConnected G.src G.dst forest x₀ y₀ := EqvGen.trans _ _ _
    (namedEdgeConnected_mono _ _ newTree _ _ toX)
    (EqvGen.trans _ _ _ conn (EqvGen.symm _ _ (namedEdgeConnected_mono _ _ newTree _ _ toY)))
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ toX) (EqvGen.trans _ _ _
    (namedEdgeConnected_mono _ _ oldTree _ _ (holds x₀ fromX y₀ fromY oldConnected)) toY)

private theorem selectedSubgraph_eq_of_sets (S T : SelectedSubgraph G)
    (vertices : S.vertices = T.vertices) (edges : S.edges = T.edges) : S = T := by
  cases S
  cases T
  cases vertices
  cases edges
  rfl

/-- Any property preserved by attaching one rooted original edge
holds across the complete finite forest extension. Each new
edge has its old tail in the current selection and its new
head outside it. -/
theorem rootedTrackExtension_induction [Finite E]
    (base target : SelectedSubgraph G) (forest : Set E)
    (acyclic : NamedEdgeForest G.src G.dst forest)
    (oldEdges : base.edges ⊆ target.edges) (oldSites : base.vertices ⊆ target.vertices)
    (freshForest : target.edges \ base.edges ⊆ forest)
    (rooted : ∀ x ∈ target.vertices, ∃ y ∈ base.vertices, target.Reachable y x)
    (initialPaths : ∀ x ∈ base.vertices, ∀ y ∈ base.vertices, NamedEdgeConnected G.src G.dst forest x y →
      NamedEdgeConnected G.src G.dst (base.edges ∩ forest) x y)
    (motive : SelectedSubgraph G → Prop) (start : motive base)
    (step : ∀ S : SelectedSubgraph G, base.vertices ⊆ S.vertices → base.edges ⊆ S.edges →
      S.vertices ⊆ target.vertices → S.edges ⊆ target.edges →
      ∀ a : Dart E, a.1 ∈ target.edges → a.1 ∈ forest → (G.dartPair a).1 ∈ S.vertices →
        (G.dartPair a).2 ∉ S.vertices → motive S → motive (S.attachOccurrence a.1)) :
    motive target := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let remaining (S : SelectedSubgraph G) := Finset.univ.filter (fun e => e ∈ target.edges ∧ e ∉ S.edges)
  let size (S : SelectedSubgraph G) := (remaining S).card
  have inductionStep (n : ℕ) (S : SelectedSubgraph G) (measure : size S = n)
      (keepsEdge : base.edges ⊆ S.edges) (keepsSite : base.vertices ⊆ S.vertices)
      (withinEdge : S.edges ⊆ target.edges) (withinSite : S.vertices ⊆ target.vertices)
      (paths : ∀ x ∈ S.vertices, ∀ y ∈ S.vertices, NamedEdgeConnected G.src G.dst forest x y →
        NamedEdgeConnected G.src G.dst (S.edges ∩ forest) x y)
      (current : motive S) : motive target := by
    induction n using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      by_cases complete : target.edges ⊆ S.edges
      · have allSites : target.vertices ⊆ S.vertices := by
          intro v used
          obtain ⟨r,old,route⟩ := rooted v used
          exact (endpoints_old_if_path_closed target S.vertices
            (fun e inTarget => iff_of_true (S.source_mem e (complete inTarget)) (S.target_mem e (complete inTarget))) route).mp
              (keepsSite old)
        have same := selectedSubgraph_eq_of_sets target S (Set.Subset.antisymm allSites withinSite)
          (Set.Subset.antisymm complete withinEdge)
        exact same.symm ▸ current
      · have enough (e : E) (eTarget : e ∈ target.edges) (eMiss : e ∉ S.edges) :
            ¬(G.src e ∈ S.vertices ∧ G.dst e ∈ S.vertices) := by
          intro both
          have eTree := freshForest ⟨eTarget,fun was => eMiss (keepsEdge was)⟩
          have connection : NamedEdgeConnected G.src G.dst forest (G.src e) (G.dst e) :=
            EqvGen.rel _ _ ⟨e,eTree,rfl,rfl⟩
          apply acyclic e eTree
          exact namedEdgeConnected_mono G.src G.dst
            (show S.edges ∩ forest ⊆ forest \ {e} from fun j h => ⟨h.2,fun same => eMiss (same ▸ h.1)⟩)
            _ _ (paths _ both.1 _ both.2 connection)
        have crossings : ∃ a : Dart E, a.1 ∈ target.edges ∧ (G.dartPair a).1 ∈ S.vertices ∧
            (G.dartPair a).2 ∉ S.vertices := by
          by_contra! none
          have closed (e : E) (use : e ∈ target.edges) : G.src e ∈ S.vertices ↔ G.dst e ∈ S.vertices :=
            ⟨none (e,true) use,none (e,false) use⟩
          have allSites : target.vertices ⊆ S.vertices := by
            intro v used
            obtain ⟨r,old,route⟩ := rooted v used
            exact (endpoints_old_if_path_closed target S.vertices closed route).mp (keepsSite old)
          apply complete
          intro e use
          by_contra missing
          exact enough e use missing ⟨allSites (target.source_mem e use),allSites (target.target_mem e use)⟩
        obtain ⟨a,used,hasStart,noEnd⟩ := crossings
        let new := S.attachOccurrence a.1
        have notAdded : a.1 ∉ S.edges := by
          intro h
          apply noEnd
          rcases a with ⟨e,dir⟩
          cases dir
          · exact S.source_mem e h
          · exact S.target_mem e h
        have aForest : a.1 ∈ forest := freshForest ⟨used,fun old => notAdded (keepsEdge old)⟩
        have absent : a.1 ∈ remaining S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,used,notAdded⟩
        have counted : remaining new = (remaining S).erase a.1 := by
          apply Finset.ext
          intro e
          simp only [remaining,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,new,SelectedSubgraph.attachOccurrence,
            Set.mem_insert_iff,not_or]
          tauto
        have smaller : size new < n := by
          change (remaining new).card < n
          rw [counted,← measure]
          exact Finset.card_erase_lt_of_mem absent
        apply ih (size new) smaller new rfl
        · exact fun _ h => Or.inr (keepsEdge h)
        · exact fun _ h => Or.inr (Or.inr (keepsSite h))
        · rintro e (same | old)
          · exact same ▸ used
          · exact withinEdge old
        · rintro v (atSrc | atDst | old)
          · exact atSrc ▸ target.source_mem _ used
          · exact atDst ▸ target.target_mem _ used
          · exact withinSite old
        · exact attached_forest_paths forest S paths a aForest hasStart
        · exact step S keepsSite keepsEdge withinSite withinEdge a used aForest hasStart noEnd current
  exact inductionStep (size base) base rfl Subset.rfl Subset.rfl oldEdges oldSites initialPaths start

/-- The literal selection data for a finite rooted forest extension. -/
structure SelectedSubgraph.RootedForestExtension
    (base target : SelectedSubgraph G) (forest : Set E) : Prop where
  acyclic : NamedEdgeForest G.src G.dst forest
  edgesRetained : base.edges ⊆ target.edges
  sitesRetained : base.vertices ⊆ target.vertices
  freshEdges : target.edges \ base.edges ⊆ forest
  rooted : ∀ x ∈ target.vertices, ∃ y ∈ base.vertices, target.Reachable y x
  basePaths : ∀ x ∈ base.vertices, ∀ y ∈ base.vertices,
    NamedEdgeConnected G.src G.dst forest x y →
    NamedEdgeConnected G.src G.dst (base.edges ∩ forest) x y

/-- Grow the exact forest selection, retaining the original
orientation of each one-edge attachment in the step. -/
theorem SelectedSubgraph.RootedForestExtension.induction [Finite E]
    {base target : SelectedSubgraph G} {forest : Set E}
    (F : base.RootedForestExtension target forest)
    (motive : SelectedSubgraph G → Prop) (start : motive base)
    (step : ∀ S : SelectedSubgraph G, base.vertices ⊆ S.vertices → base.edges ⊆ S.edges →
      S.vertices ⊆ target.vertices → S.edges ⊆ target.edges →
      ∀ a : Dart E, a.1 ∈ target.edges → a.1 ∈ forest → (G.dartPair a).1 ∈ S.vertices →
        (G.dartPair a).2 ∉ S.vertices → motive S → motive (S.attachOccurrence a.1)) :
    motive target :=
  rootedTrackExtension_induction base target forest F.acyclic F.edgesRetained F.sitesRetained
    F.freshEdges F.rooted F.basePaths motive start step

end PlanarHom.MultiGraph
