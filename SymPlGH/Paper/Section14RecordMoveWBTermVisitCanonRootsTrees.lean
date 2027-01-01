module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonNames
public import SymPlGH.Paper.Section14OpenUnmarkedGhostRoots
public import SymPlGH.Paper.Section14RecordTreeClean

/-!
# The visits of the empty roots, as visits of ghosts (proof of Theorem 14.10, `The diagram`)

A host visit that visits every corner of the host but `q` puts a strip above the root of a vertex whose tree is the
empty COPY vertex: a ghost, wrapped as the only child of a COPY vertex (`OState.wrapRoot`) and removed with the ghosts.
The plan that skips those roots (`VisitPlan.dropRoots`) has the same trees once the wrapped ghosts are removed
(`visTree_wrapGhost_gclean`). The visits of the host in host order, each flagged when it visits an empty root
(`OState.hostEnt`), are the tagged visits of the plan, and those not flagged the tagged visits of the plan that skips
the empty roots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

theorem CTree.isEmptyCopy_iff (t : CTree) : t.isEmptyCopy = true ↔ t = .copy .nil := by
  cases t with
  | copy cs => cases cs <;> simp [CTree.isEmptyCopy]
  | strip W a b c => simp [CTree.isEmptyCopy]
  | decoder d a => simp [CTree.isEmptyCopy]
  | leaf k => simp [CTree.isEmptyCopy]

namespace OState

/-- **The root of a vertex whose tree is the empty COPY vertex.** -/
def emptyRoot (t : OState D) (d : D) : Bool := t.verts.any fun v => decide (v.root = d) && v.tree.isEmptyCopy

theorem emptyRoot_iff (t : OState D) (d : D) :
    t.emptyRoot d = true ↔ ∃ v ∈ t.verts, v.root = d ∧ v.tree = .copy .nil := by
  simp [emptyRoot, CTree.isEmptyCopy_iff]

/-- **The visits of a host in host order, each with its edge, flagged when it visits an empty root.** -/
def hostEnt (t : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) :
    List (Bool × (D × (List ℕ × List ℕ))) :=
  L.flatMap fun e => (fsd e).map (fun xy => (false, (e, xy))) ++
    (csd (t.S.right e)).toList.map fun xy => (t.emptyRoot (t.S.right e), (e, xy))

end OState

/-- **The plan of a host visit skipping the empty roots**: no visit at the root of a vertex whose tree is the empty
COPY vertex. -/
def VisitPlan.dropRoots (pl : VisitPlan D) (t : OState D) : VisitPlan D :=
  { pl with csd := fun d => if t.emptyRoot d then none else pl.csd d }

theorem hostEnt_snd (t : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) : (t.hostEnt L fsd csd).map Prod.snd = hostTagged t.S L fsd csd := by
  unfold OState.hostEnt hostTagged
  rw [List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  simp only [List.map_append, List.map_map, Function.comp_def, List.append_cancel_left_eq]

theorem hostEnt_keep (t : OState D) (pl : VisitPlan D) :
    keptVisits (t.hostEnt pl.L pl.fsd pl.csd) = hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd := by
  unfold keptVisits OState.hostEnt hostTagged VisitPlan.dropRoots
  rw [List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  simp only [List.filter_append, List.map_append]
  congr 1
  · rw [List.filter_map]
    simp [Function.comp_def]
  · cases h : pl.csd (t.S.right e) with
    | none => simp
    | some xy =>
      by_cases hr : t.emptyRoot (t.S.right e) = true
      · simp [hr]
      · simp [hr]

theorem hostEnt_flag {t : OState D} {L : List D} {fsd : D → List (List ℕ × List ℕ)}
    {csd : D → Option (List ℕ × List ℕ)} {f : Bool × (D × (List ℕ × List ℕ))} (hf : f ∈ t.hostEnt L fsd csd)
    (ht : f.1 = true) : f.2.1 ∈ L ∧ csd (t.S.right f.2.1) = some f.2.2 ∧ t.emptyRoot (t.S.right f.2.1) = true := by
  obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
  rcases List.mem_append.mp hfe with h | h
  · obtain ⟨xy, -, rfl⟩ := List.mem_map.mp h
    simp at ht
  · obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp h
    exact ⟨he, by simpa using hxy, ht⟩

/-! ## Trees -/

theorem CTree.isGhost_substAt_of (k : ℕ) {S : CTree} (hS : S.isGhost = false) :
    ∀ t : CTree, (t.substAt k S).isGhost = t.isGhost
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ c => CTree.isGhost_substAt_of k hS c
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substAt]
    split
    · rw [hS]; rfl
    · rfl

theorem CTree.isGhost_substMany_of : ∀ (t : CTree) (σ : List (ℕ × CTree)), (∀ p ∈ σ, p.2.isGhost = false) →
    (t.substMany σ).isGhost = t.isGhost
  | t, [], _ => rfl
  | t, p :: σ, h => by
      show ((t.substAt p.1 p.2).substMany σ).isGhost = _
      rw [CTree.isGhost_substMany_of _ σ fun q hq => h q (List.mem_cons_of_mem _ hq),
        CTree.isGhost_substAt_of p.1 (h p List.mem_cons_self)]

theorem CTree.substMany_copy_nil : ∀ (σ : List (ℕ × CTree)), (CTree.copy .nil).substMany σ = .copy .nil
  | [] => rfl
  | p :: σ => CTree.substMany_copy_nil σ

/-- A tree that is no ghost is kept by the wrapping. -/
theorem CTree.wrapGhost_of_not_isGhost {t : CTree} (h : t.isGhost = false) : t.wrapGhost = t := by
  cases t with
  | strip W a b c =>
      have hc : c.isGhost = false := h
      simp [CTree.wrapGhost, hc]
  | copy cs => rfl
  | decoder d a => rfl
  | leaf k => rfl

/-- **The tree of a vertex whose tree is the empty COPY vertex, visited at its root**: a ghost strip, wrapped,
cleans to the empty COPY vertex and is its one ghost. -/
theorem visTree_empty_wrap (t : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ)) {u : VRec D}
    (hu : u.tree = .copy .nil) {xy : List ℕ × List ℕ} (hxy : csd u.root = some xy) :
    (t.visTree W csd u).wrapGhost.gclean = .copy .nil ∧
      (t.visTree W csd u).wrapGhost.ghosts = [.strip W xy.1 xy.2 (.copy .nil)] := by
  unfold OState.visTree
  rw [hu, hxy, CTree.substMany_copy_nil]
  simp [rootVisit, CTree.wrapGhost, CTree.isGhost, CTree.gclean, CForest.gclean, CTree.ghosts, CForest.ghosts]

/-- **The tree of another vertex after the visits** is kept by the wrapping and by the cleaning and has no ghost, when
its tree is its own cleaned tree, without ghosts, and is no ghost other than the empty COPY vertex, and the grafts are clean. -/
theorem visTree_other_wrap (t : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ)) {u : VRec D}
    (hg : u.tree.gclean = u.tree) (hgh : u.tree.ghosts = []) (hroot : u.tree.isGhost = true → u.tree = .copy .nil)
    (hσ : ∀ p ∈ t.leafVisits W csd u.ds, CleanGraft p.2)
    (hne : u.tree = .copy .nil → csd u.root = none) :
    (t.visTree W csd u).wrapGhost = t.visTree W csd u ∧ (t.visTree W csd u).gclean = t.visTree W csd u ∧
      (t.visTree W csd u).ghosts = [] := by
  have hcl : (u.tree.substMany (t.leafVisits W csd u.ds)).gclean = u.tree.substMany (t.leafVisits W csd u.ds) := by
    rw [CTree.gclean_substMany _ _ hσ, hg]
  have hgs : (u.tree.substMany (t.leafVisits W csd u.ds)).ghosts = [] := by
    rw [CTree.ghosts_substMany _ _ hσ, hgh]
  have hig : (u.tree.substMany (t.leafVisits W csd u.ds)).isGhost = u.tree.isGhost :=
    CTree.isGhost_substMany_of _ _ fun p hp => (hσ p hp).1
  unfold OState.visTree
  cases hc : csd u.root with
  | none =>
    simp only [rootVisit]
    refine ⟨?_, hcl, hgs⟩
    by_cases h : u.tree.isGhost = true
    · have e := hroot h
      rw [e, CTree.substMany_copy_nil]
      rfl
    · exact CTree.wrapGhost_of_not_isGhost (by rw [hig]; simpa using h)
  | some xy =>
    have h : u.tree.isGhost = false := by
      cases h' : u.tree.isGhost
      · rfl
      · have := hne (hroot h'); rw [hc] at this; exact absurd this (by simp)
    simp only [rootVisit]
    refine ⟨?_, ?_, ?_⟩
    · show CTree.wrapGhost (.strip W xy.1 xy.2 _) = _
      simp [CTree.wrapGhost, hig, h]
    · show CTree.strip W xy.1 xy.2 (CTree.gclean _) = _
      rw [hcl]
    · show CTree.ghosts _ = _
      exact hgs

end SymPlGH.Decision.Even.Open
