module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeState
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeWrapped
public import SymPlGH.Paper.Section14RecordNormRecLive

/-!
# The unshaded bigon on records: the dead root of the record and of the state (Theorem 14.10)

The record of `x` after the merge keeps no leaf below its root crossing exactly when, in the state, the root strip of
`x` after the merge runs over a ghost once its marks are stripped and its ghosts removed (`merge_dead_iff`): the two
trees match, and a tree without ghosts is a ghost exactly when it has no leaf and no decoder.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem CTree.not_live_of_ghost : ∀ {t : CTree}, t.isGhost = true → CTree.live t = false
  | .copy .nil, _ => rfl
  | .copy (.cons _ _), h => by simp [CTree.isGhost] at h
  | .strip _ _ _ c, h => CTree.not_live_of_ghost (t := c) h
  | .decoder _ _, h => by simp [CTree.isGhost] at h
  | .leaf _, h => by simp [CTree.isGhost] at h

theorem CTree.isGhost_iff_not_live {t : CTree} (h : t.hasGhost = false) : t.isGhost = true ↔ CTree.live t = false := by
  constructor
  · exact CTree.not_live_of_ghost
  · intro hl
    rcases CTree.ghost_of_not_live t hl with hg | hg
    · exact hg
    · rw [h] at hg; exact absurd hg (by decide)

theorem RTree.leaves_wrapRoot (ρ : Option (ℕ × ℕ × Bool)) (t : RTree) : (wrapRoot ρ t).leaves = t.leaves := by
  cases ρ <;> rfl

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Dead

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The dead root of the record is the dead root of the state**: the tree of `x` keeps no leaf below its root
crossing after the chain of the deleted `P` is dropped exactly when the root strip of `x` after the merge becomes a
ghost strip. -/
theorem merge_dead_iff {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) (vis : Bool)
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b) :
    deadStrip (st.mgX' pl).tree = true ↔
      ((r.mgTreeX (e pl.d).val).dropAt (r.mgRoot (e pl.d).val vis).isSome (r.mgKzN (e pl.d).val)).leaves = 0 := by
  set i := (e pl.d).val with hi
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  have hm₀ : cleanV (st.mgX pl) ∈ (st.strip.canonU Kt).verts := by
    rw [canonU_strip_verts, dat.verts]; exact List.mem_cons_self
  obtain ⟨w₁, hw₁, hw₁1⟩ := List.mem_map.mp (mg_root_mem hD hm₀)
  obtain ⟨w, hf⟩ : ∃ w, r.vertexTrees.find? (fun v => decide (v.1 = i)) = some w :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w₁, hw₁, by rw [decide_eq_true_eq, hw₁1]; rfl⟩)
  have hw : w ∈ r.vertexTrees := List.mem_of_find?_eq_some hf
  have hw1 : w.1 = i := by simpa using List.find?_some hf
  have hTX : r.mgTreeX i = w.2 := by unfold Record.mgTreeX; rw [hf]; rfl
  obtain ⟨v, hv₀, hve, hM⟩ := forall₂_left_of_mem_mg' hvf hw
  have hv : v ∈ st.verts.map cleanV := by rw [← canonU_strip_verts]; exact hvp.subset hv₀
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hur : u.root = pl.d := by
    apply e.injective; apply Fin.ext
    show (e (cleanV u).root).val = _
    rw [hve, hw1]
  have hux : u = st.mgX pl := by
    have hroots := roots_nodup_mg _ inv.records.vertNodup
    refine List.inj_on_of_nodup_map hroots hu (by rw [dat.verts]; exact List.mem_cons_self) ?_
    rw [hur]; rfl
  subst hux
  obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w hw hw1
  have hm := hM
  rw [hw2] at hm
  have hm' : CTree.Matches Kt (st.C.shore (cleanV (st.mgX pl)).root) (CTree.strip pl.W pl.a pl.b
      (.copy (.cons (stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr))).stripMarks.gclean
      ((wrapRoot (r.mgRoot i vis) body).toCTree r.program nm) := by
    rw [← stackOn_open]; exact hm
  obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
  have hdrop := matches_dropX (sh' := false) hk₁ hk₂ hshape.root hbody hAr hm'
  -- the liveness of the two trees
  have hlive := hdrop.2.live_eq
  rw [CTree.live_clean_norm, RTree.live_toCTree] at hlive
  rw [hTX, hw2, dropAt_wrapRoot, RTree.leaves_wrapRoot]
  have hX : (st.mgX' pl).tree = .strip pl.W pl.a pl.b (.copy pl.Tr) := rfl
  have hC : (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).stripMarks.gclean =
      .strip pl.W pl.a pl.b (CTree.copy pl.Tr).stripMarks.gclean := rfl
  rw [hC] at hlive
  rw [RTree.leaves_wrapRoot] at hlive
  have hlive' : CTree.live (CTree.copy pl.Tr).stripMarks.gclean = decide ((body.dropEq (r.mgKzN i)).leaves ≠ 0) :=
    hlive.symm
  have hdead : deadStrip (st.mgX' pl).tree = (CTree.copy pl.Tr).stripMarks.gclean.isGhost := by
    rw [hX]; rfl
  rw [hdead, CTree.isGhost_iff_not_live (CTree.hasGhost_gclean _), hlive']
  simp

end Dead

end SymPlGH.Paper.Section14Record
