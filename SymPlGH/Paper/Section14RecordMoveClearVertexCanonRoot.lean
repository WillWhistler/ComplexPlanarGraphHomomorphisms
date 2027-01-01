module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonPlain

/-!
# The state re-rooted at a black corner (proof of Theorem 14.10, `Clearing`)

Re-rooting the record of the vertex of a black corner `x` at `x` (`rootAt`) changes only that record: the other
records are kept (`reroot_hub`), a tree without ghosts re-rooted is one whose old tree has none
(`CTree.noGhost_of_rerootIn`), and with the same ghosts the canonical state of the re-rooted state is the canonical
state with the records re-rooted (`canon_reroot_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The root at `x` for the vertex whose darts contain `x`; the old root elsewhere. -/
def rootAt (x : Dt) (v : VRec Dt) : Dt := if x ∈ v.ds then x else v.root

/-! ## Ghosts of re-rooted trees -/

theorem CTree.isGhost_of_mem_leaves {t : CTree} {k : ℕ} (h : k ∈ t.leaves) : t.isGhost = false := by
  cases hg : t.isGhost
  · rfl
  · rw [CTree.leaves_ghost hg] at h; cases h

theorem hasGhost_ofList_mem : ∀ {L : List CTree}, (CTree.copy (CForest.ofList L)).hasGhost = false →
    ∀ c ∈ L, c.isGhost = false ∧ c.hasGhost = false
  | [], _, c, hc => absurd hc List.not_mem_nil
  | c' :: L, h, c, hc => by
    simp only [CForest.ofList, CTree.hasGhost, CForest.hasGhost, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h.1.1, h.1.2⟩
    · exact hasGhost_ofList_mem (L := L) h.2 c hc

theorem CForest.noGhost_of_toList : ∀ cs : CForest, (∀ c ∈ cs.toList, c.isGhost = false ∧ c.hasGhost = false) →
    cs.hasGhost = false
  | .nil, _ => rfl
  | .cons t rest, h => by
    have h₁ := h t (by simp [CForest.toList])
    have h₂ := CForest.noGhost_of_toList rest fun c hc => h c (by simp [CForest.toList, hc])
    simp only [CForest.hasGhost, h₁.1, h₁.2, h₂]
    rfl

mutual
/-- **A tree whose re-rooting has no ghost has none**, nor has the attached tree. -/
theorem CTree.noGhost_of_rerootIn (k : ℕ) : ∀ (t H : CTree), k ∈ t.leaves → (t.rerootIn k H).hasGhost = false →
    t.hasGhost = false ∧ H.hasGhost = false
  | .copy cs, H, hk, h => by
    have := CForest.noGhost_of_rerootIn k cs [] H hk h
    exact ⟨this.1, this.2.2⟩
  | .strip W a b c, H, hk, h => CTree.noGhost_of_rerootIn k c (.strip (WordNode.dualWord W) b a H) hk h
  | .decoder _ _, _, _, h => ⟨rfl, h⟩
  | .leaf _, _, _, h => ⟨rfl, h⟩

theorem CForest.noGhost_of_rerootIn (k : ℕ) : ∀ (cs : CForest) (pre : List CTree) (H : CTree), k ∈ cs.leaves →
    (cs.rerootIn k H pre).hasGhost = false →
    cs.hasGhost = false ∧ (∀ p ∈ pre, p.isGhost = false ∧ p.hasGhost = false) ∧ H.hasGhost = false
  | .nil, _, _, hk, _ => absurd hk List.not_mem_nil
  | .cons t rest, pre, H, hk, h => by
    by_cases ht : k ∈ t.leaves
    · simp only [CForest.rerootIn, ite_eq_left ht] at h
      obtain ⟨h₁, h₂⟩ := CTree.noGhost_of_rerootIn k t _ ht h
      have hm := hasGhost_ofList_mem h₂
      refine ⟨?_, fun p hp => hm p (by simp [hp]), (hm H (by simp)).2⟩
      have h₃ := CForest.noGhost_of_toList rest fun c hc => hm c (by simp [hc])
      simp only [CForest.hasGhost, CTree.isGhost_of_mem_leaves ht, h₁, h₃]
      rfl
    · simp only [CForest.rerootIn, ite_eq_right ht] at h
      have hk' : k ∈ rest.leaves := by
        simp only [CForest.leaves, List.mem_append] at hk
        exact hk.resolve_left ht
      obtain ⟨h₁, h₂, h₃⟩ := CForest.noGhost_of_rerootIn k rest (t :: pre) H hk' h
      refine ⟨?_, fun p hp => h₂ p (List.mem_cons_of_mem _ hp), h₃⟩
      have := h₂ t List.mem_cons_self
      simp only [CForest.hasGhost, this.1, this.2, h₁]
      rfl
end

/-! ## The re-rooted records -/

theorem reroot_verts (X : OState Dt) (ρ : VRec Dt → Dt) :
    (X.reroot ρ).verts = X.verts.map fun v => v.reroot X.cname (ρ v) := rfl

/-- **Re-rooting at `x` changes only the record of the vertex of `x`.** -/
theorem reroot_hub {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {X : OState Dt} (hinv : StateInv Kt letters decs PM X) {x : Dt} {ds : List Dt} {T : CTree}
    (hm : (⟨x, ds, T⟩ : VRec Dt) ∈ (X.reroot (rootAt x)).verts) :
    ∃ (A B : List (VRec Dt)) (v₀ : VRec Dt), X.verts = A ++ v₀ :: B ∧
      (X.reroot (rootAt x)).verts = A ++ ⟨x, ds, T⟩ :: B ∧
      v₀.reroot X.cname (rootAt x v₀) = ⟨x, ds, T⟩ ∧ x ∈ v₀.root :: v₀.ds := by
  rw [reroot_verts, List.mem_map] at hm
  obtain ⟨v₀, hv₀, hv⟩ := hm
  have hx : x ∈ v₀.root :: v₀.ds := by
    obtain ⟨j, hj⟩ := v₀.reroot_list X.cname (rootAt x v₀)
    have : x ∈ (v₀.reroot X.cname (rootAt x v₀)).root :: (v₀.reroot X.cname (rootAt x v₀)).ds := by
      rw [hv]; exact List.mem_cons_self
    rw [hj, List.mem_rotate] at this
    exact this
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hv₀
  have hnd := hinv.records.vertNodup
  rw [List.flatMap_map, hAB, List.flatMap_append, List.flatMap_cons] at hnd
  have hkeep : ∀ v ∈ A ++ B, v.reroot X.cname (rootAt x v) = v := by
    intro v hv
    have hxv : x ∉ v.ds := by
      intro hxv
      have hxv' : x ∈ v.root :: v.ds := List.mem_cons_of_mem _ hxv
      rcases List.mem_append.mp hv with hv | hv
      · exact List.disjoint_of_nodup_append hnd (List.mem_flatMap.mpr ⟨v, hv, hxv'⟩)
          (List.mem_append_left _ hx)
      · have hnd' := (List.nodup_append.mp hnd).2.1
        exact List.disjoint_of_nodup_append hnd' hx (List.mem_flatMap.mpr ⟨v, hv, hxv'⟩)
    have hvm : v ∈ X.verts := by
      rw [hAB]
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    have hr : rootAt x v = v.root := by unfold rootAt; rw [if_neg hxv]
    rw [hr]
    exact v.reroot_of_not_mem X.cname _ (List.nodup_cons.mp (hinv.vert_nodup hvm)).1
  refine ⟨A, B, v₀, hAB, ?_, hv, hx⟩
  rw [reroot_verts, hAB, List.map_append, List.map_cons, hv,
    List.map_congr_left fun v hv => hkeep v (List.mem_append_left _ hv),
    List.map_congr_left fun v hv => hkeep v (List.mem_append_right _ hv), List.map_id', List.map_id']

/-- **The canonical state of a state re-rooted with the same ghosts**: the canonical state with the records of the
re-rooted state. -/
theorem canon_reroot_eq (Kt : OpenKit) (X : OState Dt) (ρ : VRec Dt → Dt)
    (hgl : (X.reroot ρ).strip.ghostList = X.strip.ghostList) :
    (X.reroot ρ).canon Kt = { X.canon Kt with verts := ((X.reroot ρ).verts.map fun v =>
      (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).map fun v => ⟨v.root, v.ds, v.tree.gclean⟩ } := by
  unfold OState.canon OState.canonU OState.canonBase OState.ghostLegsAll
  rw [hgl]
  rfl

end SymPlGH.Paper.Section14Record
