module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanon
public import SymPlGH.Paper.Section14RecordMoveWBClearRootSafe
public import SymPlGH.Paper.Section14RecordMoveWLPClearMarks
public import SymPlGH.Decision.Even.Open.StateWLPNorm

/-!
# The cleared state at an unshaded doubled leaf: roots and ghosts (proof of Lemma 14.11)

The state re-rooted for the doubled leaf at `d` is the state re-rooted at the corner `P_x` of the dart `R (L d)`
(`wlpRooted_eq`). Re-rooting a tree without ghosts at a leaf keeps it without ghosts (`CTree.noGhost_rerootIn_fwd`).
The clearing keeps the safe roots (`wlpClear_rootSafe`): the cleared tree of the hub is a COPY vertex, and every
other record keeps its root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

mutual
/-- **Re-rooting a tree without ghosts at a leaf**, with a new parent without ghosts, gives a tree without ghosts. -/
theorem CTree.noGhost_rerootIn_fwd (k : ℕ) : ∀ (t H : CTree), t.hasGhost = false → H.hasGhost = false →
    H.isGhost = false → k ∈ t.leaves → (t.rerootIn k H).hasGhost = false ∧ (t.rerootIn k H).isGhost = false
  | .copy cs, H, ht, hH, hH', hk => CForest.noGhost_rerootIn_fwd k cs [] H ht (fun _ h => absurd h List.not_mem_nil)
      hH hH' hk
  | .strip W a b c, H, ht, hH, hH', hk =>
    CTree.noGhost_rerootIn_fwd k c (.strip (WordNode.dualWord W) b a H) ht hH hH' hk
  | .decoder _ _, _, _, _, _, hk => absurd hk List.not_mem_nil
  | .leaf _, _, _, hH, hH', _ => ⟨hH, hH'⟩

/-- Re-rooting a forest without ghosts at a leaf, with passed children without ghosts. -/
theorem CForest.noGhost_rerootIn_fwd (k : ℕ) : ∀ (cs : CForest) (pre : List CTree) (H : CTree), cs.hasGhost = false →
    (∀ p ∈ pre, p.isGhost = false ∧ p.hasGhost = false) → H.hasGhost = false → H.isGhost = false → k ∈ cs.leaves →
    (cs.rerootIn k H pre).hasGhost = false ∧ (cs.rerootIn k H pre).isGhost = false
  | .nil, _, _, _, _, _, _, hk => absurd hk List.not_mem_nil
  | .cons t rest, pre, H, hcs, hpre, hH, hH', hk => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at hcs
    obtain ⟨⟨htg, hth⟩, hr⟩ := hcs
    simp only [CForest.rerootIn]
    split_ifs with hkt
    · refine CTree.noGhost_rerootIn_fwd k t _ hth ?_ ?_ hkt
      · refine PlainClear.hasGhost_ofList _ fun c hc => ?_
        rcases List.mem_append.mp hc with hc | hc
        · exact hasGhost_ofList_mem (by rw [CForest.ofList_toList_wl]; exact hr) c hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨hH', hH⟩
          · exact hpre c (List.mem_reverse.mp hc)
      · cases hl : rest.toList ++ H :: pre.reverse with
        | nil => simp at hl
        | cons _ _ => rfl
    · have hk' : k ∈ rest.leaves := by
        simp only [CForest.leaves, List.mem_append] at hk
        exact hk.resolve_left hkt
      refine CForest.noGhost_rerootIn_fwd k rest (t :: pre) H hr (fun p hp => ?_) hH hH' hk'
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨htg, hth⟩
      · exact hpre p hp
end

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem wlpRoots_eq_rootAt (st : OState Dt) (d : Dt) :
    wlpRoots st.S d = rootAt (st.S.right (st.S.left d)) := by
  funext v
  unfold wlpRoots rootAt
  by_cases h₁ : st.S.right (st.S.left d) ∈ v.ds
  · rw [ite_eq_left (List.mem_cons_of_mem _ h₁), ite_eq_left h₁]
  · rw [ite_eq_right h₁]
    by_cases h₂ : st.S.right (st.S.left d) ∈ v.root :: v.ds
    · rw [ite_eq_left h₂]
      rcases List.mem_cons.mp h₂ with h | h
      · exact h
      · exact absurd h h₁
    · rw [ite_eq_right h₂]

/-- **The state re-rooted for the doubled leaf at `d`** is the state re-rooted at the corner of `R (L d)`. -/
theorem wlpRooted_eq (st : OState Dt) (d : Dt) :
    st.wlpRooted d = st.reroot (rootAt (st.S.right (st.S.left d))) := by
  unfold OState.wlpRooted
  rw [wlpRoots_eq_rootAt st d]

section Clear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState Dt}
  {d : Dt}

/-- The record of the hub after re-rooting, as the definitions choose it. -/
theorem wlp_hub_mem (inv : StateInv Kt letters decs PM st) (h : WLPAt st d) :
    (⟨st.S.right (st.S.left d), st.wlpDsH d, (st.wlpRecH d).2⟩ : VRec Dt) ∈ (st.wlpRooted d).verts := by
  obtain ⟨dsH, T, hm⟩ := h.rooted_hub inv
  exact Classical.epsilon_spec (p := fun p : List Dt × CTree =>
    (⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec Dt) ∈
      (st.wlpRooted d).verts) ⟨(dsH, T), hm⟩

/-- **The cleared state at an unshaded doubled leaf has only safe roots** when the state has. -/
theorem wlpClear_rootSafe (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st)
    (h : WLPAt st d) (hQ : ∀ v ∈ st.verts, (CTree.stripMarks v.tree).RootSafe) :
    ∀ v ∈ (st.wlpClear d).verts, (CTree.stripMarks v.tree).RootSafe := by
  have inv := hst.inv
  have hst₁ := hst.wlpRooted h
  have hH₁ := wlp_hub_mem inv h
  obtain ⟨w, hw, -, hlegs⟩ := h.petal inv
  obtain ⟨st₂, gs, ch, rest, est₂, hpp, hst₂, -, -, -, -, -, hH₂, hg, -, -⟩ :=
    hst₁.bigonRootNext_spec laws hH₁ hlegs (freshBlock_spec hst₁.supply _)
  have hpp' : (gs, ch, rest) = st.wlpParts d := hpp
  have Q₁ : BigonSafe (st.S.right (st.S.left d)) (st.S.right (st.S.left d)) (st.wlpRooted d) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp
      (show w ∈ st.verts.map fun v => v.reroot st.cname (wlpRoots st.S d v) from hw)
    unfold wlpRoots
    split_ifs with h₁
    · exact Or.inl (VRec.reroot_root st.cname h₁)
    · right; right
      have e : v.reroot st.cname v.root = v := by
        unfold VRec.reroot
        rw [ite_eq_right (root_not_mem_ds inv.records hv)]
      rw [e]
      exact hQ v hv
  have Q₂ : BigonSafe (st.S.right (st.S.left d)) (st.S.right (st.S.left d)) st₂ := by
    rw [est₂]; exact bigonSafe_bigonRootNext Q₁ hH₁ (Or.inl rfl)
  have Q₃ : BigonSafe (st.S.right (st.S.left d)) (st.S.right (st.S.left d))
      (st₂.graftOutNext (st.S.right (st.S.left d)) (st.wlpDsH d) gs (ch :: rest)) :=
    bigonSafe_graftOutNext Q₂ hH₂ (Or.inl rfl)
  have e₃ : st₂.graftOutNext (st.S.right (st.S.left d)) (st.wlpDsH d) gs (ch :: rest) = st.wlpClear d := by
    rw [est₂]
    show _ = (st.wlpStage₂ d).graftOutNext (st.S.right (st.S.left d)) (st.wlpDsH d) (st.wlpParts d).1
      ((st.wlpParts d).2.1 :: (st.wlpParts d).2.2)
    rw [← hpp']
    rfl
  rw [e₃] at Q₃
  obtain ⟨hcl, -, -, -, -, -, hX, -⟩ := h.wlpClear_spec laws hst
  intro v hv
  rcases Q₃ v hv with e | e | hs
  · rw [← eq_of_root_eq hcl.inv.records hX hv e.symm]
    exact Or.inr trivial
  · rw [← eq_of_root_eq hcl.inv.records hX hv e.symm]
    exact Or.inr trivial
  · exact hs

/-- The strip of the cleared state has only safe roots. -/
theorem wlpClear_strip_rootSafe (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st)
    (h : WLPAt st d) (hQ : ∀ v ∈ st.verts, (CTree.stripMarks v.tree).RootSafe) :
    ∀ v ∈ (st.wlpClear d).strip.verts, v.tree.RootSafe := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact wlpClear_rootSafe laws hst h hQ u hu

end Clear

end SymPlGH.Paper.Section14Record
