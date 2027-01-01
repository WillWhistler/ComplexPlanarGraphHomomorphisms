module

public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages

/-!
# The fringes of the stages of the clearing of a white bigon hold no ghost (proof of Theorem 14.10, `Clearing`)

Starting from a clean unmarked state, the stages of the clearing of a white bigon of its lift before each of the two
passes (`OState.wbStage₅`, `OState.wbStage₆`) have no fringe tree on a black edge that is or holds a ghost
(`wbStages_ghostFree`), as the cleared state has none (`wbClear_fringes_ghostFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

/-- **The fringes of the two stages before the passes hold no ghost** on their black edges, when the state before the
lift is clean. -/
theorem wbStages_ghostFree {st : OState D} {ds : List D} {c d : D}
    (hu : UInv Kt letters decs PM st) (_hp : st.pieces = [.face ds]) (_hs : LiftSpot st ds c)
    (hL : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d) (hc : st.Clean) :
    (∀ e ∈ ((st.liftAt c).wbStage₅ d).blacks.flatten,
      (((st.liftAt c).wbStage₅ d).fringes e).any fringeHasGhost = false) ∧
    (∀ e ∈ ((st.liftAt c).wbStage₆ Kt d).blacks.flatten,
      (((st.liftAt c).wbStage₆ Kt d).fringes e).any fringeHasGhost = false) := by
  set L := st.liftAt c with hLdef
  have inv := hL.inv
  have hst₁ := hL.wbRooted h
  -- the trees of the re-rooted vertices with two black corners have no empty equality tensor
  have key : ∀ u ∈ (L.wbRooted d).verts, ∀ y₁ y₂ : D, y₁ ≠ y₂ → y₁ ∈ u.root :: u.ds → y₂ ∈ u.root :: u.ds →
      st.black y₁ = true → st.black y₂ = true → u.tree.NoNil := by
    intro u hu' y₁ y₂ hne h₁ h₂ hb₁ hb₂
    have hu'' : u ∈ L.verts.map (fun v => v.reroot L.cname (wbRoots L.S d v)) := hu'
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu''
    have hu₀' : u₀ ∈ st.verts.map (fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v) :=
      hu₀
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu₀'
    have hdarts : ∀ y, y ∈ (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).root ::
        (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).ds → y ∈ v.root :: v.ds := by
      intro y hy; split at hy <;> exact hy
    have g₁ := hdarts _ (VRec.mem_reroot _ _ _ h₁)
    have g₂ := hdarts _ (VRec.mem_reroot _ _ _ h₂)
    -- one of the two black corners is not the root
    obtain ⟨y, hy, hby⟩ : ∃ y ∈ v.ds, st.black y = true := by
      rcases List.mem_cons.mp g₁ with e₁ | e₁
      · rcases List.mem_cons.mp g₂ with e₂ | e₂
        · exact absurd (e₁.trans e₂.symm) hne
        · exact ⟨y₂, e₂, hb₂⟩
      · exact ⟨y₁, e₁, hb₁⟩
    have hleaf : st.cname y ∈ v.tree.leaves := by
      rw [CTree.leaves_eq_items, hu.items v hv]
      exact List.mem_filterMap.mpr ⟨Sum.inr (st.cname y), List.mem_flatten.mpr
        ⟨_, List.mem_map_of_mem hy, by simp [OState.cornerItems, hby]⟩, rfl⟩
    have hng : v.tree.isGhost = false := by
      cases hg : v.tree.isGhost
      · rfl
      · rw [CTree.leaves_of_isGhost hg] at hleaf; simp at hleaf
    have hv' : v.tree.NoNil := CTree.noNil_of (hc.1.1 v hv) hng
    have hlift : (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).tree.NoNil := by
      split
      · show (st.liftTree v c).NoNil
        unfold OState.liftTree
        split
        · simp [CTree.NoNil, CForest.NoNilF, hv']
        · exact CTree.NoNil.substAt _ (by simp [CTree.NoNil, CForest.NoNilF]) hv'
      · exact hv'
    generalize (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v) = w at hlift ⊢
    unfold VRec.reroot
    split
    · exact CTree.NoNil.rerootIn _ _ hlift (show (CTree.leaf _).NoNil from trivial)
    · exact hlift
  -- the two re-rooted records
  have hx₁ : (⟨d, L.wbDsX d, (L.wbRecX d).2⟩ : VRec D) ∈ (L.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨d, L.S.left⁻¹ d :: L.S.left⁻¹ (L.S.left⁻¹ d) :: p.1, p.2⟩ : VRec D) ∈ (L.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  have hy₁ : (⟨facePerm L.S d, L.wbDsY d, (L.wbRecY d).2⟩ : VRec D) ∈ (L.wbRooted d).verts := by
    obtain ⟨dsy, Ty, hm⟩ := h.rooted_y inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨facePerm L.S d, L.S.right d :: L.S.left⁻¹ (L.S.right d) :: p.1, p.2⟩ : VRec D) ∈
        (L.wbRooted d).verts) ⟨(dsy, Ty), hm⟩
  have hTx : (L.wbRecX d).2.NoNil := by
    refine key ⟨d, L.wbDsX d, (L.wbRecX d).2⟩ hx₁ d (L.S.left⁻¹ (L.S.left⁻¹ d)) ?_ List.mem_cons_self
      (by simp [OState.wbDsX]) (hst₁.inv.root_black hx₁) h.black_kz
    intro e
    have hnd := hst₁.inv.vert_nodup hx₁
    have hk : L.S.left⁻¹ (L.S.left⁻¹ d) ∈ L.wbDsX d := by simp [OState.wbDsX]
    rw [← e] at hk
    exact (List.nodup_cons.mp hnd).1 hk
  have hTy : (L.wbRecY d).2.NoNil := by
    refine key ⟨facePerm L.S d, L.wbDsY d, (L.wbRecY d).2⟩ hy₁ (facePerm L.S d) (L.S.left⁻¹ (L.S.right d)) ?_
      List.mem_cons_self (by simp [OState.wbDsY]) (hst₁.inv.root_black hy₁) h.black_kb
    intro e
    have hnd := hst₁.inv.vert_nodup hy₁
    have hk : L.S.left⁻¹ (L.S.right d) ∈ L.wbDsY d := by simp [OState.wbDsY]
    rw [← e] at hk
    exact (List.nodup_cons.mp hnd).1 hk
  -- the grafts hold no ghost
  obtain ⟨w₀, hw₀, hdw₀⟩ := h.disk_mem inv
  have h₁ : WBAt (L.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hlegs₁ := h₁.disk_legs hst₁.inv (w := w₀) hw₀ hdw₀
  have grafts : ∀ {r w b : D} {rest : List D} {T : CTree}, (⟨r, w :: b :: rest, T⟩ : VRec D) ∈ (L.wbRooted d).verts →
      T.NoNil → (∀ x ∈ (L.wbRooted d).seg w, ∃ n, x = Sum.inl n) →
      ∀ {ltr' : ℕ → Letter} {avoid : List ℕ} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)},
      BlockFresh ltr' avoid blk →
      ∀ g ∈ (bigonRootParts (T.pushNF blk [] []).1 (L.cname b)).1, g.isGhost = false ∧ g.hasGhost = false := by
    intro r w b rest T hv hT hw ltr' avoid blk hb g hg
    obtain ⟨hpush, -⟩ := CTree.pushNF_spec hb T [] [] List.nodup_nil
    obtain ⟨ks, hks⟩ := hst₁.inv.leaves_first hv rfl hw
    obtain ⟨gs₀, ch₀, rest₀, e₀, hg₀, hch₀⟩ := hpush.bigonRoot hks
    obtain ⟨e, -, -⟩ := Classical.epsilon_spec (p := fun x : List CTree × CTree × List CTree =>
      CTree.copy (CForest.ofList (T.pushNF blk [] []).1) = .copy (CForest.ofList (x.1 ++ x.2.1 :: x.2.2)) ∧
        (∀ g ∈ x.1, g.leaves = []) ∧ x.2.1.IsChain (L.cname b)) ⟨(gs₀, ch₀, rest₀), e₀, hg₀, hch₀⟩
    have e' := CForest.ofList_injective (CTree.copy.inj e)
    refine CTree.pushNF_noGhost blk [] [] hT g ?_
    rw [e']
    exact List.mem_append_left _ hg
  have hgx : ∀ g ∈ (L.wbPartsX d).1, g.isGhost = false ∧ g.hasGhost = false :=
    grafts hx₁ hTx hlegs₁.1 (freshBlock_spec hst₁.supply _)
  have hgy : ∀ g ∈ (L.wbPartsY d).1, g.isGhost = false ∧ g.hasGhost = false :=
    grafts hy₁ hTy hlegs₁.2 (freshBlock_spec hst₁.supply _)
  -- the fringes along the stages
  have G₀ : GhostFreeOn st.C.faceColour st.fringes := fun e he =>
    hc.1.2 e ((uinv_mem_blacks_iff hu e).mpr he)
  have G₅ : GhostFreeOn st.C.faceColour (L.wbStage₅ d).fringes :=
    (G₀.graft _ _ hgx).graft _ _ hgy
  have G₆ : GhostFreeOn st.C.faceColour (L.wbStage₆ Kt d).fringes :=
    G₅.pass _ _ h.black_kb _
  refine ⟨fun e he => G₅ e ?_, fun e he => G₆ e ?_⟩
  · have hbl : (L.wbStage₅ d).blacks = st.blacks := rfl
    rw [hbl] at he
    exact (uinv_mem_blacks_iff hu e).mp he
  · have hbl : (L.wbStage₆ Kt d).blacks = st.blacks.map fun M => M.rotate (turnTo (st.S.right
        (st.S.left⁻¹ (st.S.right d))) M) := rfl
    rw [hbl, mem_flatten_map_rotate] at he
    exact (uinv_mem_blacks_iff hu e).mp he

end SymPlGH.Paper.Section14Record
