module

public import SymPlGH.Paper.Section14RecordMoveWBClearLegless

/-!
# The cleared state of a white bigon has legless ghosts (proof of Theorem 14.10, `Clearing`)

`wbClear_leglessGhosts`: for a clean state with the unmarked invariant, the lift at a white corner of its outer face
cleared at a white bigon has only legless ghosts. The two root trees of the bigon hold no empty equality tensor
(`wbClear_root_noNil`), the other records are lifted records of the state (`wbClear_others`), and the fringes hold no
ghost (`wbClear_fringes_ghostFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

theorem noNil_stackOn_leaf : ∀ (ps : SymPlGH.Decision.Even.Open.StripStack) (k : ℕ),
    (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k)).NoNil
  | [], _ => trivial
  | _ :: ps, k => noNil_stackOn_leaf ps k

/-- **A lifted record of a clean state has legless ghosts.** -/
theorem lifted_leglessGhosts {st : OState D} (hu : UInv Kt letters decs PM st) (hc : st.Clean) {c : D}
    (hcw : st.black c = false) {u : VRec D} (hu' : u ∈ st.verts) :
    (if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec D) else u).tree.LeglessGhosts := by
  have hT : u.tree.LeglessGhosts := CTree.leglessGhosts_of_noGhostStrip (hc.2 u hu')
  split
  · rename_i hcd
    show (st.liftTree u c).LeglessGhosts
    unfold OState.liftTree
    split
    · exact ⟨trivial, trivial, hT, trivial⟩
    · rename_i hne
      -- the corner before `c` is a black corner of the vertex, so the tree has its leaf
      have hcyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) := hu.records.vertCycle (u.root, u.ds)
        (List.mem_map_of_mem hu')
      have hl : st.S.left c ∈ u.root :: u.ds := by
        have := hcyc.inv_apply_mem (List.mem_cons_of_mem _ hcd)
        simpa using this
      have hld : st.S.left c ∈ u.ds := by
        rcases List.mem_cons.mp hl with h | h
        · exact absurd h hne
        · exact h
      have hbl : st.black (st.S.left c) = true := by
        unfold OState.black at hcw ⊢
        rw [st.C.colour_at_next_vertex, hcw]; rfl
      have hleaf : st.cname (st.S.left c) ∈ u.tree.leaves := by
        rw [CTree.leaves_eq_items, hu.items u hu']
        exact List.mem_filterMap.mpr ⟨Sum.inr (st.cname (st.S.left c)), List.mem_flatten.mpr
          ⟨_, List.mem_map_of_mem hld, by simp [OState.cornerItems, hbl]⟩, rfl⟩
      have hng : u.tree.isGhost = false := by
        cases hg : u.tree.isGhost
        · rfl
        · rw [CTree.leaves_of_isGhost hg] at hleaf; simp at hleaf
      have hN : u.tree.NoNil := CTree.noNil_of (hc.1.1 u hu') hng
      exact CTree.leglessGhosts_of_noNil (CTree.NoNil.substAt _
        (by simp [CTree.NoNil, CForest.NoNilF]) hN)
  · exact hT

/-- **The cleared state of the lift of a clean state at a white bigon has legless ghosts.** -/
theorem wbClear_leglessGhosts (laws : KitLaws Kt letters decs) {st : OState D} {ds : List D} {c d : D}
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (hs : LiftSpot st ds c)
    (hL : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d) (hc : st.Clean) :
    ((st.liftAt c).wbClear Kt d).LeglessGhosts := by
  have hfr := wbClear_fringes_ghostFree hu hp hs hL h hc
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
      ∀ g ∈ (bigonRootParts (T.pushNF blk [] []).1 (L.cname b)).2.2, g.isGhost = false ∧ g.hasGhost = false := by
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
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hg)
  have hrx : ∀ g ∈ (L.wbPartsX d).2.2, g.isGhost = false ∧ g.hasGhost = false :=
    grafts hx₁ hTx hlegs₁.1 (freshBlock_spec hst₁.supply _)
  have hry : ∀ g ∈ (L.wbPartsY d).2.2, g.isGhost = false ∧ g.hasGhost = false :=
    grafts hy₁ hTy hlegs₁.2 (freshBlock_spec hst₁.supply _)
  obtain ⟨hoi, -, -, -, -, -, hvx, hvy, -, -⟩ := h.wbClear_spec laws hL
  refine ⟨fun u hu' => ?_, fun e he f hf => leglessGhosts_of_fringe (hfr e he) f hf⟩
  have rootTree : ∀ (ps : SymPlGH.Decision.Even.Open.StripStack) (k : ℕ) (rest : List CTree),
      (∀ g ∈ rest, g.isGhost = false ∧ g.hasGhost = false) →
      (CTree.copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) :: rest))).LeglessGhosts := by
    intro ps k rest hr
    refine CTree.leglessGhosts_of_noNil ⟨by simp [CForest.ofList], ?_⟩
    refine CForest.noNilF_ofList _ fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact noNil_stackOn_leaf ps k
    · exact CTree.noNil_of (hr t ht).2 (hr t ht).1
  by_cases h₁ : u.root = d
  · rw [hoi.inv.eq_of_root hu' hvx h₁]
    exact rootTree _ _ _ hrx
  by_cases h₂ : u.root = facePerm L.S d
  · rw [hoi.inv.eq_of_root hu' hvy h₂]
    exact rootTree _ _ _ hry
  have hu₁ := wbClear_others laws hL h hu' h₁ h₂
  have hu'' : u ∈ L.verts.map (fun v => v.reroot L.cname (wbRoots L.S d v)) := hu₁
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu''
  have hv' : v ∈ st.verts.map (fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v) := hv
  obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv'
  set w := (if c ∈ v₀.ds then (⟨v₀.root, v₀.ds, st.liftTree v₀ c⟩ : VRec D) else v₀) with hw
  have hrr : ∀ r', r' ∈ w.root :: w.ds → (w.reroot L.cname r').root = r' := by
    intro r' hr'
    unfold VRec.reroot
    split_ifs with hh
    · rfl
    · rcases List.mem_cons.mp hr' with e | e
      · exact e.symm
      · exact absurd e hh
  have hwr : w.reroot L.cname (wbRoots L.S d w) = w := by
    by_cases e₁ : d ∈ w.root :: w.ds
    · have : wbRoots L.S d w = d := by unfold wbRoots; rw [if_pos e₁]
      exact absurd ((congrArg (fun r' => (w.reroot L.cname r').root) this).trans (hrr d e₁)) h₁
    by_cases e₂ : facePerm L.S d ∈ w.root :: w.ds
    · have : wbRoots L.S d w = facePerm L.S d := by unfold wbRoots; rw [if_neg e₁, if_pos e₂]
      exact absurd ((congrArg (fun r' => (w.reroot L.cname r').root) this).trans (hrr _ e₂)) h₂
    have : wbRoots L.S d w = w.root := by unfold wbRoots; rw [if_neg e₁, if_neg e₂]
    rw [this]
    unfold VRec.reroot
    rw [if_neg]
    intro hm
    have hnd := inv.vert_nodup hv
    exact (List.nodup_cons.mp hnd).1 hm
  rw [hwr]
  exact lifted_leglessGhosts hu hc hs.white hv₀

end SymPlGH.Paper.Section14Record
