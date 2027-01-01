module

public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFree
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv
public import SymPlGH.Decision.Even.Open.StateWBClear

/-!
# The cleared state of a white bigon has no ghost on its fringes (proof of Theorem 14.10, `Clearing`)

Starting from a clean unmarked state (`OState.Clean`), the cleared state of a white bigon of its lift
(`OState.wbClear`) has no fringe tree on a black edge that is or holds a ghost (`wbClear_fringes_ghostFree`):

* the two vertices of the bigon each have two black corners, so their trees have a leaf, are no empty equality
  tensor, and, being clean, have no empty equality tensor anywhere (`CTree.noNil_of`); putting the marks in and
  re-rooting keep this (`CTree.NoNil.substAt`, `CTree.NoNil.rerootIn`);
* the grafts that the clearing moves into the fringes are among the chains of the normal form of these trees, which
  hold no ghost (`CTree.pushNF_noGhost`);
* the two passes move the fringes of a black edge, renamed, onto another edge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **A tree without empty equality tensors in place of a leaf keeps a tree without them.** -/
theorem CTree.NoNil.substAt (k : ℕ) {S : CTree} (hS : S.NoNil) : ∀ {t : CTree}, t.NoNil → (t.substAt k S).NoNil
  | .copy cs, h => ⟨fun e => h.1 (by cases cs <;> simp_all [CForest.substAt]), CForest.NoNilF.substAt k hS h.2⟩
  | .strip _ _ _ c, h => CTree.NoNil.substAt k hS (t := c) h
  | .decoder _ _, h => h
  | .leaf j, _ => by
      simp only [CTree.substAt]
      split
      · exact hS
      · trivial

theorem CForest.NoNilF.substAt (k : ℕ) {S : CTree} (hS : S.NoNil) : ∀ {cs : CForest}, cs.NoNilF →
    (cs.substAt k S).NoNilF
  | .nil, _ => trivial
  | .cons _ _, h => ⟨CTree.NoNil.substAt k hS h.1, CForest.NoNilF.substAt k hS h.2⟩
end

theorem CForest.ofList_injective : ∀ {L M : List CTree}, CForest.ofList L = CForest.ofList M → L = M
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [CForest.ofList] at h
  | _ :: _, [], h => by simp [CForest.ofList] at h
  | a :: L, b :: M, h => by
      simp only [CForest.ofList, CForest.cons.injEq] at h
      rw [h.1, CForest.ofList_injective h.2]

/-- A ghost has no leaf. -/
theorem CTree.leaves_of_isGhost : ∀ {t : CTree}, t.isGhost = true → t.leaves = []
  | .copy .nil, _ => rfl
  | .copy (.cons _ _), h => by simp [CTree.isGhost] at h
  | .strip _ _ _ c, h => by
      simp only [CTree.isGhost] at h
      simp only [CTree.leaves]
      exact CTree.leaves_of_isGhost h
  | .decoder _ _, h => by simp [CTree.isGhost] at h
  | .leaf _, h => by simp [CTree.isGhost] at h

/-- The darts of a re-rooted record are those of the record. -/
theorem VRec.mem_reroot {D : Type} [DecidableEq D] (cn : D → ℕ) (v : VRec D) (r' : D) {y : D}
    (hy : y ∈ (v.reroot cn r').root :: (v.reroot cn r').ds) : y ∈ v.root :: v.ds := by
  unfold VRec.reroot at hy
  split at hy
  · next hr =>
    simp only [List.mem_cons, List.mem_append] at hy ⊢
    rcases hy with rfl | (h | rfl | h)
    · exact Or.inr hr
    · exact Or.inr (List.mem_of_mem_drop h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_take h)
  · exact hy

theorem CTree.isGhost_mapLegs_gf (σ : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs σ).isGhost = t.isGhost
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ c => CTree.isGhost_mapLegs_gf σ c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

mutual
theorem CTree.hasGhost_mapLegs_gf (σ : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs σ).hasGhost = t.hasGhost
  | .copy cs => CForest.hasGhost_mapLegs_gf σ cs
  | .strip _ _ _ c => CTree.hasGhost_mapLegs_gf σ c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.hasGhost_mapLegs_gf (σ : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs σ).hasGhost = cs.hasGhost
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.mapLegs, CForest.hasGhost, CTree.isGhost_mapLegs_gf σ t, CTree.hasGhost_mapLegs_gf σ t,
      CForest.hasGhost_mapLegs_gf σ rest]
end

/-- The fringe of renamed trees has no ghost when the trees have none. -/
theorem m2Renamed_noGhost {fs : List (Bool × CTree)} (h : fs.any fringeHasGhost = false) (yf : List ℕ) :
    (m2Renamed fs yf).any fringeHasGhost = false := by
  unfold m2Renamed
  rw [List.any_map]
  rw [← h]
  congr 1
  funext f
  simp [fringeHasGhost, CTree.isGhost_mapLegs_gf, CTree.hasGhost_mapLegs_gf]

theorem mem_flatten_map_rotate {D : Type} (f : List D → ℕ) (Ls : List (List D)) (e : D) :
    e ∈ (Ls.map fun L => L.rotate (f L)).flatten ↔ e ∈ Ls.flatten := by
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, he⟩
    exact ⟨L, hL, List.mem_rotate.mp he⟩
  · rintro ⟨L, hL, he⟩
    exact ⟨_, ⟨L, hL, rfl⟩, List.mem_rotate.mpr he⟩

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

/-- **The darts of the black faces of an unmarked state are the darts of black colour.** -/
theorem uinv_mem_blacks_iff {st : OState D} (hu : UInv Kt letters decs PM st) (y : D) :
    y ∈ st.blacks.flatten ↔ st.C.faceColour y = true := by
  constructor
  · intro h
    obtain ⟨L, hL, hy⟩ := List.mem_flatten.mp h
    exact (hu.records.blackCycle L hL).2 y hy
  · intro hc
    have := hu.records.face_cover y
    simp only [List.flatten_append, List.mem_append] at this
    rcases this with (h | h) | h
    · exact h
    · obtain ⟨L, hL, hy⟩ := List.mem_flatten.mp h
      rw [(hu.records.whiteCycle L hL).2 y hy] at hc; exact absurd hc (by decide)
    · obtain ⟨L, hL, hy⟩ := List.mem_flatten.mp h
      rw [(hu.records.outerCycle L hL).2 y hy] at hc; exact absurd hc (by decide)

/-- The fringes of a colouring have no ghost on its black darts. -/
def GhostFreeOn (C : D → Bool) (F : D → List (Bool × CTree)) : Prop :=
  ∀ e, C e = true → (F e).any fringeHasGhost = false

theorem GhostFreeOn.graft {C : D → Bool} {F : D → List (Bool × CTree)} (h : GhostFreeOn C F) (x : D) (s : Bool)
    {gs : List CTree} (hg : ∀ g ∈ gs, g.isGhost = false ∧ g.hasGhost = false) :
    GhostFreeOn C (Function.update F x (F x ++ gs.map fun g => (s, g))) := by
  intro e he
  by_cases hx : e = x
  · subst hx
    rw [Function.update_self, List.any_append, h e he, Bool.false_or, List.any_map, List.any_eq_false]
    intro g hgm
    simp [fringeHasGhost, (hg g hgm).1, (hg g hgm).2]
  · rw [Function.update_of_ne hx]
    exact h e he

theorem GhostFreeOn.pass {C : D → Bool} {F : D → List (Bool × CTree)} (h : GhostFreeOn C F) (x₁ x₂ : D)
    (hx₂ : C x₂ = true) (yf : List ℕ) :
    GhostFreeOn C (Function.update (Function.update F x₁ (F x₁ ++ m2Renamed (F x₂) yf)) x₂ []) := by
  intro e he
  by_cases h₂ : e = x₂
  · subst h₂
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne h₂]
    by_cases h₁ : e = x₁
    · subst h₁
      rw [Function.update_self, List.any_append, h e he, Bool.false_or]
      exact m2Renamed_noGhost (h x₂ hx₂) yf
    · rw [Function.update_of_ne h₁]
      exact h e he

/-- **The fringes of the cleared state of a white bigon hold no ghost** on its black edges, when the state before the
lift is clean. -/
theorem wbClear_fringes_ghostFree {st : OState D} {ds : List D} {c d : D}
    (hu : UInv Kt letters decs PM st) (_hp : st.pieces = [.face ds]) (_hs : LiftSpot st ds c)
    (hL : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d) (hc : st.Clean) :
    ∀ e ∈ ((st.liftAt c).wbClear Kt d).blacks.flatten,
      (((st.liftAt c).wbClear Kt d).fringes e).any fringeHasGhost = false := by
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
  have G₇ : GhostFreeOn st.C.faceColour (L.wbClear Kt d).fringes :=
    G₆.pass _ _ h.black_kz _
  intro e he
  refine G₇ e ?_
  have hbl : (L.wbClear Kt d).blacks = ((st.blacks.map fun M => M.rotate (turnTo (st.S.right
      (st.S.left⁻¹ (st.S.right d))) M)).map fun M => M.rotate (turnTo (st.S.right (st.S.left⁻¹ (st.S.left⁻¹ d))) M)) :=
    rfl
  rw [hbl, mem_flatten_map_rotate, mem_flatten_map_rotate] at he
  exact (uinv_mem_blacks_iff hu e).mp he

end SymPlGH.Paper.Section14Record
