module

public import SymPlGH.Paper.Section14RecordMoveWLPClearRoots
public import SymPlGH.Paper.Section14RecordMoveWLPClearMarks
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages

/-!
# The clearing at an unshaded doubled leaf of the lift is a clearing at one vertex (proof of Lemma 14.11)

For the lift of a clean unmarked state with an unshaded doubled leaf at `d`, the record of the hub re-rooted at the
corner `P_x` of `R (L d)` holds no mark, or the two marks of the lift as adjacent children of one COPY vertex, and its
bare tree splits into the grafts, the chain over the leaf of `P_i`, and the rest (`lift_clearAt`): the data of a
clearing at one vertex (`ClearAt`).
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
/-- A tree without empty equality tensors has no ghost and is no ghost. -/
theorem CTree.noGhost_of_noNil : ∀ {t : CTree}, t.NoNil → t.hasGhost = false ∧ t.isGhost = false
  | .copy .nil, h => absurd rfl h.1
  | .copy (.cons u rest), h => ⟨CForest.noGhost_of_noNilF (cs := .cons u rest) h.2, rfl⟩
  | .strip _ _ _ c, h => CTree.noGhost_of_noNil (t := c) h
  | .decoder _ _, _ => ⟨rfl, rfl⟩
  | .leaf _, _ => ⟨rfl, rfl⟩

/-- A forest without empty equality tensors has no ghost. -/
theorem CForest.noGhost_of_noNilF : ∀ {cs : CForest}, cs.NoNilF → cs.hasGhost = false
  | .nil, _ => rfl
  | .cons t rest, h => by
    have h₁ := CTree.noGhost_of_noNil (t := t) h.1
    simp only [CForest.hasGhost, h₁.1, h₁.2, CForest.noGhost_of_noNilF (cs := rest) h.2, Bool.or_self]
end

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem VRec.mem_reroot_iff_wl (cname : Dt → ℕ) (v : VRec Dt) (r' y : Dt) :
    y ∈ (v.reroot cname r').root :: (v.reroot cname r').ds ↔ y ∈ v.root :: v.ds := by
  obtain ⟨j, hj⟩ := v.reroot_list cname r'
  rw [hj, List.mem_rotate]

section Lift

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState Dt}
  {ds : List Dt} {c d : Dt}

/-- The leaf of a black corner of a record of an unmarked state. -/
theorem uinv_black_leaf (hu : UInv Kt letters decs PM st) {u : VRec Dt} (hu' : u ∈ st.verts) {y : Dt} (hy : y ∈ u.ds)
    (hb : st.black y = true) : st.cname y ∈ u.tree.leaves := by
  rw [CTree.mem_leaves_iff_cv, hu.items u hu']
  have hc : st.cornerItems y = [Sum.inr (st.cname y)] := by unfold OState.cornerItems; rw [ite_eq_left hb]
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩

/-- **The clearing at an unshaded doubled leaf of the lift is a clearing at one vertex.** -/
theorem lift_clearAt (laws : KitLaws Kt letters decs) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (spot : LiftSpot st ds c) (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WLPAt (st.liftAt c) d) :
    ClearAt Kt letters decs PM ((st.liftAt c).reroot (rootAt ((st.liftAt c).S.right ((st.liftAt c).S.left d))))
      ((st.liftAt c).S.right ((st.liftAt c).S.left d)) ((st.liftAt c).wlpDsH d) ((st.liftAt c).wlpRecH d).2
      (freshBlock ((st.liftAt c).reroot (rootAt ((st.liftAt c).S.right ((st.liftAt c).S.left d)))).ltr
        ((st.liftAt c).reroot (rootAt ((st.liftAt c).S.right ((st.liftAt c).S.left d)))).rootBareAvoid)
      ((st.liftAt c).wlpParts d).1 (((st.liftAt c).wlpParts d).2.1 :: ((st.liftAt c).wlpParts d).2.2) := by
  set Xl := st.liftAt c with hXl
  set x := Xl.S.right (Xl.S.left d) with hx
  have e := wlpRooted_eq Xl d
  rw [← e]
  have hst₁ := hoi.wlpRooted h
  have hH₁ := wlp_hub_mem hoi.inv h
  obtain ⟨w, hw, -, hlegs⟩ := h.petal hoi.inv
  obtain ⟨st₂, gs, ch, rest, est₂, hpp, hst₂, -, -, -, -, -, hH₂, hg, hch, -⟩ :=
    hst₁.bigonRootNext_spec laws hH₁ hlegs (freshBlock_spec hst₁.supply _)
  have hpp' : (gs, ch, rest) = Xl.wlpParts d := hpp
  have hgs : gs = (Xl.wlpParts d).1 := by rw [← hpp']
  have hchs : ch = (Xl.wlpParts d).2.1 := by rw [← hpp']
  have hrest : rest = (Xl.wlpParts d).2.2 := by rw [← hpp']
  rw [← hgs, ← hchs, ← hrest]
  set T := (Xl.wlpRecH d).2 with hT
  set blk := freshBlock (Xl.wlpRooted d).ltr (Xl.wlpRooted d).rootBareAvoid with hblk
  -- the parts of the bare tree
  have hparts : (T.pushNF blk [] []).1 = gs ++ ch :: rest := by
    have hm : (⟨x, Xl.wlpDsH d, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ : VRec Dt) ∈ st₂.verts := by
      rw [est₂]; exact List.mem_append_right _ List.mem_cons_self
    have hv := eq_of_root_eq hst₂.inv.records hm hH₂ rfl
    simp only [VRec.mk.injEq, CTree.copy.injEq] at hv
    exact CForest.ofList_injective hv.2.2
  -- the chain over the leaf of `P_i`
  have hki : Xl.black (Xl.S.left⁻¹ (Xl.S.right d)) = true := h.black_ki
  have hkm := hoi.inv.cname_mark _ hki
  have hchl := CTree.IsChain.leaves_wl hch
  -- the record of the hub before the re-rooting
  have hmem : (⟨x, Xl.wlpDsH d, T⟩ : VRec Dt) ∈ (Xl.reroot (rootAt x)).verts := by rw [← e]; exact hH₁
  obtain ⟨A, B, v₀, hA, hY, hv, hx₀⟩ := reroot_hub hoi.inv hmem
  have hv₀m : v₀ ∈ Xl.verts := by rw [hA]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨u, hu', hvu⟩ := List.mem_map.mp (show v₀ ∈ st.verts.map fun v =>
    if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec Dt) else v from hv₀m)
  have hur : v₀.root = u.root ∧ v₀.ds = u.ds := by
    rw [← hvu]; split_ifs <;> exact ⟨rfl, rfl⟩
  have hxb : Xl.black x = true := h.black_r₂
  have hnd₁ : (x :: Xl.wlpDsH d).Nodup := hst₁.inv.vert_nodup hH₁
  have hPi : Xl.S.left⁻¹ (Xl.S.right d) ∈ Xl.wlpDsH d := List.mem_cons_of_mem _ List.mem_cons_self
  have hPx : Xl.S.left⁻¹ (Xl.S.right d) ≠ x := fun h' => (List.nodup_cons.mp hnd₁).1 (by rw [← h']; exact hPi)
  have hPu : Xl.S.left⁻¹ (Xl.S.right d) ∈ u.root :: u.ds := by
    rw [← hur.1, ← hur.2, ← VRec.mem_reroot_iff_wl Xl.cname v₀ (rootAt x v₀), hv]
    exact List.mem_cons_of_mem _ hPi
  have hxu : x ∈ u.root :: u.ds := by rw [← hur.1, ← hur.2]; exact hx₀
  -- the old tree has a leaf, so it is no ghost
  have hleaf : ∃ k, k ∈ u.tree.leaves := by
    by_cases hxr : x = u.root
    · have h₂ : Xl.S.left⁻¹ (Xl.S.right d) ∈ u.ds := by
        rcases List.mem_cons.mp hPu with h' | h'
        · exact absurd (h'.trans hxr.symm) hPx
        · exact h'
      exact ⟨_, uinv_black_leaf hu hu' h₂ hki⟩
    · have h₂ : x ∈ u.ds := by
        rcases List.mem_cons.mp hxu with h' | h'
        · exact absurd h' hxr
        · exact h'
      exact ⟨_, uinv_black_leaf hu hu' h₂ hxb⟩
  obtain ⟨k₀, hk₀⟩ := hleaf
  have hNu : u.tree.NoNil := CTree.noNil_of (hcl.1.1 u hu') (CTree.isGhost_of_mem_leaves hk₀)
  have hno : u.tree.NoMarks :=
    ⟨fun h' => uinv_leaf_ne_mark hu hu' h' (Or.inl rfl) rfl, fun h' => uinv_leaf_ne_mark hu hu' h' (Or.inr rfl) rfl⟩
  have hcb : st.black (st.S.left c) = true := by
    have h₁ : st.black (st.S.left c) = !st.black c := by
      unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left c)
    rw [h₁, spot.white]; rfl
  have hcn := hu.cname_mark (st.S.left c) hcb
  -- the lifted tree
  have hN₀ : v₀.tree.NoNil := by
    rw [← hvu]
    split_ifs with hcu
    · show (st.liftTree u c).NoNil
      unfold OState.liftTree
      split_ifs
      · simp [CTree.NoNil, CForest.NoNilF, hNu]
      · exact CTree.NoNil.substAt _ (by simp [CTree.NoNil, CForest.NoNilF]) hNu
    · exact hNu
  have hmk₀ : (c ∈ u.ds → MarkPairIn v₀.tree) ∧ (c ∉ u.ds → v₀.tree.NoMarks) := by
    refine ⟨fun hcu => ?_, fun hcu => ?_⟩
    · rw [← hvu, ite_eq_left hcu]
      have hl : st.S.left c ≠ u.root → st.cname (st.S.left c) ∈ u.tree.leaves := by
        intro hne
        rcases vert_around (uinv_vert_cycle hu hu') hcu with ⟨h', -⟩ | ⟨-, A', B', hds⟩
        · exact absurd h' hne
        · exact uinv_black_leaf hu hu' (by rw [hds]; simp) hcb
      exact markPairIn_liftTree_wl (Kt.strand (st.C.shore u.root)) st u c hno (hu.tree_ok u hu').1
        ((List.nodup_flatMap.mp hu.leaves_nodup).1 u hu') hl hcn
    · rw [← hvu, ite_eq_right hcu]; exact hno
  -- the tree of the hub
  have hfacts : T.NoNil ∧ ((markOne ∉ T.leaves ∧ markTwo ∉ T.leaves) ∨ MarkPairIn T) := by
    by_cases hxd : x ∈ v₀.ds
    · have hrt : rootAt x v₀ = x := by unfold rootAt; rw [ite_eq_left hxd]
      have hrec := hoi.inv.reroot_record hv₀m hxd hxb
      rw [hrt] at hv
      rw [hv] at hrec
      rw [v₀.reroot_of_mem Xl.cname x hxd] at hv
      simp only [VRec.mk.injEq] at hv
      obtain ⟨-, -, hTe⟩ := hv
      have hrb : Xl.black v₀.root = true := hoi.inv.root_black hv₀m
      have kin : Xl.cname x ∈ v₀.tree.leaves := by
        rw [CTree.mem_leaves_iff_cv, hoi.inv.items v₀ hv₀m]
        have hc : Xl.cornerItems x = [Sum.inr (Xl.cname x)] := by unfold OState.cornerItems; rw [ite_eq_left hxb]
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hxd, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩
      refine ⟨by rw [← hTe]; exact CTree.NoNil.rerootIn _ _ hN₀ trivial, ?_⟩
      by_cases hcu : c ∈ u.ds
      · right
        rw [← hTe]
        have hk := hoi.inv.cname_mark x hxb
        have hρ := hoi.inv.cname_mark _ hrb
        exact markPairIn_rerootIn_wl _ hk (hmk₀.1 hcu) (hoi.inv.tree_ok v₀ hv₀m).1 kin _
          ⟨by simpa [CTree.leaves] using hρ.1.symm, by simpa [CTree.leaves] using hρ.2.symm⟩
      · left
        have hn₀ := hmk₀.2 hcu
        have hmk : ∀ m, (m = markOne ∨ m = markTwo) → m ∉ v₀.tree.leaves → m ∉ T.leaves := by
          intro m hm hm0 hmT
          have h₁ : m ≠ Xl.cname x := by
            rcases hm with rfl | rfl
            · exact fun h' => (hoi.inv.cname_mark x hxb).1 h'.symm
            · exact fun h' => (hoi.inv.cname_mark x hxb).2 h'.symm
          have h₂ : m ≠ Xl.cname v₀.root := by
            rcases hm with rfl | rfl
            · exact fun h' => (hoi.inv.cname_mark _ hrb).1 h'.symm
            · exact fun h' => (hoi.inv.cname_mark _ hrb).2 h'.symm
          rw [CTree.mem_leaves_iff_cv] at hmT hm0
          exact hm0 ((hrec.2.2.2 m h₁ h₂).mp hmT)
        exact ⟨hmk markOne (.inl rfl) hn₀.1, hmk markTwo (.inr rfl) hn₀.2⟩
    · have hrt : rootAt x v₀ = v₀.root := by unfold rootAt; rw [ite_eq_right hxd]
      rw [hrt, v₀.reroot_of_not_mem Xl.cname _ (List.nodup_cons.mp (hoi.inv.vert_nodup hv₀m)).1] at hv
      have hTe : v₀.tree = T := by rw [hv]
      rw [← hTe]
      refine ⟨hN₀, ?_⟩
      by_cases hcu : c ∈ u.ds
      · exact .inr (hmk₀.1 hcu)
      · exact .inl (hmk₀.2 hcu)
  have hng := CTree.noGhost_of_noNil hfacts.1
  refine ⟨hst₁.inv, hH₁, ?_, hng.1, hng.2, hcl.1.2, freshBlock_spec hst₁.supply _, hparts, hg, ?_⟩
  · rcases hfacts.2 with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', fun c' hc' => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
        subst hc'
        exact CTree.IsChain.not_markChain_wl hch hkm⟩
  · intro c' hc'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
    subst hc'
    rw [hchl]
    simp

end Lift

end SymPlGH.Paper.Section14Record
