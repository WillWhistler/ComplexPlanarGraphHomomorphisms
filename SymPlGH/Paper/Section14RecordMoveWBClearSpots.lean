module

public import SymPlGH.Paper.Section14RecordMoveWBClearClears
public import SymPlGH.Paper.Section14RecordMoveWBClearMarks
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages
public import SymPlGH.Paper.Section14RecordMoveWBClearRootSafe
public import SymPlGH.Paper.Section14RecordMoveWBClearReorder
public import SymPlGH.Paper.Section14RecordMoveWBClearRerootComm
public import SymPlGH.Paper.Section14RecordMoveClearVertexCanon
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv

/-!
# The two clearings of a white bigon are clearings at one vertex (proof of Theorem 14.10, `Clearing`)

The tree of a vertex of the lift of a clean unmarked state, re-rooted at a black corner of a vertex with two black
corners, has no empty equality tensor, and either no marks or its two marks paired (`lift_reroot_facts`). So the
clearing of the vertex of `d`, on the lift re-rooted at `d`, and the clearing of the vertex of `φ d`, on the state after
the first clearing re-rooted at `φ d`, are clearings at one vertex (`ClearAt`): `wbClearAt_x`, `wbClearAt_y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

mutual
theorem CTree.noGhost_of_noNil_wb : ∀ {t : CTree}, t.NoNil → t.hasGhost = false ∧ t.isGhost = false
  | .copy .nil, h => absurd rfl h.1
  | .copy (.cons t rest), h => by
    have h₁ := CTree.noGhost_of_noNil_wb (t := t) h.2.1
    have h₂ := CForest.noGhost_of_noNilF_wb (cs := rest) h.2.2
    simp [CTree.hasGhost, CForest.hasGhost, CTree.isGhost, h₁.1, h₁.2, h₂]
  | .strip _ _ _ c, h => by
    have := CTree.noGhost_of_noNil_wb (t := c) h
    simpa [CTree.hasGhost, CTree.isGhost] using this
  | .decoder _ _, _ => ⟨rfl, rfl⟩
  | .leaf _, _ => ⟨rfl, rfl⟩
termination_by t => sizeOf t
theorem CForest.noGhost_of_noNilF_wb : ∀ {cs : CForest}, cs.NoNilF → cs.hasGhost = false
  | .nil, _ => rfl
  | .cons t rest, h => by
    have h₁ := CTree.noGhost_of_noNil_wb (t := t) h.1
    have h₂ := CForest.noGhost_of_noNilF_wb (cs := rest) h.2
    simp [CForest.hasGhost, h₁.1, h₁.2, h₂]
termination_by cs => sizeOf cs
end

section Lift

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState Dt}
  {ds : List Dt} {c : Dt}

/-- The leaf of a black corner of a record of an unmarked state. -/
theorem uinv_black_leaf_wb (hu : UInv Kt letters decs PM st) {u : VRec Dt} (hu' : u ∈ st.verts) {y : Dt}
    (hy : y ∈ u.ds) (hb : st.black y = true) : st.cname y ∈ u.tree.leaves := by
  rw [CTree.mem_leaves_iff_cv, hu.items u hu']
  have hc : st.cornerItems y = [Sum.inr (st.cname y)] := by unfold OState.cornerItems; rw [ite_eq_left hb]
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩

/-- **A record of the lift, re-rooted at a black corner `x` of a vertex with a second black corner `y`**: its tree
has no empty equality tensor, and no marks or its two marks paired. -/
theorem lift_reroot_facts (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) {v₀ : VRec Dt} (hv₀m : v₀ ∈ (st.liftAt c).verts) {x y : Dt}
    (hx : x ∈ v₀.root :: v₀.ds) (hy : y ∈ v₀.root :: v₀.ds) (hyx : y ≠ x)
    (hxb : st.black x = true) (hyb : st.black y = true) :
    (v₀.reroot (st.liftAt c).cname (rootAt x v₀)).tree.NoNil ∧
      ((markOne ∉ (v₀.reroot (st.liftAt c).cname (rootAt x v₀)).tree.leaves ∧
        markTwo ∉ (v₀.reroot (st.liftAt c).cname (rootAt x v₀)).tree.leaves) ∨
        MarkPairIn (v₀.reroot (st.liftAt c).cname (rootAt x v₀)).tree) := by
  set Xl := st.liftAt c with hXl
  obtain ⟨u, hu', hvu⟩ := List.mem_map.mp (show v₀ ∈ st.verts.map fun v =>
    if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec Dt) else v from hv₀m)
  have hur : v₀.root = u.root ∧ v₀.ds = u.ds := by
    rw [← hvu]; split_ifs <;> exact ⟨rfl, rfl⟩
  have hxu : x ∈ u.root :: u.ds := by rw [← hur.1, ← hur.2]; exact hx
  have hyu : y ∈ u.root :: u.ds := by rw [← hur.1, ← hur.2]; exact hy
  -- the old tree has a leaf, so it is no ghost
  have hleaf : ∃ k, k ∈ u.tree.leaves := by
    by_cases hxr : x = u.root
    · have h₂ : y ∈ u.ds := by
        rcases List.mem_cons.mp hyu with h' | h'
        · exact absurd (h'.trans hxr.symm) hyx
        · exact h'
      exact ⟨_, uinv_black_leaf_wb hu hu' h₂ hyb⟩
    · have h₂ : x ∈ u.ds := by
        rcases List.mem_cons.mp hxu with h' | h'
        · exact absurd h' hxr
        · exact h'
      exact ⟨_, uinv_black_leaf_wb hu hu' h₂ hxb⟩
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
        · exact uinv_black_leaf_wb hu hu' (by rw [hds]; simp) hcb
      exact markPairIn_liftTree (Kt.strand (st.C.shore u.root)) st u c hno (hu.tree_ok u hu').1
        ((List.nodup_flatMap.mp hu.leaves_nodup).1 u hu') hl hcn
    · rw [← hvu, ite_eq_right hcu]; exact hno
  have hxb' : Xl.black x = true := hxb
  by_cases hxd : x ∈ v₀.ds
  · have hrt : rootAt x v₀ = x := by unfold rootAt; rw [ite_eq_left hxd]
    have hrec := hoi.inv.reroot_record hv₀m hxd hxb'
    rw [hrt]
    have hrb : Xl.black v₀.root = true := hoi.inv.root_black hv₀m
    have hTe : (v₀.reroot Xl.cname x).tree = v₀.tree.rerootIn (Xl.cname x) (.leaf (Xl.cname v₀.root)) := by
      rw [v₀.reroot_of_mem Xl.cname x hxd]
    have kin : Xl.cname x ∈ v₀.tree.leaves := by
      rw [CTree.mem_leaves_iff_cv, hoi.inv.items v₀ hv₀m]
      have hc : Xl.cornerItems x = [Sum.inr (Xl.cname x)] := by unfold OState.cornerItems; rw [ite_eq_left hxb']
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hxd, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩
    refine ⟨by rw [hTe]; exact CTree.NoNil.rerootIn _ _ hN₀ trivial, ?_⟩
    by_cases hcu : c ∈ u.ds
    · right
      rw [hTe]
      have hk := hoi.inv.cname_mark x hxb'
      have hρ := hoi.inv.cname_mark _ hrb
      exact markPairIn_rerootIn _ hk (hmk₀.1 hcu) (hoi.inv.tree_ok v₀ hv₀m).1 kin _
        ⟨by simpa [CTree.leaves] using hρ.1.symm, by simpa [CTree.leaves] using hρ.2.symm⟩
    · left
      have hn₀ := hmk₀.2 hcu
      have hmk : ∀ m, (m = markOne ∨ m = markTwo) → m ∉ v₀.tree.leaves →
          m ∉ (v₀.reroot Xl.cname x).tree.leaves := by
        intro m hm hm0 hmT
        have h₁ : m ≠ Xl.cname x := by
          rcases hm with rfl | rfl
          · exact fun h' => (hoi.inv.cname_mark x hxb').1 h'.symm
          · exact fun h' => (hoi.inv.cname_mark x hxb').2 h'.symm
        have h₂ : m ≠ Xl.cname v₀.root := by
          rcases hm with rfl | rfl
          · exact fun h' => (hoi.inv.cname_mark _ hrb).1 h'.symm
          · exact fun h' => (hoi.inv.cname_mark _ hrb).2 h'.symm
        rw [CTree.mem_leaves_iff_cv] at hmT hm0
        exact hm0 ((hrec.2.2.2 m h₁ h₂).mp hmT)
      exact ⟨hmk markOne (.inl rfl) hn₀.1, hmk markTwo (.inr rfl) hn₀.2⟩
  · have hrt : rootAt x v₀ = v₀.root := by unfold rootAt; rw [ite_eq_right hxd]
    rw [hrt, v₀.reroot_of_not_mem Xl.cname _ (List.nodup_cons.mp (hoi.inv.vert_nodup hv₀m)).1]
    refine ⟨hN₀, ?_⟩
    by_cases hcu : c ∈ u.ds
    · exact .inr (hmk₀.1 hcu)
    · exact .inl (hmk₀.2 hcu)

/-- **The clearing of the vertex of `d` is a clearing at one vertex**: on the lift re-rooted at `d`. -/
theorem wbClearAt_x (laws : KitLaws Kt letters decs) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (spot : LiftSpot st ds c) (hoi : OpenInv Kt letters decs PM (st.liftAt c)) {d : Dt} (h : WBAt (st.liftAt c) d) :
    ClearAt Kt letters decs PM ((st.liftAt c).reroot (rootAt d)) d ((st.liftAt c).wbDsX d) ((st.liftAt c).wbRecX d).2
      (freshBlock ((st.liftAt c).wbRooted d).ltr ((st.liftAt c).wbRooted d).rootBareAvoid)
      ((st.liftAt c).wbPartsX d).1 (((st.liftAt c).wbPartsX d).2.1 :: ((st.liftAt c).wbPartsX d).2.2) := by
  set X := st.liftAt c with hXl
  have inv := hoi.inv
  have hst₁ := hoi.wbRooted h
  have h₁ : WBAt (X.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hx₁ : (⟨d, X.wbDsX d, (X.wbRecX d).2⟩ : VRec Dt) ∈ (X.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List Dt × CTree =>
      (⟨d, X.S.left⁻¹ d :: X.S.left⁻¹ (X.S.left⁻¹ d) :: p.1, p.2⟩ : VRec Dt) ∈ (X.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  obtain ⟨w₀, hw₀, hdw₀⟩ := h.disk_mem inv
  have hlegs₁ := h₁.disk_legs hst₁.inv (w := w₀) hw₀ hdw₀
  set y := SymPlGH.Decision.Even.Open.facePerm X.S d with hy
  have hdy : ∀ v ∈ X.verts, d ∈ v.root :: v.ds → y ∉ v.root :: v.ds := fun v hv hd hy' =>
    h.not_sameVertex (inv.record_sameCycle hv (by simpa [recordHas] using hd) (by simpa [recordHas, hy] using hy'))
  have hnd : ∀ v ∈ X.verts, (v.root :: v.ds).Nodup := fun v hv => inv.vert_nodup hv
  have hW : (X.reroot (rootAtD d)).reroot (rootAtD y) = X.wbRooted d := reroot_reroot_wbRooted X d hdy hnd
  set A := X.reroot (rootAtD d) with hA
  have invA : StateInv Kt letters decs PM A := inv.reroot fun v hv hm => by
    unfold rootAtD at hm ⊢
    by_cases hdv : d ∈ v.ds
    · rw [if_pos hdv]; exact h.black_d
    · rw [if_neg hdv]; exact inv.root_black hv
  have hstA : OpenInv Kt letters decs PM A := ⟨invA, hoi.marks.reroot _, hoi.roots.reroot _, hoi.supply⟩
  have hndA : ∀ v ∈ A.verts, (v.root :: v.ds).Nodup := fun v hv => invA.vert_nodup hv
  have hyX : y ∉ d :: X.wbDsX d := fun hy' =>
    h.not_sameVertex (hst₁.inv.record_sameCycle hx₁ (by simp [recordHas]) (by simpa [recordHas, hy] using hy'))
  have hxA : (⟨d, X.wbDsX d, (X.wbRecX d).2⟩ : VRec Dt) ∈ A.verts :=
    mem_of_mem_reroot_miss hndA (by rw [hW]; exact hx₁) hyX
  obtain ⟨B, gs, ch, rest, eB, hpB, hstB, -, -, -, -, -, hxB, hgB, hch, -⟩ :=
    hstA.bigonRootNext_spec laws hxA hlegs₁.1 (freshBlock_spec hstA.supply _)
  have epx : (gs, ch, rest) = X.wbPartsX d := hpB
  obtain rfl : gs = (X.wbPartsX d).1 := by rw [← epx]
  obtain rfl : ch = (X.wbPartsX d).2.1 := by rw [← epx]
  obtain rfl : rest = (X.wbPartsX d).2.2 := by rw [← epx]
  set T := (X.wbRecX d).2 with hT
  set blk := freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid with hblk
  -- the parts of the bare tree
  have hparts : (T.pushNF blk [] []).1 = (X.wbPartsX d).1 ++ (X.wbPartsX d).2.1 :: (X.wbPartsX d).2.2 := by
    have hm : (⟨d, X.wbDsX d, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ : VRec Dt) ∈ B.verts := by
      rw [eB]; exact List.mem_append_right _ List.mem_cons_self
    have hv := eq_of_root_eq hstB.inv.records hm hxB rfl
    simp only [VRec.mk.injEq, CTree.copy.injEq] at hv
    exact CForest.ofList_injective hv.2.2
  -- the chain over the leaf of the deleted corner
  have hkb : X.black (X.S.left⁻¹ (X.S.left⁻¹ d)) = true := h.black_kz
  have hkm := inv.cname_mark _ hkb
  have hchl := CTree.IsChain.leaves_wb hch
  -- the tree of `d`
  have hxA' : (⟨d, X.wbDsX d, T⟩ : VRec Dt) ∈ X.verts.map fun v => v.reroot X.cname (rootAtD d v) := hxA
  obtain ⟨v₀, hv₀m, hv₀⟩ := List.mem_map.mp hxA'
  have hnX : (d :: X.wbDsX d).Nodup := hst₁.inv.vert_nodup hx₁
  have hkX : X.S.left⁻¹ (X.S.left⁻¹ d) ∈ X.wbDsX d := List.mem_cons_of_mem _ List.mem_cons_self
  have hkd : X.S.left⁻¹ (X.S.left⁻¹ d) ≠ d := fun e => (List.nodup_cons.mp hnX).1 (by
    have h2 := hkX; rw [e] at h2; exact h2)
  have hdv : d ∈ v₀.root :: v₀.ds := by
    rw [← VRec.mem_reroot_iff_wb X.cname v₀ (rootAtD d v₀), hv₀]; exact List.mem_cons_self
  have hkv : X.S.left⁻¹ (X.S.left⁻¹ d) ∈ v₀.root :: v₀.ds := by
    rw [← VRec.mem_reroot_iff_wb X.cname v₀ (rootAtD d v₀), hv₀]; exact List.mem_cons_of_mem _ hkX
  have hfacts := lift_reroot_facts hu hcl spot hoi hv₀m hdv hkv hkd h.black_d hkb
  have hTe : (v₀.reroot X.cname (rootAt d v₀)).tree = T := by
    have : (v₀.reroot X.cname (rootAtD d v₀)).tree = T := by rw [hv₀]
    exact this
  rw [hTe] at hfacts
  have hng := CTree.noGhost_of_noNil_wb hfacts.1
  refine ⟨invA, hxA, ?_, hng.1, hng.2, hcl.1.2, freshBlock_spec hstA.supply _, hparts, hgB, ?_⟩
  · rcases hfacts.2 with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', fun c' hc' => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
        subst hc'
        exact CTree.IsChain.not_markChain hch hkm⟩
  · intro c' hc'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
    subst hc'
    rw [hchl]
    simp

/-- **The clearing of the vertex of `φ d` is a clearing at one vertex**: on the state after the clearing of the
vertex of `d`, re-rooted at `φ d`. -/
theorem wbClearAt_y (laws : KitLaws Kt letters decs) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (spot : LiftSpot st ds c) (hoi : OpenInv Kt letters decs PM (st.liftAt c)) {d : Dt} (h : WBAt (st.liftAt c) d) :
    ClearAt Kt letters decs PM ((wbClearX (st.liftAt c) d).reroot
        (rootAt (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)))
      (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d) ((st.liftAt c).wbDsY d) ((st.liftAt c).wbRecY d).2
      (freshBlock ((st.liftAt c).wbStage₂ d).ltr ((st.liftAt c).wbStage₂ d).rootBareAvoid)
      ((st.liftAt c).wbPartsY d).1 (((st.liftAt c).wbPartsY d).2.1 :: ((st.liftAt c).wbPartsY d).2.2) := by
  set X := st.liftAt c with hXl
  have inv := hoi.inv
  have hne₁ : SymPlGH.Decision.Even.Open.facePerm X.S d ≠ d := h.phi_ne
  have hst₁ := hoi.wbRooted h
  have h₁ : WBAt (X.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hx₁ : (⟨d, X.wbDsX d, (X.wbRecX d).2⟩ : VRec Dt) ∈ (X.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List Dt × CTree =>
      (⟨d, X.S.left⁻¹ d :: X.S.left⁻¹ (X.S.left⁻¹ d) :: p.1, p.2⟩ : VRec Dt) ∈ (X.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  have hy₁ : (⟨SymPlGH.Decision.Even.Open.facePerm X.S d, X.wbDsY d, (X.wbRecY d).2⟩ : VRec Dt) ∈
      (X.wbRooted d).verts := by
    obtain ⟨dsy, Ty, hm⟩ := h.rooted_y inv
    exact Classical.epsilon_spec (p := fun p : List Dt × CTree =>
      (⟨SymPlGH.Decision.Even.Open.facePerm X.S d, X.S.right d :: X.S.left⁻¹ (X.S.right d) :: p.1, p.2⟩ :
        VRec Dt) ∈ (X.wbRooted d).verts) ⟨(dsy, Ty), hm⟩
  obtain ⟨w₀, hw₀, hdw₀⟩ := h.disk_mem inv
  have hlegs₁ := h₁.disk_legs hst₁.inv (w := w₀) hw₀ hdw₀
  -- the root tree of `d` made bare, on the re-rooted state
  obtain ⟨st₂, gsx, chx, restx, est₂, hpx, hst₂, -, base₂, blacks₂, whites₂, cname₂, hx₂, hgx, hchx, oth₂⟩ :=
    hst₁.bigonRootNext_spec laws hx₁ hlegs₁.1 (freshBlock_spec hst₁.supply _)
  have base₂' : st₂.base = X.base := base₂
  have hS₂ : st₂.S = X.S := OState.S_of_base base₂'
  have hy₂ := oth₂ _ hy₁ hne₁
  obtain ⟨w₂, hw₂, ew₂⟩ := mem_whites_of_map (f := id) whites₂ hw₀
  have hdw₂ : d ∈ w₂.ds := by rw [ew₂]; exact hdw₀
  have h₂ := h.of_base base₂' hst₂.inv ⟨w₂, hw₂, hdw₂⟩
  have hlegs₂ := h₂.disk_legs hst₂.inv hw₂ hdw₂
  rw [hS₂] at hlegs₂
  have e₂ : st₂ = X.wbStage₂ d := est₂
  have epx : (gsx, chx, restx) = X.wbPartsX d := hpx
  -- the re-rooting at `φ d` after the first clearing
  set y := SymPlGH.Decision.Even.Open.facePerm X.S d with hy
  have hdy : ∀ v ∈ X.verts, d ∈ v.root :: v.ds → y ∉ v.root :: v.ds := fun v hv hd hy' =>
    h.not_sameVertex (inv.record_sameCycle hv (by simpa [recordHas] using hd) (by simpa [recordHas, hy] using hy'))
  have hnd : ∀ v ∈ X.verts, (v.root :: v.ds).Nodup := fun v hv => inv.vert_nodup hv
  have hW : (X.reroot (rootAtD d)).reroot (rootAtD y) = X.wbRooted d := reroot_reroot_wbRooted X d hdy hnd
  set A := X.reroot (rootAtD d) with hA
  have invA : StateInv Kt letters decs PM A := inv.reroot fun v hv hm => by
    unfold rootAtD at hm ⊢
    by_cases hdv : d ∈ v.ds
    · rw [if_pos hdv]; exact h.black_d
    · rw [if_neg hdv]; exact inv.root_black hv
  have hndA : ∀ v ∈ A.verts, (v.root :: v.ds).Nodup := fun v hv => invA.vert_nodup hv
  have hyX : y ∉ d :: X.wbDsX d := fun hy' =>
    h.not_sameVertex (hst₁.inv.record_sameCycle hx₁ (by simp [recordHas]) (by simpa [recordHas, hy] using hy'))
  have hnX : (d :: X.wbDsX d).Nodup := hst₁.inv.vert_nodup hx₁
  have hxA : (⟨d, X.wbDsX d, (X.wbRecX d).2⟩ : VRec Dt) ∈ A.verts :=
    mem_of_mem_reroot_miss hndA (by rw [hW]; exact hx₁) hyX
  have hndW : (A.verts.map fun v => v.reroot A.cname (rootAtD y v)).Nodup := by
    have := StateInv.verts_nodup' hst₁.inv
    rw [← hW] at this; exact this
  have step1 := reroot_bigonRootNext (f := rootAtD y) A hxA hndW (reroot_fix_miss _ hnX hyX)
    (blk := freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid) (reroot_fix_miss _ hnX hyX)
  have hS2 : (A.bigonRootNext d (X.wbDsX d) (X.wbRecX d).2
      (freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid)).reroot (rootAtD y) = st₂ := by
    rw [← step1, hW, e₂]; rfl
  obtain rfl : gsx = (X.wbPartsX d).1 := by rw [← epx]
  obtain rfl : chx = (X.wbPartsX d).2.1 := by rw [← epx]
  obtain rfl : restx = (X.wbPartsX d).2.2 := by rw [← epx]
  set B := A.bigonRootNext d (X.wbDsX d) (X.wbRecX d).2
    (freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid) with hB
  have hBv : ∀ v ∈ B.verts, (v.root :: v.ds).Nodup := by
    intro v hv
    have hsp := listSplit_spec hxA
    have hv' : v ∈ (listSplit A.verts ⟨d, X.wbDsX d, (X.wbRecX d).2⟩).1 ++
        ⟨d, X.wbDsX d, .copy (CForest.ofList ((X.wbRecX d).2.pushNF
          (freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid) [] []).1)⟩ ::
        (listSplit A.verts ⟨d, X.wbDsX d, (X.wbRecX d).2⟩).2 := hv
    rcases List.mem_append.mp hv' with h' | h'
    · exact hndA v (by rw [hsp]; exact List.mem_append_left _ h')
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact hnX
      · exact hndA v (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h'))
  have hxB : (⟨d, X.wbDsX d, .copy (CForest.ofList ((X.wbPartsX d).1 ++ (X.wbPartsX d).2.1 ::
      (X.wbPartsX d).2.2))⟩ : VRec Dt) ∈ B.verts :=
    mem_of_mem_reroot_miss hBv (by rw [hS2]; exact hx₂) hyX
  have hndB : (B.verts.map fun v => v.reroot B.cname (rootAtD y v)).Nodup := by
    have := StateInv.verts_nodup' hst₂.inv
    rw [← hS2] at this; exact this
  have step2 := reroot_graftOutNext (f := rootAtD y) B hxB hndB (reroot_fix_miss _ hnX hyX)
    (reroot_fix_miss _ hnX hyX)
  have hG : (wbClearX X d).reroot (rootAt y) = st₂.graftOutNext d (X.wbDsX d) (X.wbPartsX d).1
      ((X.wbPartsX d).2.1 :: (X.wbPartsX d).2.2) := by
    show (B.graftOutNext d (X.wbDsX d) (X.wbPartsX d).1 ((X.wbPartsX d).2.1 :: (X.wbPartsX d).2.2)).reroot
      (rootAtD y) = _
    rw [← step2, hS2]
  rw [hG]
  -- the state after the first clearing
  obtain ⟨G, eG₀, hstG, -, baseG, blacksG, -, cnameG, -, othG⟩ := hst₂.graftOutNext_spec laws hx₂ hgx
  have eG : G = st₂.graftOutNext d (X.wbDsX d) (X.wbPartsX d).1 ((X.wbPartsX d).2.1 :: (X.wbPartsX d).2.2) := eG₀
  rw [← eG]
  have hyG := othG _ hy₂ hne₁
  have hbG : BlockFresh G.ltr G.rootBareAvoid (freshBlock (X.wbStage₂ d).ltr (X.wbStage₂ d).rootBareAvoid) := by
    subst e₂
    rw [eG]
    exact blockFresh_graftOutNext hst₂.inv hx₂ (freshBlock_spec hst₂.supply _)
  obtain ⟨B₂, gs, ch, rest, eB₂, hpB, hstB₂, -, -, -, -, -, hyB, hgB, hch, -⟩ :=
    hst₂.bigonRootNext_spec laws hy₂ hlegs₂.2 (freshBlock_spec hst₂.supply _)
  have epy : (gs, ch, rest) = X.wbPartsY d := by rw [hpB, e₂]; rfl
  obtain rfl : gs = (X.wbPartsY d).1 := by rw [← epy]
  obtain rfl : ch = (X.wbPartsY d).2.1 := by rw [← epy]
  obtain rfl : rest = (X.wbPartsY d).2.2 := by rw [← epy]
  have hcG : st₂.cname = X.cname := cname₂
  set T := (X.wbRecY d).2 with hT
  set blk := freshBlock (X.wbStage₂ d).ltr (X.wbStage₂ d).rootBareAvoid with hblk
  have hparts : (T.pushNF blk [] []).1 = (X.wbPartsY d).1 ++ (X.wbPartsY d).2.1 :: (X.wbPartsY d).2.2 := by
    have hm : (⟨y, X.wbDsY d, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ : VRec Dt) ∈ B₂.verts := by
      rw [eB₂, e₂]; exact List.mem_append_right _ List.mem_cons_self
    have hv := eq_of_root_eq hstB₂.inv.records hm hyB rfl
    simp only [VRec.mk.injEq, CTree.copy.injEq] at hv
    exact CForest.ofList_injective hv.2.2
  -- the chain over the leaf of the deleted corner
  have hkb : X.black (X.S.left⁻¹ (X.S.right d)) = true := h.black_kb
  have hkm := inv.cname_mark _ hkb
  have hchl := CTree.IsChain.leaves_wb hch
  have hchm : (X.wbPartsY d).2.1.isMarkChain = false := by
    refine CTree.IsChain.not_markChain hch ?_
    rw [hcG]; exact hkm
  -- the tree of `φ d`
  have hyW : (⟨y, X.wbDsY d, T⟩ : VRec Dt) ∈ (A.reroot (rootAtD y)).verts := by rw [hW]; exact hy₁
  obtain ⟨u, huA, hu₀⟩ := List.mem_map.mp (show (⟨y, X.wbDsY d, T⟩ : VRec Dt) ∈
    A.verts.map fun v => v.reroot A.cname (rootAtD y v) from hyW)
  obtain ⟨v₀, hv₀m, hv₀⟩ := List.mem_map.mp (show u ∈ X.verts.map fun v => v.reroot X.cname (rootAtD d v) from huA)
  have hyu : y ∈ u.root :: u.ds := by
    rw [← VRec.mem_reroot_iff_wb A.cname u (rootAtD y u), hu₀]; exact List.mem_cons_self
  have hyv : y ∈ v₀.root :: v₀.ds := by
    rw [← VRec.mem_reroot_iff_wb X.cname v₀ (rootAtD d v₀), hv₀]; exact hyu
  have hdv : d ∉ v₀.root :: v₀.ds := fun hd => hdy v₀ hv₀m hd hyv
  have huv : u = v₀ := by rw [← hv₀]; exact reroot_fix_miss _ (hnd v₀ hv₀m) hdv
  subst huv
  have hnY : (y :: X.wbDsY d).Nodup := hst₁.inv.vert_nodup hy₁
  have hkY : X.S.left⁻¹ (X.S.right d) ∈ X.wbDsY d := List.mem_cons_of_mem _ List.mem_cons_self
  have hky : X.S.left⁻¹ (X.S.right d) ≠ y := fun e => (List.nodup_cons.mp hnY).1 (by
    have h2 := hkY; rw [e] at h2; exact h2)
  have hkv : X.S.left⁻¹ (X.S.right d) ∈ u.root :: u.ds := by
    rw [← VRec.mem_reroot_iff_wb A.cname u (rootAtD y u), hu₀]; exact List.mem_cons_of_mem _ hkY
  have hfacts := lift_reroot_facts hu hcl spot hoi hv₀m hyv hkv hky h.black_phi hkb
  have hTe : (u.reroot X.cname (rootAt y u)).tree = T := by
    have : (u.reroot A.cname (rootAtD y u)).tree = T := by rw [hu₀]
    exact this
  rw [hTe] at hfacts
  have hng := CTree.noGhost_of_noNil_wb hfacts.1
  -- the fringes after the first clearing hold no ghost
  have hfrG : ∀ e ∈ G.blacks.flatten, (G.fringes e).any fringeHasGhost = false := by
    have Px := wbClearAt_x laws hu hcl spot hoi h
    have hTx : (X.wbRecX d).2.NoNil := CTree.noNil_of Px.noGhost Px.notGhost
    have hgx' : ∀ g ∈ (X.wbPartsX d).1, g.isGhost = false ∧ g.hasGhost = false := by
      intro g hg
      refine CTree.pushNF_noGhost (freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid) [] [] hTx g ?_
      rw [Px.parts]
      exact List.mem_append_left _ hg
    have G₀ : GhostFreeOn st.C.faceColour st.fringes := fun e he =>
      hcl.1.2 e ((uinv_mem_blacks_iff hu e).mpr he)
    have G₁ : GhostFreeOn st.C.faceColour G.fringes := by
      rw [eG, e₂]; exact G₀.graft _ _ hgx'
    intro e he
    have hbl : G.blacks = st.blacks := by rw [blacksG, blacks₂]; rfl
    rw [hbl] at he
    exact G₁ e ((uinv_mem_blacks_iff hu e).mp he)
  refine ⟨hstG.inv, hyG, ?_, hng.1, hng.2, hfrG, hbG, hparts, hgB, ?_⟩
  · rcases hfacts.2 with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', fun c' hc' => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
        subst hc'
        exact hchm⟩
  · intro c' hc'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
    subst hc'
    rw [hchl]
    simp

end Lift

end SymPlGH.Paper.Section14Record
