module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubFields
public import SymPlGH.Paper.Section14RecordMoveClearVertexHubChains

/-!
# The canonical cleared state, the marks in the tree of the vertex (proof of Theorem 14.10, `Clearing`)

The state re-rooted at the black corner `x` of a vertex whose tree holds the two marks as adjacent children of its
root, its root tree made bare and its grafts moved into the host: its canonical state is cleared at the vertex as
the record reads the canonical state before the re-rooting, the chains over the marks dropped and the legs `Ax`
renamed to `Bx` (`HubClear.cleared_hub`), so the record cleared at `x` describes it (`HubClear.denotesE_hub`).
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

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree}

/-- **The record of the vertex before the re-rooting**: its ghosts, the marks made trivial, have no legs, and its
legs are those of the tree of the vertex. -/
theorem reroot_facts {X₀ : OState Dt} (P : HubClear Kt letters decs PM (X₀.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X₀) :
    ∃ (A B : List (VRec Dt)) (v₀ : VRec Dt), X₀.verts = A ++ v₀ :: B ∧
      (X₀.reroot (rootAt x)).verts = A ++ ⟨x, ds, T⟩ :: B ∧ x ∈ v₀.root :: v₀.ds ∧
      (∀ g ∈ v₀.tree.stripMarks.ghosts, g.legs = []) ∧ v₀.tree.legs.Perm T.legs := by
  obtain ⟨A, B, v₀, hA, hY, hv, hx₀⟩ := reroot_hub hinv P.mem
  have hv₀m : v₀ ∈ X₀.verts := by rw [hA]; exact List.mem_append_right _ List.mem_cons_self
  refine ⟨A, B, v₀, hA, hY, hx₀, ?_⟩
  have hxb : X₀.black x = true := P.black_x
  by_cases hxd : x ∈ v₀.ds
  · have hrt : rootAt x v₀ = x := by unfold rootAt; rw [ite_eq_left hxd]
    have hrec := hinv.reroot_record hv₀m hxd hxb
    rw [hrt] at hv
    rw [hv] at hrec
    rw [v₀.reroot_of_mem X₀.cname x hxd] at hv
    simp only [VRec.mk.injEq] at hv
    obtain ⟨-, -, hT⟩ := hv
    have hrb : X₀.black v₀.root = true := hinv.root_black hv₀m
    have kin : X₀.cname x ∈ v₀.tree.leaves := by
      rw [CTree.mem_leaves_iff_cv, hinv.items v₀ hv₀m]
      have hc : X₀.cornerItems x = [Sum.inr (X₀.cname x)] := by unfold OState.cornerItems; rw [ite_eq_left hxb]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hxd, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩
    have hk₁ := (hinv.cname_mark x hxb).1
    have hk₂ := (hinv.cname_mark x hxb).2
    have hρ₁ := (hinv.cname_mark _ hrb).1
    have hρ₂ := (hinv.cname_mark _ hrb).2
    have kinS : X₀.cname x ∈ v₀.tree.stripMarks.leaves := by
      unfold CTree.stripMarks
      rw [CTree.mem_leaves_substAt_nil hk₂, CTree.mem_leaves_substAt_nil hk₁]; exact kin
    have hleaf : (CTree.leaf (X₀.cname v₀.root)).stripMarks = .leaf (X₀.cname v₀.root) :=
      CTree.stripMarks_of_not (by simp [CTree.leaves, Ne.symm hρ₁]) (by simp [CTree.leaves, Ne.symm hρ₂])
    have hTs : T.stripMarks = v₀.tree.stripMarks.rerootIn (X₀.cname x) (.leaf (X₀.cname v₀.root)) := by
      rw [← hT, CTree.stripMarks_rerootIn_cv hk₁ hk₂, hleaf]
    refine ⟨fun g hg => P.T_ghosts g ?_, hrec.2.2.1.symm⟩
    rw [hTs]
    exact ((CTree.gclean_rerootIn _ _ _ kinS rfl).2.mem_iff).mpr (List.mem_append_left _ hg)
  · have hrt : rootAt x v₀ = v₀.root := by unfold rootAt; rw [ite_eq_right hxd]
    rw [hrt, v₀.reroot_of_not_mem X₀.cname _ (List.nodup_cons.mp (hinv.vert_nodup hv₀m)).1] at hv
    have hT : v₀.tree = T := by rw [hv]
    exact ⟨fun g hg => P.T_ghosts g (by rw [← hT]; exact hg), by rw [hT]⟩

/-- **The canonical cleared state at a black corner is cleared at the vertex as the record reads the canonical state
before the re-rooting** (the marks in the tree of the vertex). -/
theorem cleared_hub {X₀ : OState Dt} (P : HubClear Kt letters decs PM (X₀.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X₀) {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    {ds₀ : List Dt} (hp : X₀.pieces = [.face ds₀]) (hsup : Supply X₀.ltr) (hD : DenotesE Kt K r nm e (X₀.canon Kt))
    (hI : StageInv K letters r) :
    ∃ (g : Naming) (chR : List RTree) (gpR : List (Option ℕ)) (ws : WordProgram)
      (ms : List (List Decision.Even.Open.Item)) (cu : List (Word × List ℕ × List ℕ)) (σ : ℕ → ℕ) (u : VRec Dt),
      VertexClearedAt Kt K r nm g e (X₀.canon Kt)
        ((((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt)
        x u ds chR gpR ws ((gs ++ rest).filter fun c => !c.isMarkChain) cu ms σ := by
  set X := X₀.reroot (rootAt x) with hX
  obtain ⟨A, B, v₀, hA, hY, hx₀, h₀, hl₀⟩ := P.reroot_facts hinv
  obtain ⟨cu₁, M, M', cu₂, Ax, Bx, Bn, hH⟩ := P.exists_hubDrop
  have hv₀m : v₀ ∈ X₀.verts := by rw [hA]; exact List.mem_append_right _ List.mem_cons_self
  have hcan := canon_reroot_legless Kt X₀ (rootAt x) hA hY h₀ P.T_ghosts
  rw [← hX] at hcan
  have eseg : (X.canon Kt).seg = (X₀.canon Kt).seg := by rw [hcan]
  have efr : (X.canon Kt).fringes = (X₀.canon Kt).fringes := by rw [hcan]
  have ewh : (X.canon Kt).whites = (X₀.canon Kt).whites := by rw [hcan]
  have eout : (X.canon Kt).outerMap = (X₀.canon Kt).outerMap := by rw [hcan]
  have elegs : (X.canon Kt).legs = (X₀.canon Kt).legs := by rw [hcan]
  have ecor : (X.canon Kt).corners = (X₀.canon Kt).corners := by rw [hcan]
  have ebase : (X.canon Kt).base = (X₀.canon Kt).base := by rw [hcan]; rfl
  have ecname : (X.canon Kt).cname = (X₀.canon Kt).cname := by rw [hcan]
  have eltr : (X.canon Kt).ltr = (X₀.canon Kt).ltr := by rw [hcan]
  have epieces : (X.canon Kt).pieces = (X₀.canon Kt).pieces := by rw [hcan]
  have edeco : (X.canon Kt).deco = (X₀.canon Kt).deco := by rw [hcan]; rfl
  have eread : (X.canon Kt).frame.outerReading = (X₀.canon Kt).frame.outerReading := by rw [hcan]; rfl
  have hpX : X.pieces = [.face ds₀] := hp
  have hsupX : Supply X.ltr := hsup
  have hSv : (X₀.canon Kt).verts = X₀.verts.map VRec.canonTree := by
    show (X₀.verts.map _).map _ = _
    rw [List.map_map]
    rfl
  have hum : VRec.canonTree v₀ ∈ (X₀.canon Kt).verts := by
    rw [hSv]; exact List.mem_map_of_mem hv₀m
  obtain ⟨g, chR, gpR, ws, ms, hdata, n₁, n₂, n₃, hch, hgaps, hsplit, hms⟩ :=
    P.chain_data_hub hinv hp hsup hH hD hI hum hx₀
  have hgc : graftCount chR = gs.length := by
    have hch' := hch.imp fun {_ _} h => h.2.2.1
    rw [P.chS_eq] at hch'
    exact graftCount_eq hch' P.leafless P.chS_restHead
  have htake : ((gs ++ rest).filter fun c => !c.isMarkChain).take gs.length = gs := by
    rw [P.chS_eq]; exact List.take_left
  have hdrop : ((gs ++ rest).filter fun c => !c.isMarkChain).drop gs.length = rest.filter fun c => !c.isMarkChain := by
    rw [P.chS_eq]; exact List.drop_left
  have hci : ∀ y, (X₀.canon Kt).cornerItems y = (X.canon Kt).cornerItems y := fun y => by
    unfold OState.cornerItems
    rw [eseg]
    rfl
  refine ⟨g, chR, gpR, ws, ms, cu₁ ++ M' ++ cu₂, renameLegs Ax Bx, VRec.canonTree v₀, {
    data := hdata
    hub := hum
    mem := hx₀
    black := P.black_x
    cycle := P.cycle
    naming := n₁
    keep_verts := n₂
    keep_str := n₃
    chains := hch
    nonEmpty := fun c hc => (P.chains_good c (List.mem_filter.mp hc).1).clean_ne
    gaps := hgaps
    split := hsplit
    old := ?_
    ren_ltr := P.ren_ltr_hub hH
    ren_id := fun n hn => P.ren_id_hub hH n fun y hy hw => by rw [eseg]; exact hn y hy hw
    base := P.base_canonZ.trans ebase
    cname := P.cname_canonZ.trans ecname
    ltr := P.ltr_canonZ.trans eltr
    pieces := P.pieces_canonZ.trans epieces
    verts := ?_
    fringes := ?_
    seg_hub := ?_
    seg_other := ?_
    whites := ?_
    outer := ?_
    letters := ?_
    legs := ?_
    corners := by rw [P.corners_canonZ, ecor]
    legs_nodup := ?_ }⟩
  · rw [hms, List.map_congr_left (fun y _ => hci y), P.old_hub]
  · refine ⟨(A ++ B).map VRec.canonTree, ?_, ?_⟩
    · rw [hSv, hA, List.map_append, List.map_cons, List.map_append]
      exact List.perm_middle
    · have e₁ : A ++ ⟨x, ds, T⟩ :: B = P.pre ++ ⟨x, ds, T⟩ :: P.post := hY.symm.trans P.verts
      have hpp : (P.pre ++ P.post).Perm (A ++ B) := by
        have h₁ : (⟨x, ds, T⟩ :: (A ++ B)).Perm (⟨x, ds, T⟩ :: (P.pre ++ P.post)) := by
          refine List.perm_middle.symm.trans ?_
          rw [e₁]
          exact List.perm_middle
        exact ((List.perm_cons _).mp h₁).symm
      rw [P.canonZ_verts, hgc, hdrop]
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [← List.map_append]
      exact hpp.map _
  · rw [P.canonZ_fringes, ← efr, P.canonX_fringes, hgc, htake]
    rfl
  · intro j y hj
    rw [P.seg_hub_Z j y hj, hgc, htake]
  · intro y hyw hyd
    rw [← eseg]
    exact P.seg_other_hub hyw hyd
  · rw [← ewh, ← edeco, P.whites_canonX, P.whites_canonZ_hub, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun w hw => ⟨rfl, fun ℓ _ => P.white_rel_hub hpX hsupX hH hw ℓ⟩
  · intro ℓ hℓ
    rw [← eout, ← eread]
    refine P.outer_rel_hub hpX hsupX hH ℓ fun n hn => ?_
    have h := hℓ n hn
    rw [P.ltr_canonZ] at h
    exact h
  · intro c hc a ha
    change a ∈ c.legs.zip (c.word (Kt.strand (X.C.shore x))) at ha
    rw [P.chains_word c (List.mem_filter.mp hc).1] at ha
    exact mem_zip_map_self X.ltr c.legs ha
  · have hUl : (VRec.canonTree v₀).tree.legs.Perm T.legs := by
      show (v₀.tree.stripMarks.gclean).legs.Perm T.legs
      have h1 := CTree.legs_perm_gclean v₀.tree.stripMarks
      rw [List.flatMap_eq_nil_iff.mpr h₀, List.append_nil, CTree.legs_stripMarks] at h1
      exact h1.symm.trans hl₀
    refine (List.Perm.append_left _ hUl).trans ?_
    rw [← elegs]
    exact P.legs_hub
  · have hpZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces = [.face ds₀] := by
      rw [P.graftEq, bigonRootNext_eq]; exact hpX
    have hsupZ : Supply ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr := by
      rw [P.graftEq, bigonRootNext_eq]; exact hsupX
    exact (uinv_canon_of_stateInv P.invZ hsupZ hpZ).legs_nodup

/-- **The record cleared at `x` describes the canonical cleared state of the state re-rooted at `x`** (the marks in
the tree of the vertex). -/
theorem denotesE_hub {X₀ : OState Dt} (P : HubClear Kt letters decs PM (X₀.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X₀) {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    {ds₀ : List Dt} (hp : X₀.pieces = [.face ds₀]) (hsup : Supply X₀.ltr) (hD : DenotesE Kt K r nm e (X₀.canon Kt))
    (hI : StageInv K letters r) (hK : K.DetachedLocal)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    ∃ nm' : Naming, DenotesE Kt K (r.clearVertex (e x).val) nm' (clearEnum r (e x).val e)
      ((((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt) := by
  obtain ⟨g, chR, gpR, ws, ms, cu, σ, u, h⟩ := P.cleared_hub hinv hp hsup hD hI
  have hpZ : (((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces =
      [.face ds₀] := by
    rw [P.graftEq, bigonRootNext_eq]; exact hp
  have hsupZ : Supply (((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr := by
    rw [P.graftEq, bigonRootNext_eq]; exact hsup
  exact ⟨g, h.denotesE hD (uinv_canon_of_stateInv hinv hsup hp) (uinv_canon_of_stateInv P.invZ hsupZ hpZ) hI hK
    hitm⟩

end HubClear

end SymPlGH.Paper.Section14Record
