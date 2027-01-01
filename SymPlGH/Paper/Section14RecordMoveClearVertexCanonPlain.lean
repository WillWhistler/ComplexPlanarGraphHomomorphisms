module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonMaps
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv

/-!
# The canonical cleared state at a root corner is a state cleared at one vertex (proof of Theorem 14.10, `Clearing`)

When the tree of the vertex holds no mark: the canonical cleaned state of the state with the root tree made bare and
its grafts moved into the host is cleared at the vertex as the record reads it (`PlainClear.cleared`), so the
record cleared at `x` describes it (`PlainClear.denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem CTree.noNil_stackOn (X : CTree) : ∀ ps : StripStack, (Decision.Even.Open.stackOn ps X).NoNil ↔ X.NoNil
  | [] => Iff.rfl
  | _ :: ps => CTree.noNil_stackOn X ps

theorem CTree.EndsLive.noNil {t : CTree} (h : t.EndsLive) : t.NoNil := by
  obtain ⟨ps, X, rfl, hX⟩ := h
  rw [CTree.noNil_stackOn]
  rcases hX with ⟨j, rfl⟩ | ⟨d, a, rfl⟩ <;> trivial

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PlainClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : PlainClear Kt letters decs PM X x ds T blk gs rest)
include P

theorem chains_wf : ∀ c ∈ gs ++ rest, c.WF (Kt.strand (X.C.shore x)) letters := by
  have h := P.data.2.2.1.tree_ok.1
  rw [P.parts] at h
  exact ofList_wf _ letters _ h

theorem chains_word : ∀ c ∈ gs ++ rest, c.word (Kt.strand (X.C.shore x)) = c.legs.map X.ltr := by
  have h := P.data.2.2.1.tree_ok.2.1
  rw [P.parts] at h
  exact ofList_split _ X.ltr _ (fun c hc => LegsOneEach.of_WF _ letters _ (P.chains_wf c hc)) h

theorem chains_good : ∀ c ∈ gs ++ rest, c.Good := by
  intro c hc
  refine CTree.good_of _ letters c (P.chains_wf c hc) ?_
  rw [← P.parts] at hc
  exact CTree.EndsLive.noNil (CTree.pushNF_ends blk T [] [] P.noNil c hc)

theorem pieces_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).pieces = X.pieces := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces = _
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem base_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).base = (X.canon Kt).base := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).base = X.base
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem cname_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).cname = (X.canon Kt).cname := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).cname = X.cname
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem ltr_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).ltr = (X.canon Kt).ltr := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr = X.ltr
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem corners_canonZ :
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).corners = (X.canon Kt).corners := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).corners = X.corners
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem whites_canonX : (X.canon Kt).whites = X.whites.map fun w => ⟨w.ds, ghostCapMap (fun n => Kt.dim (X.ltr n).1)
    X.strip.ghostList (itemLegs (X.strip.deco.reading w.ds)) (itemLegs (X.strip.canonBase.deco.reading w.ds)) w.R⟩ :=
  rfl

theorem whites_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).whites =
    (X.whites.map fun w => (⟨w.ds, insertCupsAt (orderCups (itemLegs ((X.vertCups₁ P.pre P.post x ds
        (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds))
        (cupPairs (T.pushNF blk [] []).2))
      (itemLegs ((X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci
        (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds)) w.R⟩ : WRec Dt)).map fun w =>
      ⟨w.ds, ghostCapMap (fun n => Kt.dim (X.ltr n).1) X.strip.ghostList
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.deco.reading w.ds))
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.canonBase.deco.reading w.ds)) w.R⟩ := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.whites.map _ = _
  have e : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.whites = X.whites.map fun w =>
      (⟨w.ds, insertCupsAt (orderCups (itemLegs ((X.vertCups₁ P.pre P.post x ds
        (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds))
        (cupPairs (T.pushNF blk [] []).2))
      (itemLegs ((X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci
        (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds)) w.R⟩ : WRec Dt) := by
    show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).whites = _
    rw [P.graftEq, bigonRootNext_eq]; rfl
  have hl : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ltr = X.ltr := P.ltr_canonZ
  rw [e, P.ghostList_eq, hl]

/-- **The canonical cleared state is cleared at the vertex as the record reads it** (no marks in the tree). -/
theorem cleared {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {ds₀ : List Dt}
    (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr) (hD : DenotesE Kt K r nm e (X.canon Kt))
    (hI : StageInv K letters r) :
    ∃ (g : Naming) (chR : List RTree) (gpR : List (Option ℕ)) (ws : WordProgram)
      (ms : List (List Decision.Even.Open.Item)),
      VertexClearedAt Kt K r nm g e (X.canon Kt) (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt)
        x ⟨x, ds, T⟩ ds chR gpR ws (gs ++ rest) (T.pushNF blk [] []).2 ms id := by
  have huS : UInv Kt letters decs PM (X.canon Kt) := uinv_canon_of_stateInv P.inv hsup hp
  obtain ⟨-, ⟨hL, -, -, -, -, ⟨vs, hvp, hvF⟩, -, -⟩, -⟩ := hD
  have hum : (⟨x, ds, T⟩ : VRec Dt) ∈ (X.canon Kt).verts := by
    rw [P.canonX_verts]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨i, hi', hvi⟩ := List.getElem_of_mem (hvp.mem_iff.mpr hum)
  have hidx := hub_index hL huS (fun v w hvw => hvw.1) hvp hvF hum List.mem_cons_self hi' hvi
  have hi : r.hubIndex (e x).val < r.vertexTrees.length := by rw [hidx, ← hvF.length_eq]; exact hi'
  subst hidx
  have hF := (List.forall₂_iff_get.mp hvF).2 _ hi' hi
  simp only [List.get_eq_getElem, hvi] at hF
  obtain ⟨hρ, hM⟩ := hF
  set t := (r.vertexTrees[r.hubIndex (e x).val]'hi).2 with ht
  have htm : t ∈ r.trees := List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  have hdata : r.clearData (e x).val = some ((e x).val, (t.bare none (r.program, r.freshKey + r.freshKey)).1,
      t.bareGaps none (r.program, r.freshKey + r.freshKey), (t.bare none (r.program, r.freshKey + r.freshKey)).2.1) := by
    unfold Record.clearData
    rw [dif_pos hi]
    have hre : rerootAt r.graph r.freshKey (e x).val (e x).val t = t := by
      unfold rerootAt
      simp
    simp only [← ht, ← hρ, hre]
  have hGood : T.Good := CTree.good_of _ letters T (P.inv.tree_ok _ P.mem).1 P.noNil
  obtain ⟨g, hg, hch, hgaps, ms, hsplit, hms⟩ := chain_data_root Kt (X.C.shore x) hI.backward (hI.treesBelow t htm)
    (hI.fit t htm) (fun κ hκ => keys_lt_freshKey htm hκ) hM.2 hGood P.data.1
  rw [P.parts] at hch hsplit
  have hgc : graftCount (t.bare none (r.program, r.freshKey + r.freshKey)).1 = gs.length :=
    graftCount_eq (hch.imp fun {_ _} h => h.2.2.1) P.leafless P.restHead
  have hdrop : (gs ++ rest).drop gs.length = rest := List.drop_left
  have htake : (gs ++ rest).take gs.length = gs := List.take_left
  obtain ⟨ds', hds', hw0, -⟩ := P.graftData.ds_head P.invY
  have hds'' : ds = X.S.left⁻¹ x :: ds' := hds'
  have hw0' : X.black (X.S.left⁻¹ x) = false := hw0
  have hy0 : X.S.left⁻¹ x ∈ ds := by rw [hds'']; exact List.mem_cons_self
  have hndds : (x :: ds).Nodup := P.inv.vert_nodup P.mem
  refine ⟨g, _, _, _, ms, {
    data := hdata
    hub := hum
    mem := List.mem_cons_self
    black := P.black_x
    cycle := P.cycle
    naming := fun κ hκ => .inl (hg κ hκ)
    keep_verts := fun j hj _ κ hκ => hg κ (keys_lt_freshKey (vertexTree_mem_trees hj) hκ)
    keep_str := fun s hs f hf κ hκ => hg κ (keys_lt_freshKey (stretchTree_mem_trees hs hf) hκ)
    chains := hch
    nonEmpty := fun c hc => (P.chains_good c hc).clean_ne
    gaps := hgaps
    split := hsplit
    old := ?_
    ren_ltr := fun _ => rfl
    ren_id := fun _ _ => rfl
    base := P.base_canonZ
    cname := P.cname_canonZ
    ltr := P.ltr_canonZ
    pieces := P.pieces_canonZ
    verts := ?_
    fringes := ?_
    seg_hub := ?_
    seg_other := ?_
    whites := ?_
    outer := fun ℓ _ => P.outer_rel hp ℓ
    letters := ?_
    legs := ?_
    corners := by rw [P.corners_canonZ]
    legs_nodup := ?_ }⟩
  · rw [hms, P.inv.items _ P.mem]
    simp only [Sum.map_id_id, List.map_id]
    congr 1
    exact (List.map_congr_left fun y hy => P.canon_cornerItems hy).symm
  · refine ⟨P.pre.map VRec.canonTree ++ P.post.map VRec.canonTree, ?_, ?_⟩
    · rw [P.canonX_verts]; exact List.perm_middle
    · rw [P.canonZ_verts, hgc, hdrop]; exact List.perm_middle
  · rw [P.canonZ_fringes, P.canonX_fringes, hgc, htake]
    rfl
  · intro j y hj
    have hyd : y ∈ ds := evens_sub ds y (List.mem_of_getElem? hj)
    have hyw : X.black y = false := evens_white (P.inv.alt_darts P.mem) y (List.mem_of_getElem? hj)
    have hget : ((evens ds).map P.ci).getD j [] = P.ci y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hj]; rfl
    have hgl : (gs.flatMap CTree.items).length = (gs.flatMap CTree.legs).length := by
      have : gs.flatMap CTree.items = (gs.flatMap CTree.legs).map Sum.inl := by
        rw [List.map_flatMap]
        exact List.flatMap_congr fun g hg => CTree.items_eq_of_leaves (P.leafless g hg)
      rw [this, List.length_map]
    rw [P.canonZ_seg, P.segZ, P.splitInr_chains, hgc, htake, hget]
    by_cases hj0 : j = 0
    · subst hj0
      have hy0 : y = X.S.left⁻¹ x := by
        rw [evens_getElem?, hds''] at hj
        simpa using hj.symm
      subst hy0
      simp only [Function.update_self, hyw, Bool.false_eq_true, ↓reduceIte, hgl]
      exact P.ci_keep hyd hyw _
    · have hne : y ≠ X.S.left⁻¹ x := by
        intro hy0
        rw [evens_getElem?, hds''] at hj
        have hlt : 2 * j < (X.S.left⁻¹ x :: ds').length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at hj
          cases hj
        rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hj
        have hnd : (X.S.left⁻¹ x :: ds').Nodup := by rw [← hds'']; exact (List.nodup_cons.mp hndds).2
        have := (List.Nodup.getElem_inj_iff hnd (i := 2 * j) (j := 0) (hi := hlt) (hj := by simp)).mp
          (by rw [hj, hy0]; rfl)
        omega
      simp only [Function.update_of_ne hne, hyw, Bool.false_eq_true, ↓reduceIte, hj0, List.drop_zero]
      have := P.ci_keep hyd hyw 0
      simpa using this
  · intro y hyw hyd
    have hne : y ≠ X.S.left⁻¹ x := fun h => hyd (h ▸ hy0)
    have hyw' : X.black y = false := hyw
    rw [P.canonZ_seg, P.segZ, Function.update_of_ne hne]
    simp only [hyw', Bool.false_eq_true, ↓reduceIte]
    rw [show (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1))
      (cupPairs (T.pushNF blk [] []).2)).1 y = X.cornerItems y from P.ci_off hyd, P.canonX_seg]
    simp [OState.cornerItems, hyw']
  · rw [P.whites_canonX, P.whites_canonZ, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun w hw => ⟨rfl, fun ℓ _ => P.white_rel hw ℓ⟩
  · intro c hc a ha
    change a ∈ c.legs.zip (c.word (Kt.strand (X.C.shore x))) at ha
    rw [P.chains_word c hc] at ha
    exact mem_zip_map_self X.ltr c.legs ha
  · have e₃ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).legs =
        (X.legs ++ cupNames (cupPairs (T.pushNF blk [] []).2)).filter fun n => !decide (n ∈ X.strip.ghostLegsAll) := by
      show (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.legs).filter _ = _
      rw [P.ghostLegsAll_eq]
      congr 1
    have e₁ : (X.canon Kt).legs = X.legs.filter fun n => !decide (n ∈ X.strip.ghostLegsAll) := rfl
    have hcn : (cupNames (cupPairs (T.pushNF blk [] []).2)).filter (fun n => !decide (n ∈ X.strip.ghostLegsAll)) =
        cupNames (cupPairs (T.pushNF blk [] []).2) :=
      List.filter_eq_self.mpr fun n hn => by simpa using fun hg => P.ghost_not_cups hg hn
    have hT' : ((gs ++ rest).flatMap CTree.legs).Perm (T.legs ++ cupNames (cupPairs (T.pushNF blk [] []).2)) := by
      have h := (VertCupsData.tree_cupsIn P.inv P.data.2.2.1).legs_perm
      have h' : (CTree.copy (CForest.ofList (T.pushNF blk [] []).1)).legs.Perm
          (T.legs ++ cupNames (cupPairs (T.pushNF blk [] []).2)) := by
        rw [CTree.legs_eq_items, CTree.legs_eq_items]; exact h
      simpa [CTree.legs, CForest.legs_ofList, P.parts] using h'
    rw [e₃, e₁, List.filter_append, hcn, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm.trans hT'.symm)
  · have hpZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces = [.face ds₀] := by
      rw [P.graftEq, bigonRootNext_eq]; exact hp
    have hsupZ : Supply ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr := by
      rw [P.graftEq, bigonRootNext_eq]; exact hsup
    exact (uinv_canon_of_stateInv P.invZ hsupZ hpZ).legs_nodup

/-- **The record cleared at `x` describes the canonical cleared state** (no marks in the tree of the vertex). -/
theorem denotesE {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {ds₀ : List Dt}
    (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr) (hD : DenotesE Kt K r nm e (X.canon Kt))
    (hI : StageInv K letters r) (hK : K.DetachedLocal)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    ∃ nm' : Naming, DenotesE Kt K (r.clearVertex (e x).val) nm' (clearEnum r (e x).val e)
      (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt) := by
  obtain ⟨g, chR, gpR, ws, ms, h⟩ := P.cleared hp hsup hD hI
  have hpZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces = [.face ds₀] := by
    rw [P.graftEq, bigonRootNext_eq]; exact hp
  have hsupZ : Supply ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr := by
    rw [P.graftEq, bigonRootNext_eq]; exact hsup
  exact ⟨g, h.denotesE hD (uinv_canon_of_stateInv P.inv hsup hp) (uinv_canon_of_stateInv P.invZ hsupZ hpZ) hI hK hitm⟩

end PlainClear

end SymPlGH.Paper.Section14Record
