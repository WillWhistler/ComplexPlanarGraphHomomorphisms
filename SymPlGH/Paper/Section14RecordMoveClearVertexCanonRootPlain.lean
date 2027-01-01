module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonRoot

/-!
# The canonical cleared state at a black corner, without marks (proof of Theorem 14.10, `Clearing`)

The state re-rooted at the black corner `x` of a vertex whose tree holds no mark, its root tree made bare and its
grafts moved into the host: its canonical state is cleared at the vertex as the record reads the canonical state
before the re-rooting (`PlainClear.cleared_reroot`), so the record cleared at `x` describes it
(`PlainClear.denotesE_reroot`).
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

theorem CTree.mem_leaves_iff_cv (t : CTree) (k : ℕ) : k ∈ t.leaves ↔ Sum.inr k ∈ t.items := by
  rw [CTree.leaves_eq_items, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | inl n => simp at he
    | inr m => simp only [Sum.getRight?_inr, Option.some.injEq] at he; rw [← he]; exact ha
  · intro h
    exact ⟨_, h, rfl⟩

namespace PlainClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X₀ : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree}

/-- **The canonical cleared state at a black corner is cleared at the vertex as the record reads the canonical state
before the re-rooting** (no marks in the tree). -/
theorem cleared_reroot (P : PlainClear Kt letters decs PM (X₀.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X₀) {A B : List (VRec Dt)} {v₀ : VRec Dt}
    (hA : X₀.verts = A ++ v₀ :: B) (hY : (X₀.reroot (rootAt x)).verts = A ++ ⟨x, ds, T⟩ :: B)
    (hv : v₀.reroot X₀.cname (rootAt x v₀) = ⟨x, ds, T⟩) (hxd : x ∈ v₀.ds)
    {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {ds₀ : List Dt}
    (hp : X₀.pieces = [.face ds₀]) (hsup : Supply X₀.ltr) (hD : DenotesE Kt K r nm e (X₀.canon Kt))
    (hI : StageInv K letters r) :
    ∃ (g : Naming) (chR : List RTree) (gpR : List (Option ℕ)) (ws : WordProgram)
      (ms : List (List Decision.Even.Open.Item)),
      VertexClearedAt Kt K r nm g e (X₀.canon Kt)
        ((((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt)
        x v₀ ds chR gpR ws (gs ++ rest) (T.pushNF blk [] []).2 ms id := by
  set X := X₀.reroot (rootAt x) with hX
  have hv₀m : v₀ ∈ X₀.verts := by rw [hA]; exact List.mem_append_right _ List.mem_cons_self
  have hrt : rootAt x v₀ = x := by unfold rootAt; rw [ite_eq_left hxd]
  have hrec := hinv.reroot_record hv₀m hxd P.black_x
  rw [hrt] at hv
  rw [hv] at hrec
  rw [v₀.reroot_of_mem X₀.cname x hxd] at hv
  simp only [VRec.mk.injEq] at hv
  obtain ⟨-, -, hT⟩ := hv
  have hxb : X₀.black x = true := P.black_x
  have hrb : X₀.black v₀.root = true := hinv.root_black hv₀m
  have hρx : v₀.root ≠ x := fun h => (List.nodup_cons.mp (hinv.vert_nodup hv₀m)).1 (h ▸ hxd)
  have kin : X₀.cname x ∈ v₀.tree.leaves := by
    rw [CTree.mem_leaves_iff_cv, hinv.items v₀ hv₀m]
    have hc : X₀.cornerItems x = [Sum.inr (X₀.cname x)] := by unfold OState.cornerItems; rw [if_pos hxb]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hxd, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩
  have hng : v₀.tree.hasGhost = false := (CTree.noGhost_of_rerootIn _ _ _ kin (by rw [hT]; exact P.noGhost)).1
  have hnn : v₀.tree.isGhost = false := CTree.isGhost_of_mem_leaves kin
  have hmk : ∀ m, (m = markOne ∨ m = markTwo) → m ∉ T.leaves → m ∉ v₀.tree.leaves := by
    intro m hm hmT hm0
    have h₁ : m ≠ X₀.cname x := by
      rcases hm with rfl | rfl
      · exact fun h => (hinv.cname_mark x hxb).1 h.symm
      · exact fun h => (hinv.cname_mark x hxb).2 h.symm
    have h₂ : m ≠ X₀.cname v₀.root := by
      rcases hm with rfl | rfl
      · exact fun h => (hinv.cname_mark _ hrb).1 h.symm
      · exact fun h => (hinv.cname_mark _ hrb).2 h.symm
    rw [CTree.mem_leaves_iff_cv] at hmT hm0
    exact hmT ((hrec.2.2.2 m h₁ h₂).mpr hm0)
  have hm₁ := hmk markOne (.inl rfl) P.m₁
  have hm₂ := hmk markTwo (.inr rfl) P.m₂
  have hc0 : v₀.tree.stripMarks.gclean = v₀.tree := by
    rw [CTree.stripMarks_of_not hm₁ hm₂, (CTree.gclean_of_noGhost hng).1]
  have hgl : X.strip.ghostList = X₀.strip.ghostList := by
    unfold OState.ghostList
    congr 1
    show ((X.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap fun v => v.tree.ghosts) =
      ((X₀.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap fun v => v.tree.ghosts)
    rw [hY, hA]
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, P.T_stripMarks,
      CTree.stripMarks_of_not hm₁ hm₂, (CTree.gclean_of_noGhost P.noGhost).2, (CTree.gclean_of_noGhost hng).2]
  have hcan := canon_reroot_eq Kt X₀ (rootAt x) hgl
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
  have huS : UInv Kt letters decs PM (X₀.canon Kt) := uinv_canon_of_stateInv hinv hsup hp
  obtain ⟨-, ⟨hL, -, -, -, hN, ⟨vs, hvp, hvF⟩, -, -⟩, -⟩ := hD
  have hSv : (X₀.canon Kt).verts = X₀.verts.map VRec.canonTree := by
    show (X₀.verts.map _).map _ = _
    rw [List.map_map]
    rfl
  have hcv : VRec.canonTree v₀ = v₀ := by
    show (⟨v₀.root, v₀.ds, v₀.tree.stripMarks.gclean⟩ : VRec Dt) = v₀
    rw [hc0]
  have hum : v₀ ∈ (X₀.canon Kt).verts := by
    rw [hSv]; exact List.mem_map.mpr ⟨v₀, hv₀m, hcv⟩
  have hxm : x ∈ v₀.root :: v₀.ds := List.mem_cons_of_mem _ hxd
  obtain ⟨i, hi', hvi⟩ := List.getElem_of_mem (hvp.mem_iff.mpr hum)
  have hidx := hub_index hL huS (fun v w hvw => hvw.1) hvp hvF hum hxm hi' hvi
  have hi : r.hubIndex (e x).val < r.vertexTrees.length := by rw [hidx, ← hvF.length_eq]; exact hi'
  subst hidx
  have hF := (List.forall₂_iff_get.mp hvF).2 _ hi' hi
  simp only [List.get_eq_getElem, hvi] at hF
  obtain ⟨hρ, hM⟩ := hF
  set t := (r.vertexTrees[r.hubIndex (e x).val]'hi).2 with ht
  have htm : t ∈ r.trees := List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  have hkN : r.graph.cname (e x).val = X₀.cname x := (hN x hxb).symm
  have hρN : r.graph.cname (e v₀.root).val = X₀.cname v₀.root := (hN v₀.root hrb).symm
  have hkt : X₀.cname x ∈ t.cornerNames := by
    have h₁ := hM.2.leaves_eq
    rw [RTree.leaves_toCTree, CTree.leaves_clean] at h₁
    rw [h₁]; exact kin
  have hne : (e v₀.root).val ≠ (e x).val := fun h => hρx (e.injective (Fin.val_injective h))
  have hre : rerootAt r.graph r.freshKey (e x).val (e v₀.root).val t =
      t.rerootIn r.freshKey (X₀.cname x) (.corner (X₀.cname v₀.root)) := by
    unfold rerootAt
    rw [ite_eq_left ⟨hne, by rw [hkN]; exact hkt⟩, hkN, hρN]
  set t₁ := t.rerootIn r.freshKey (X₀.cname x) (.corner (X₀.cname v₀.root)) with ht₁
  have hdata : r.clearData (e x).val = some ((e v₀.root).val, (t₁.bare none (r.program, r.freshKey + r.freshKey)).1,
      t₁.bareGaps none (r.program, r.freshKey + r.freshKey), (t₁.bare none (r.program, r.freshKey + r.freshKey)).2.1) := by
    unfold Record.clearData
    rw [dif_pos hi]
    simp only [← ht, ← hρ, hre]
  have hGood : v₀.tree.Good := CTree.good_of _ letters _ (hinv.tree_ok _ hv₀m).1 (CTree.noNil_of hng hnn)
  have hpT : Pushes [] (v₀.tree.rerootIn (X₀.cname x) (.leaf (X₀.cname v₀.root))) (T.pushNF blk [] []).1
      (T.pushNF blk [] []).2 := by rw [hT]; exact P.data.1
  obtain ⟨g, hg, hch, hgaps, ms, hsplit, hms⟩ := chain_data_reroot Kt (X₀.C.shore x) hI.backward
    (hI.treesBelow t htm) (hI.fit t htm) (fun κ hκ => keys_lt_freshKey htm hκ) hM.2 hGood hkt hpT
  rw [P.parts] at hch hsplit
  rw [hT] at hms
  have hgc : graftCount (t₁.bare none (r.program, r.freshKey + r.freshKey)).1 = gs.length :=
    graftCount_eq (hch.imp fun {_ _} h => h.2.2.1) P.leafless P.restHead
  have hdrop : (gs ++ rest).drop gs.length = rest := List.drop_left
  have htake : (gs ++ rest).take gs.length = gs := List.take_left
  obtain ⟨ds', hds', hw0, -⟩ := P.graftData.ds_head P.invY
  have hds'' : ds = X.S.left⁻¹ x :: ds' := hds'
  have hw0' : X.black (X.S.left⁻¹ x) = false := hw0
  have hy0 : X.S.left⁻¹ x ∈ ds := by rw [hds'']; exact List.mem_cons_self
  have hndds : (x :: ds).Nodup := P.inv.vert_nodup P.mem
  have hTl : T.legs.Perm v₀.tree.legs := hrec.2.2.1
  refine ⟨g, _, _, _, ms, {
    data := hdata
    hub := hum
    mem := hxm
    black := hxb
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
  · rw [hms, P.inv.items _ P.mem]
    simp only [Sum.map_id_id, List.map_id]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    rw [← P.canon_cornerItems hy]
    unfold OState.cornerItems
    rw [eseg]
    rfl
  · refine ⟨(A ++ B).map VRec.canonTree, ?_, ?_⟩
    · rw [hSv, hA, List.map_append, List.map_cons, hcv, List.map_append]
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
    have hyd : y ∈ ds := evens_sub ds y (List.mem_of_getElem? hj)
    have hyw : X.black y = false := evens_white (P.inv.alt_darts P.mem) y (List.mem_of_getElem? hj)
    have hget : ((evens ds).map P.ci).getD j [] = P.ci y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hj]; rfl
    have hgl' : (gs.flatMap CTree.items).length = (gs.flatMap CTree.legs).length := by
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
      simp only [Function.update_self, hyw, Bool.false_eq_true, ↓reduceIte, hgl']
      exact P.ci_keep hyd hyw _
    · have hne' : y ≠ X.S.left⁻¹ x := by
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
      simp only [Function.update_of_ne hne', hyw, Bool.false_eq_true, ↓reduceIte, hj0, List.drop_zero]
      have := P.ci_keep hyd hyw 0
      simpa using this
  · intro y hyw hyd
    have hne' : y ≠ X.S.left⁻¹ x := fun h => hyd (h ▸ hy0)
    have hyw' : X.black y = false := hyw
    rw [← eseg, P.canonZ_seg, P.segZ, Function.update_of_ne hne']
    simp only [hyw', Bool.false_eq_true, ↓reduceIte]
    rw [show (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1))
      (cupPairs (T.pushNF blk [] []).2)).1 y = X.cornerItems y from P.ci_off hyd, P.canonX_seg]
    simp [OState.cornerItems, hyw']
  · rw [← ewh, ← edeco, P.whites_canonX, P.whites_canonZ, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun w hw => ⟨rfl, fun ℓ _ => P.white_rel hw ℓ⟩
  · intro ℓ _
    rw [← eout, ← eread]
    exact P.outer_rel hpX ℓ
  · intro c hc a ha
    change a ∈ c.legs.zip (c.word (Kt.strand (X.C.shore x))) at ha
    rw [P.chains_word c hc] at ha
    exact mem_zip_map_self X.ltr c.legs ha
  · refine (List.Perm.append_left _ hTl.symm).trans ?_
    rw [← elegs]
    have e₃ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).legs =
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
      rw [P.graftEq, bigonRootNext_eq]; exact hpX
    have hsupZ : Supply ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr := by
      rw [P.graftEq, bigonRootNext_eq]; exact hsupX
    exact (uinv_canon_of_stateInv P.invZ hsupZ hpZ).legs_nodup


/-- **The record cleared at `x` describes the canonical cleared state of the state re-rooted at `x`** (no marks in
the tree of the vertex). -/
theorem denotesE_reroot (P : PlainClear Kt letters decs PM (X₀.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X₀)
    {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {ds₀ : List Dt}
    (hp : X₀.pieces = [.face ds₀]) (hsup : Supply X₀.ltr) (hD : DenotesE Kt K r nm e (X₀.canon Kt))
    (hI : StageInv K letters r) (hK : K.DetachedLocal)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    ∃ nm' : Naming, DenotesE Kt K (r.clearVertex (e x).val) nm' (clearEnum r (e x).val e)
      ((((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt) := by
  obtain ⟨A, B, v₀, hA, hY, hv, hx⟩ := reroot_hub hinv P.mem
  by_cases hxd : x ∈ v₀.ds
  · obtain ⟨g, chR, gpR, ws, ms, h⟩ := P.cleared_reroot hinv hA hY hv hxd hp hsup hD hI
    have hpZ : (((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces =
        [.face ds₀] := by
      rw [P.graftEq, bigonRootNext_eq]; exact hp
    have hsupZ : Supply (((X₀.reroot (rootAt x)).bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr := by
      rw [P.graftEq, bigonRootNext_eq]; exact hsup
    exact ⟨g, h.denotesE hD (uinv_canon_of_stateInv hinv hsup hp) (uinv_canon_of_stateInv P.invZ hsupZ hpZ) hI hK
      hitm⟩
  · have hroot : v₀.root = x := by
      rcases List.mem_cons.mp hx with h | h
      · exact h.symm
      · exact absurd h hxd
    have hkeep : ∀ v ∈ X₀.verts, v.reroot X₀.cname (rootAt x v) = v := by
      intro v hv'
      have hxv : x ∉ v.ds := by
        intro hxv
        have hnd := hinv.records.vertNodup
        rw [List.flatMap_map, hA, List.flatMap_append, List.flatMap_cons] at hnd
        have hx₀ : x ∈ v₀.root :: v₀.ds := hx
        rw [hA] at hv'
        rcases List.mem_append.mp hv' with hv' | hv'
        · exact List.disjoint_of_nodup_append hnd (List.mem_flatMap.mpr ⟨v, hv', List.mem_cons_of_mem _ hxv⟩)
            (List.mem_append_left _ hx₀)
        · rcases List.mem_cons.mp hv' with rfl | hv'
          · exact hxd hxv
          · exact List.disjoint_of_nodup_append (List.nodup_append.mp hnd).2.1 hx₀
              (List.mem_flatMap.mpr ⟨v, hv', List.mem_cons_of_mem _ hxv⟩)
      have hr : rootAt x v = v.root := by unfold rootAt; rw [ite_eq_right hxv]
      rw [hr]
      exact v.reroot_of_not_mem X₀.cname _ (List.nodup_cons.mp (hinv.vert_nodup hv')).1
    have hXX : X₀.reroot (rootAt x) = X₀ := by
      have hv : (X₀.reroot (rootAt x)).verts = X₀.verts := by
        rw [reroot_verts]
        exact (List.map_congr_left hkeep).trans (List.map_id' _)
      show X₀.withRecords _ X₀.blacks X₀.whites = X₀
      unfold OState.withRecords
      rw [show (X₀.verts.map fun v => v.reroot X₀.cname (rootAt x v)) = X₀.verts from hv]
    rw [hXX] at P ⊢
    exact P.denotesE hp hsup hD hI hK hitm

end PlainClear

end SymPlGH.Paper.Section14Record
