module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeNames
public import SymPlGH.Paper.Section14RecordMoveWLPReading

/-!
# The cleaned state listed for the merge (proof of Theorem 14.10)

Listing the records of a state again (`OState.withRecords`: the records of the vertices and the black faces up to order,
the inner white faces up to order and each from another dart) keeps the ghosts up to order and the cleaned
decorations; a record that describes the state with every ghost removed (`OState.canonU`) describes it so listed,
with the same enumeration (`DenotesE.canonU_relist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The ghosts of a relisted state** are those of the state, up to order. -/
theorem ghostList_perm_of_relist {u u' : OState D} (hv : u'.verts.Perm u.verts)
    (hbl : u'.blacks.flatten.Perm u.blacks.flatten) (hfr : u'.fringes = u.fringes) :
    u'.ghostList.Perm u.ghostList := by
  unfold OState.ghostList
  rw [hfr]
  exact (hv.flatMap_right _).append (hbl.flatMap_right _)

/-- **The cleaned decorations of a relisted state** are those of the state. -/
theorem canonBase_deco_of_relist {u u' : OState D} (hdeco : u'.deco = u.deco)
    (hv : u'.verts.Perm u.verts) (hbl : u'.blacks.flatten.Perm u.blacks.flatten) :
    u'.canonBase.deco = u.canonBase.deco := by
  have hfr : u'.fringes = u.fringes := congrArg Deco.fringes hdeco
  have hG := ghostList_perm_of_relist hv hbl hfr
  have hmem : ∀ n, n ∈ u'.ghostLegsAll ↔ n ∈ u.ghostLegsAll := fun n => (hG.flatMap_right _).mem_iff
  show (⟨u'.S.right, u'.C.shore, u'.cname, fun x => (u'.seg x).filter (ghostKeep u'.ghostLegsAll),
    fun x => if x ∈ u'.blacks.flatten then fringeClean (u'.fringes x) else u'.fringes x⟩ : Deco D) =
    ⟨u.S.right, u.C.shore, u.cname, fun x => (u.seg x).filter (ghostKeep u.ghostLegsAll),
    fun x => if x ∈ u.blacks.flatten then fringeClean (u.fringes x) else u.fringes x⟩
  have hc : u'.cname = u.cname := congrArg Deco.cname hdeco
  have hs : u'.seg = u.seg := congrArg Deco.seg hdeco
  have hr : (⇑u'.S.right : D → D) = ⇑u.S.right := congrArg Deco.right hdeco
  have hsh' : u'.C.shore = u.C.shore := congrArg Deco.shore hdeco
  rw [hr, hsh', hc, hs, hfr]
  congr 1
  · funext x
    refine List.filter_congr fun y _ => ?_
    cases y with
    | inl n => simp only [ghostKeep, hmem n]
    | inr _ => rfl
  · funext x
    by_cases h : x ∈ u.blacks.flatten
    · rw [if_pos (hbl.mem_iff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hbl.mem_iff.mp h')), if_neg h]

/-- **The reading of a face of a record listed from another dart**, through the entries of the state at its darts. -/
theorem reading_rotate_of_match {r : Record} {nm : Naming} {m : ℕ} {e : D ≃ Fin m}
    {dcs : Deco D} {f : List ℕ × List (List RItem) × ℕ}
    (hent : List.Forall₂ (fun (ww : D × D) (its : List RItem) => dcs.entry ww.1 ww.2 =
      (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1) (j : ℕ) :
    ∃ t, dcs.reading ((dartsOf e f.1).rotate j) =
      ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t := by
  have hmapE := forall₂_map_eq hent
  obtain ⟨t, ht⟩ := Deco.reading_rotate_entries dcs (dartsOf e f.1) _ hmapE j
  refine ⟨t, ?_⟩
  rw [ht, Record.faceReading, readingLegs_flatten]
  congr 1
  simp [List.map_flatten, List.map_reverse, Function.comp_def]

/-- **A face of the state with every ghost removed, listed from another dart in the relisted state**, matches the
same face of the record. -/
theorem faceMatch_canonU_rotate {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming}
    {e : D ≃ Fin r.graph.count} {u u' : OState D}
    (hdeco : u'.deco = u.deco) (hltr : u'.ltr = u.ltr)
    (hcd : u'.canonBase.deco = u.canonBase.deco) (hG : u'.ghostList.Perm u.ghostList)
    (hGnd : (u'.ghostList.flatMap CTree.legs).Nodup) (dc : Deco D)
    (hdc : ∀ L, itemLegs (dc.reading L) = itemLegs (u.deco.reading L)) (k : ℕ) {w : WRec D}
    (hnd : (itemLegs (u.canonBase.deco.reading w.ds)).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : FaceMatch K r nm e u.canonBase.deco.entry u.ltr f w.ds
      (ghostCapMap (fun n => Kt.dim (u.ltr n).1) u.ghostList (itemLegs (u.deco.reading w.ds))
        (itemLegs (u.canonBase.deco.reading w.ds)) w.R) (u.canonBase.deco.reading w.ds)) :
    FaceMatch K r nm e u'.canonBase.deco.entry u'.ltr f (w.rotate dc k).ds
      (ghostCapMap (fun n => Kt.dim (u'.ltr n).1) u'.ghostList (itemLegs (u'.deco.reading (w.rotate dc k).ds))
        (itemLegs (u'.canonBase.deco.reading (w.rotate dc k).ds)) (w.rotate dc k).R)
      (u'.canonBase.deco.reading (w.rotate dc k).ds) := by
  obtain ⟨j, t, hds, hrd, -⟩ := hf.names
  set Lr := readingLegs r.program nm (Record.faceReading f)
  have hLnd : Lr.Nodup := by
    have := hnd
    rw [hrd, ← List.map_rotate, itemLegs_map_inl] at this
    exact List.nodup_rotate.mp this
  obtain ⟨j₀, hj₀⟩ := w.rotate_ds_eq dc k
  have hds' : (w.rotate dc k).ds = (dartsOf e f.1).rotate (j + j₀) := by rw [hj₀, hds, List.rotate_rotate]
  obtain ⟨t', ht'⟩ := reading_rotate_of_match (dcs := u.canonBase.deco) hf.1 (j + j₀)
  have hrd' : u'.canonBase.deco.reading (w.rotate dc k).ds = (Lr.map Sum.inl).rotate t' := by
    rw [hcd, hds']; exact ht'
  rw [hcd, hltr]
  refine FaceMatch.change hf hLnd (fun _ _ _ _ => rfl) hds' (by rw [← hcd]; exact hrd') fun ℓ _ => ?_
  -- the maps on the names
  have hN'nd : (itemLegs (u'.canonBase.deco.reading (w.rotate dc k).ds)).Nodup := by
    rw [hrd', ← List.map_rotate, itemLegs_map_inl]; exact List.nodup_rotate.mpr hLnd
  have e₁ := ghostCapMap_names (fun n => Kt.dim (u.ltr n).1) u'.ghostList hN'nd
    (canonBase_names_sub u' (w.rotate dc k).ds) (w.rotate dc k).R ℓ
  have e₂ := ghostCapMap_names (fun n => Kt.dim (u.ltr n).1) u.ghostList hnd
    (canonBase_names_sub u w.ds) w.R ℓ
  rw [← hcd] at e₂ ⊢
  rw [e₁, e₂]
  -- the rotated face reads the old map on the names
  have hrot : ∀ ℓ', (w.rotate dc k).R ((itemLegs (u'.deco.reading (w.rotate dc k).ds)).map ℓ') =
      w.R ((itemLegs (u.deco.reading w.ds)).map ℓ') := fun ℓ' => by
    rw [hdeco, ← hdc, ← hdc]; exact w.rotate_region dc k ℓ'
  rw [ghostCapV_congr_F _ _ _ hrot, ghostCapV_perm _ hG hGnd]
  refine ghostCapV_congr_names _ _ (fun n => ?_) _ _
  rw [hdeco, ← hdc, ← hdc]
  obtain ⟨e₁', e₂'⟩ := w.reading_rotate dc k
  rw [e₁', e₂']
  simp only [SymPlGH.Decision.Even.Open.itemLegs_append, List.mem_append]
  tauto

/-- **A record describing the state with every ghost removed describes it relisted**, with the same enumeration:
the records of the vertices and the black faces up to order (each black face rotated), the inner white faces up to
order, each listed from another dart (`WRec.rotate`, for a decoration with the legs of the readings of the state). -/
theorem DenotesE.canonU_relist {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming}
    {e : D ≃ Fin r.graph.count} {u u' : OState D} (h : DenotesE Kt K r nm e (u.canonU Kt))
    (hb : u'.base = u.base) (hdeco : u'.deco = u.deco) (hpieces : u'.pieces = u.pieces)
    (houter : u'.outerMap = u.outerMap) (hltr : u'.ltr = u.ltr) (hlegs : u'.legs = u.legs)
    (hcorners : u'.corners = u.corners) (hv : u'.verts.Perm u.verts)
    (hbl : u'.blacks.flatten.Perm u.blacks.flatten) (dc : Deco D)
    (hdc : ∀ L, itemLegs (dc.reading L) = itemLegs (u.deco.reading L)) (kw : WRec D → ℕ)
    (hw : u'.whites.Perm (u.whites.map fun w => w.rotate dc (kw w)))
    (hgnd : u.ghostLegsAll.Nodup)
    (hnd : ∀ w ∈ u.whites, (itemLegs (u.canonBase.deco.reading w.ds)).Nodup) :
    DenotesE Kt K r nm e (u'.canonU Kt) := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlg, hcor⟩ := h
  have hS := OState.S_of_base hb
  have hsh := OState.shore_of_base hb
  have hfc := OState.faceColour_of_base hb
  have hbk := OState.black_of_base hb
  have hfrq : u'.fringes = u.fringes := congrArg Deco.fringes hdeco
  have hcn : u'.cname = u.cname := congrArg Deco.cname hdeco
  have hG := ghostList_perm_of_relist hv hbl hfrq
  have hGnd : (u'.ghostList.flatMap CTree.legs).Nodup := (hG.flatMap_right _).nodup_iff.mpr hgnd
  have hcd := canonBase_deco_of_relist hdeco hv hbl
  have hmem : ∀ n, n ∈ u'.ghostLegsAll ↔ n ∈ u.ghostLegsAll := fun n => (hG.flatMap_right _).mem_iff
  have hreadU : ∀ L, u'.deco.reading L = u.deco.reading L := fun L => by rw [hdeco]
  refine ⟨hdim, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_,
    ⟨vs, hvp.trans (hv.map _).symm, ?_⟩, fun d => ?_, ⟨outer, inner, hfaces, ⟨ds₀, by rw [← hp]; exact hpieces, ?_⟩,
      ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · show (e (u'.S.left d)).val = _; rw [hS]; exact hL d
  · show (e (u'.S.right d)).val = _; rw [hS]; exact hR d
  · show u'.C.shore d = _; rw [hsh]; exact hSh d
  · show u'.C.faceColour d = _; rw [hfc]; exact hC d
  · show u'.cname d = _
    have hd' : (u.canonU Kt).black d = true := by
      have : u'.black d = true := hd
      rw [hbk] at this
      exact this
    rw [hcn]; exact hN d hd'
  · show List.Forall₂ _ vs r.vertexTrees
    refine forall₂_imp_mem hvf fun v _ w h' => ?_
    show (e v.root).val = w.1 ∧ CTree.Matches Kt (u'.C.shore v.root) v.tree _
    rw [hsh]; exact h'
  · show List.Forall₂ _ (u'.canonBase.deco.fringes d) _
    rw [hcd]; exact hfr d
  · -- the outer face
    have hrd : (u'.canonU Kt).frame.outerReading = (u.canonU Kt).frame.outerReading :=
      Frame.outerReading_congr hcd hpieces
    have hrd₀ : u'.frame.outerReading = u.frame.outerReading :=
      Frame.outerReading_congr (show u'.deco = u.deco from hdeco) hpieces
    have hrd₁ : u'.canonBase.frame.outerReading = u.canonBase.frame.outerReading :=
      Frame.outerReading_congr hcd hpieces
    have hom : (u'.canonU Kt).outerMap = (u.canonU Kt).outerMap := by
      funext l
      show ghostCapMap _ u'.ghostList (itemLegs u'.frame.outerReading) (itemLegs u'.canonBase.frame.outerReading)
        u'.outerMap l = ghostCapMap _ u.ghostList (itemLegs u.frame.outerReading)
          (itemLegs u.canonBase.frame.outerReading) u.outerMap l
      rw [hrd₀, hrd₁, houter, hltr]
      exact ghostCapV_perm _ hG hGnd _ _ _
    have hen : (u'.canonU Kt).frame.dc.entry = (u.canonU Kt).frame.dc.entry := by
      show u'.canonBase.deco.entry = u.canonBase.deco.entry
      rw [hcd]
    rw [hrd, hom, hen, show (u'.canonU Kt).ltr = (u.canonU Kt).ltr from hltr]
    exact hfo
  · -- the inner faces
    obtain ⟨ws₀, hws₀, hmap⟩ := perm_lift (f := fun w : WRec D => (⟨w.ds,
      ghostCapMap (fun n => Kt.dim (u.ltr n).1) u.ghostList (itemLegs (u.deco.reading w.ds))
        (itemLegs (u.canonBase.deco.reading w.ds)) w.R⟩ : WRec D)) (l := u.whites) (m := ws) hwp.symm
    refine ⟨ws₀.map fun w => (⟨(w.rotate dc (kw w)).ds,
      ghostCapMap (fun n => Kt.dim (u'.ltr n).1) u'.ghostList (itemLegs (u'.deco.reading (w.rotate dc (kw w)).ds))
        (itemLegs (u'.canonBase.deco.reading (w.rotate dc (kw w)).ds)) (w.rotate dc (kw w)).R⟩ : WRec D), ?_, ?_⟩
    · refine (hws₀.map _).trans ?_
      have hBw : (u'.canonU Kt).whites = u'.whites.map fun w => (⟨w.ds,
          ghostCapMap (fun n => Kt.dim (u'.ltr n).1) u'.ghostList (itemLegs (u'.deco.reading w.ds))
            (itemLegs (u'.canonBase.deco.reading w.ds)) w.R⟩ : WRec D) := rfl
      rw [hBw]
      refine List.Perm.trans ?_ (hw.map _).symm
      rw [List.map_map]
      rfl
    · rw [← hmap, List.forall₂_map_right_iff] at hwf
      rw [List.forall₂_map_right_iff]
      refine forall₂_mono_mem hwf fun f _ w hw' h' => ?_
      exact faceMatch_canonU_rotate hdeco hltr hcd hG hGnd dc hdc (kw w) (hnd w (hws₀.subset hw')) h'
  · show ∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), u'.ltr a.1 = a.2
    rw [hltr]; exact hlet
  · show ∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves, _ = _
    intro t ht o ho
    have := hro t ht o ho
    show (names nm o.1 readSide 0 _).map u'.ltr = _
    rw [hltr]; exact this
  · show (u'.legs.filter fun n => !decide (n ∈ u'.ghostLegsAll)).Perm _
    have : (u'.legs.filter fun n => !decide (n ∈ u'.ghostLegsAll)) =
        u.legs.filter fun n => !decide (n ∈ u.ghostLegsAll) := by
      rw [hlegs]; exact List.filter_congr fun n _ => by simp only [hmem n]
    rw [this]; exact hlg
  · show u'.corners.Perm (_ ++ (u'.verts.map fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)).map
      fun v => u'.cname v.root)
    rw [hcorners, hcn]
    refine hcor.trans (List.Perm.append_left _ ?_)
    exact (hv.map _).map _ |>.symm

end SymPlGH.Paper.Section14Record
