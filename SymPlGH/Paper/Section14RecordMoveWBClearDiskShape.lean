module

public import SymPlGH.Paper.Section14RecordMoveWBClearDisk
public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts
public import SymPlGH.Paper.Section14RecordMoveM2InvContentWord
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The disk of the cleared record lies unrotated (proof of Theorem 14.10, `Clearing`)

In the cleared state of a white bigon the disk `[φ d, d]` reads the first sides of the stacks `psX` and `psY`
(`wbClear_disk_reading`). These are legs of the trees of `d` and of `φ d` outside their ghosts, since the legs of a
tree are distinct and the stack on the leaf of a corner is no ghost (`stack_not_ghostLeg`); so the canonical cleaned
state reads the same (`wbClear_canon_disk_reading`). A record describing the canonical cleaned state and listing the
disk `[F i, i]` then has the disk unrotated on the state's word (`diskUnrotated_of_canon`): its face reads, leg by leg,
the two first sides, and its content is a vector on the word of these legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-! ## The first sides of the stacks are no ghost legs -/

/-- **The legs of two records of a state that share a leg are those of one record.** -/
theorem vert_of_leg_wb {X : OState D} (inv : StateInv Kt letters decs PM X) {u v : VRec D}
    (hu : u ∈ X.verts) (hv : v ∈ X.verts) {n : ℕ} (hnu : n ∈ u.tree.legs) (hnv : n ∈ v.tree.legs) : u = v := by
  have hnd : (X.verts.flatMap fun v => v.tree.legs).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp inv.objLegs_nodup).1).1
  by_contra hne
  have hp' : X.verts.Pairwise (fun a b : VRec D => n ∈ a.tree.legs → n ∈ b.tree.legs → False) :=
    (List.nodup_flatMap.mp hnd).2.imp fun h ha hb => h ha hb
  haveI : Std.Symm (fun a b : VRec D => n ∈ a.tree.legs → n ∈ b.tree.legs → False) :=
    ⟨fun _ _ h ha hb => h hb ha⟩
  exact hp'.forall hu hv hne hnu hnv

theorem tree_legs_nodup_wb {X : OState D} (inv : StateInv Kt letters decs PM X) {v : VRec D}
    (hv : v ∈ X.verts) : v.tree.legs.Nodup :=
  (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp inv.objLegs_nodup).1).1).1 v hv

/-- **A leg of the stack on the first leaf of a record is no leg of a ghost** of the state with its marks stripped,
when the fringes on the black faces have no ghosts. -/
theorem stack_not_ghostLeg {X : OState D} (inv : StateInv Kt letters decs PM X)
    (hfr : ∀ e ∈ X.blacks.flatten, (X.fringes e).any fringeHasGhost = false)
    {r₀ : D} {ds : List D} {ps : StripStack} {k : ℕ} {rest : List CTree}
    (hv : (⟨r₀, ds, .copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) :: rest))⟩ : VRec D) ∈
      X.verts)
    (hk : k ≠ markOne ∧ k ≠ markTwo) {n : ℕ} (hn : n ∈ stackFirst ps ∨ n ∈ stackSecond ps) :
    n ∉ X.strip.ghostLegsAll := by
  intro hg
  unfold OState.ghostLegsAll OState.ghostList at hg
  obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨u', hu', hgu⟩ := List.mem_flatMap.mp hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    have hgl : n ∈ u.tree.legs := by
      have := (ghosts_subperm_legs u.tree.stripMarks).subset (List.mem_flatMap.mpr ⟨g, hgu, hng⟩)
      rwa [CTree.legs_stripMarks] at this
    set A := SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) with hA
    have hnA : n ∈ A.legs := by
      rw [hA, legs_stackOn_leaf]; exact List.mem_append.mpr hn
    have hnv : n ∈ (CTree.copy (CForest.ofList (A :: rest))).legs := by
      simp only [CTree.legs, CForest.ofList, CForest.legs, List.mem_append]
      exact Or.inl hnA
    have e := vert_of_leg_wb inv hu hv hgl hnv
    subst e
    have hnd : (CTree.copy (CForest.ofList (A :: rest))).stripMarks.legs.Nodup := by
      rw [CTree.legs_stripMarks]; exact tree_legs_nodup_wb inv hv
    have hp := CTree.legs_perm_gclean (CTree.copy (CForest.ofList (A :: rest))).stripMarks
    have hA' : A = stackOn ps (.leaf k) := by rw [hA, stackOn_open]
    obtain ⟨hgA, hngA⟩ := gclean_stackOn_leaf k ps
    have hsA := stripMarks_stackOn_leaf_of_ne hk.1 hk.2 ps
    rw [← hA'] at hgA hngA hsA
    obtain ⟨e₁, -⟩ := cleanTree_copy hsA hgA hngA (CForest.ofList rest)
    have hcl : n ∈ (CTree.copy (CForest.ofList (A :: rest))).stripMarks.gclean.legs := by
      show n ∈ (CTree.copy (.cons A (CForest.ofList rest))).stripMarks.gclean.legs
      rw [e₁]
      simp only [CTree.legs, CForest.legs, List.mem_append]
      exact Or.inl hnA
    have hgh : n ∈ (CTree.copy (CForest.ofList (A :: rest))).stripMarks.ghosts.flatMap CTree.legs :=
      List.mem_flatMap.mpr ⟨g, hgu, hng⟩
    exact (List.nodup_append.mp (hp.nodup_iff.mp hnd)).2.2 n hcl n hgh rfl
  · obtain ⟨e, he, hge⟩ := List.mem_flatMap.mp hg
    have := (fringeClean_of_none (hfr e he)).2
    change g ∈ fringeGhosts (X.fringes e) at hge
    rw [this] at hge
    exact List.not_mem_nil hge

/-! ## The disk of the canonical cleaned state -/

section Disk

variable {st : OState D} {d : D}

/-- **The disk of the canonical cleaned cleared state reads the first sides of `psX`, then those of `psY`**, when
the fringes on the black faces of the cleared state have no ghosts. -/
theorem wbClear_canon_disk_reading (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st)
    (h : WBAt st d)
    (hfr : ∀ e ∈ (st.wbClear Kt d).blacks.flatten, ((st.wbClear Kt d).fringes e).any fringeHasGhost = false) :
    ((st.wbClear Kt d).canon Kt).deco.reading [SymPlGH.Decision.Even.Open.facePerm st.S d, d] =
      (stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d)).map Sum.inl := by
  obtain ⟨hoi, -, hbase, -, hcn, hwd, hvx, hvy, hfr₁, hfr₂⟩ := h.wbClear_spec laws hst
  set X := st.wbClear Kt d with hX
  have inv := hoi.inv
  have hS : X.S = st.S := OState.S_of_base hbase
  have hvx' : (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: (st.wbRecX d).1, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn (st.wbPsX Kt d) (.leaf (X.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) ::
        (st.wbPartsX d).2.2))⟩ : VRec D) ∈ X.verts := by rw [hcn]; exact hvx
  have hvy' : (⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: (st.wbRecY d).1, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn (st.wbPsY Kt d) (.leaf (X.cname (st.S.left⁻¹ (st.S.right d)))) ::
        (st.wbPartsY d).2.2))⟩ : VRec D) ∈ X.verts := by rw [hcn]; exact hvy
  have hsx := first_corner_stack inv hvx'
  have hsy := first_corner_stack inv hvy'
  have hbx : X.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true := by rw [OState.black_of_base hbase]; exact h.black_kz
  have hby : X.black (st.S.left⁻¹ (st.S.right d)) = true := by rw [OState.black_of_base hbase]; exact h.black_kb
  have ngx : ∀ n ∈ stackFirst (st.wbPsX Kt d), n ∉ X.strip.ghostLegsAll := fun n hn =>
    stack_not_ghostLeg inv hfr hvx' (inv.cname_mark _ hbx) (Or.inl hn)
  have ngy : ∀ n ∈ stackFirst (st.wbPsY Kt d), n ∉ X.strip.ghostLegsAll := fun n hn =>
    stack_not_ghostLeg inv hfr hvy' (inv.cname_mark _ hby) (Or.inl hn)
  have hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm X.S) [SymPlGH.Decision.Even.Open.facePerm st.S d, d] :=
    (inv.records.whiteCycle _ (List.mem_map_of_mem hwd)).1
  have hφ : SymPlGH.Decision.Even.Open.facePerm X.S (SymPlGH.Decision.Even.Open.facePerm st.S d) = d := by
    have := hcyc.2.2 0 (by simp)
    simpa using this
  have hR : X.S.right (SymPlGH.Decision.Even.Open.facePerm st.S d) = st.S.left⁻¹ d := by
    rw [hS] at hφ ⊢
    have e : st.S.left (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S d)) = d := hφ
    exact Equiv.Perm.eq_inv_iff_eq.mpr e
  have hfl : ∀ y, X.fringes y = [] → (X.canon Kt).deco.fringeLegs y = [] := by
    intro y hy
    show ((if y ∈ X.strip.blacks.flatten then fringeClean (X.strip.fringes y) else X.strip.fringes y).flatMap
      fun f => f.2.legs) = []
    have : X.strip.fringes y = [] := hy
    rw [this]
    split <;> rfl
  have hsg : ∀ y, (X.canon Kt).seg y = ((X.seg y).filter notMark).filter (ghostKeep X.strip.ghostLegsAll) :=
    fun _ => rfl
  rw [Deco.reading_pair]
  have e₁ : (X.canon Kt).deco.right d = st.S.right d := by show X.S.right d = _; rw [hS]
  have e₂ : (X.canon Kt).deco.right (SymPlGH.Decision.Even.Open.facePerm st.S d) = st.S.left⁻¹ d := hR
  rw [e₁, e₂, hfl _ hfr₁, hfl _ hfr₂]
  show (([] : List ℕ).map Sum.inl ++ (X.canon Kt).seg (st.S.left⁻¹ d) ++
    (([] : List ℕ).map Sum.inl ++ (X.canon Kt).seg (st.S.right d))) = _
  rw [hsg, hsg, hsx, hsy, filter_notMark_map_inl, filter_notMark_map_inl, ghostKeep_map_inl ngx,
    ghostKeep_map_inl ngy]
  simp

/-- **The dart `d` is not on the outer face of the canonical cleaned cleared state.** -/
theorem wbClear_canon_not_outer (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st)
    (h : WBAt st d) {ds₀ : List D} (hp₀ : ((st.wbClear Kt d).canon Kt).pieces = [.face ds₀]) : d ∉ ds₀ := by
  obtain ⟨hoi, -, -, -, -, hwd, -⟩ := h.wbClear_spec laws hst
  have inv := hoi.inv
  have hp : (st.wbClear Kt d).pieces = [.face ds₀] := hp₀
  intro hd₀
  have nd := inv.records.faceNodup
  rw [List.flatten_append] at nd
  have hdw : d ∈ ((st.wbClear Kt d).blacks ++ (st.wbClear Kt d).whites.map (·.ds)).flatten := by
    rw [List.flatten_append]
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hwd, by simp⟩)
  have hdo : d ∈ (facePieces (st.wbClear Kt d).pieces).flatten := by rw [hp]; simpa [facePieces] using hd₀
  exact (List.nodup_append.mp nd).2.2 d hdw d hdo rfl

end Disk

/-! ## The disk of the record -/

variable {K : RecordKit}

theorem faceGet_mem_of_ne {r : Record} {fi : ℕ} (h : (r.faceGet fi).1 ≠ []) : r.faceGet fi ∈ r.faces := by
  by_cases hfi : fi < r.faces.length
  · exact faceGet_mem hfi
  · exfalso; apply h
    unfold Record.faceGet
    rw [List.getD_eq_default _ _ (by omega)]

/-- **A record describing the canonical cleaned cleared state, listing the disk `[F i, i]`, has the disk
unrotated on the state's word.** -/
theorem diskUnrotated_of_canon (laws : KitLaws Kt letters decs) {st : OState D} {d : D}
    (hst : OpenInv Kt letters decs PM st) (h : WBAt st d)
    (hfr : ∀ e ∈ (st.wbClear Kt d).blacks.flatten, ((st.wbClear Kt d).fringes e).any fringeHasGhost = false)
    {ds : List D} (hp : st.pieces = [.face ds])
    {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e ((st.wbClear Kt d).canon Kt)) (hS : StageInv K letters r)
    (hdisk : (r.faceGet (r.diskIdx (e d).val)).1 = [r.graph.F (e d).val, (e d).val]) :
    DiskUnrotated K r nm (e d).val (st.wbPsX Kt d) (st.wbPsY Kt d)
      ((st.wbClear Kt d).legWord (stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d))) := by
  obtain ⟨hoi, -, hbase, -, -, -⟩ := h.wbClear_spec laws hst
  set X := st.wbClear Kt d with hX
  set f := r.faceGet (r.diskIdx (e d).val) with hfdef
  have hf : f ∈ r.faces := faceGet_mem_of_ne (by rw [hdisk]; simp)
  obtain ⟨hdim, ⟨hL, hR, hSh, -, -, hV, hFr, ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩⟩, hlet, hro,
    -, -⟩ := hD
  have hS' : (X.canon Kt).S = st.S := OState.S_of_base hbase
  -- the darts of the face
  have hFd : r.graph.F (e d).val = (e (SymPlGH.Decision.Even.Open.facePerm st.S d)).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    have h1 := hR d; have h2 := hL ((X.canon Kt).S.right d)
    rw [hS'] at h1 h2
    unfold DartCode.L DartCode.R
    rw [← h1, ← h2]; rfl
  have hdo : dartsOf e f.1 = [SymPlGH.Decision.Even.Open.facePerm st.S d, d] := by
    rw [hdisk, hFd]
    simp [dartsOf]
  -- the entries of the face
  have hentry : ∀ (rd : List Decision.Even.Open.Item) (R : List ℕ → ℂ) (ds' : List D),
      FaceMatch K r nm e (X.canon Kt).frame.dc.entry (X.canon Kt).ltr f ds' R rd →
      (readingLegs r.program nm (Record.faceReading f)).map Sum.inl =
        (X.canon Kt).deco.reading [SymPlGH.Decision.Even.Open.facePerm st.S d, d] := by
    intro rd R ds' hm
    have h1 := hm.1
    rw [hdo] at h1
    have hlen : f.2.1.length = 2 := by
      rw [hS.facesNodup.2.2 f hf, hdisk]; rfl
    obtain ⟨its₀, its₁, hits⟩ : ∃ a b, f.2.1 = [a, b] := by
      match hh : f.2.1, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hits] at h1
    have hz : ([SymPlGH.Decision.Even.Open.facePerm st.S d, d].zip
        ([SymPlGH.Decision.Even.Open.facePerm st.S d, d].rotate ([SymPlGH.Decision.Even.Open.facePerm st.S d,
          d].length - 1))) = [(SymPlGH.Decision.Even.Open.facePerm st.S d, d),
            (d, SymPlGH.Decision.Even.Open.facePerm st.S d)] := rfl
    rw [hz] at h1
    obtain ⟨ha, hb⟩ : (X.canon Kt).frame.dc.entry (SymPlGH.Decision.Even.Open.facePerm st.S d) d = (readingLegs r.program nm its₀).map Sum.inl ∧
        (X.canon Kt).frame.dc.entry d (SymPlGH.Decision.Even.Open.facePerm st.S d) = (readingLegs r.program nm its₁).map Sum.inl := by
      cases h1 with
      | cons h₁ h₂ => cases h₂ with
        | cons h₃ _ => exact ⟨h₁, h₃⟩
    have hrd : (X.canon Kt).deco.reading [SymPlGH.Decision.Even.Open.facePerm st.S d, d] =
        (X.canon Kt).deco.entry d (SymPlGH.Decision.Even.Open.facePerm st.S d) ++ (X.canon Kt).deco.entry (SymPlGH.Decision.Even.Open.facePerm st.S d) d := by
      simp [Deco.reading, Deco.chain]
    rw [hrd]
    change _ = (X.canon Kt).frame.dc.entry d (SymPlGH.Decision.Even.Open.facePerm st.S d) ++ (X.canon Kt).frame.dc.entry (SymPlGH.Decision.Even.Open.facePerm st.S d) d
    rw [ha, hb, Record.faceReading, hits]
    simp [readingLegs, List.flatMap_append]
  -- the face is an inner face
  have hread := wbClear_canon_disk_reading laws hst h hfr
  have hfin : f ∈ inner := by
    rw [hfaces] at hf
    rcases List.mem_cons.mp hf with hfo' | hfi
    · exfalso
      rw [← hfo'] at hfo
      obtain ⟨j, -, hj, -⟩ := hfo.2
      apply wbClear_canon_not_outer laws hst h hp₀
      rw [hj, hdo]
      exact List.mem_rotate.mpr (by simp)
    · exact hfi
  obtain ⟨w, -, hfw⟩ := forall₂_mem_left_norm hwf _ hfin
  have hlegs := hentry _ _ _ hfw
  rw [hread] at hlegs
  have hlegs' : readingLegs r.program nm (Record.faceReading f) =
      stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d) :=
    List.map_injective_iff.mpr Sum.inl_injective hlegs
  -- the content
  obtain ⟨its, hel, -⟩ := hS.contentItems f hf
  have hlt : f.2.2 < r.exprs.length := by
    by_contra hi
    unfold Record.exprLegs at hel
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at hel
    cases hel
  obtain ⟨src, tgt, hel', hsrc, -, -⟩ := hS.typed f.2.2 hlt
  rw [hel] at hel'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hel')
  refine ⟨f, hf, by rw [hdisk]; simp, hdisk, hlegs', by rw [← hsrc]; rfl, ?_⟩
  -- the content word is the word of the legs
  rw [hS.contentWord f hf, ← hlegs']
  have huc : UInv Kt letters decs PM X.strip := by
    obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st) d hp
    exact OState.uinv_strip hoi.inv hoi.supply hpc
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st) d hp
  have hu := uinv_canon huc (ds := dsc) hpc
  have hT := trees_letters_of hu e hSh hV hFr hS.stretchesKeyed hlet hro
  have hit : ∀ it ∈ Record.faceReading f, (it.legs r.program nm).map (X.canon Kt).ltr = r.itemWord it :=
    fun it hit => items_letters _ hS.keysNodup hT it (hS.itemsOfTrees it (mem_allItems_of_reading hf hit))
  rw [flatMap_letters hit]
  rfl

end SymPlGH.Paper.Section14Record
