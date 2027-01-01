module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesAll
public import SymPlGH.Paper.Section14RecordMoveWBTermVacBeyondState
public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14RecordMoveWBVacOutClean
public import SymPlGH.Paper.Section14RecordMoveWBTermVacClean
public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskCap
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv
public import SymPlGH.Paper.Section14RecordMoveWBTermVacSimilar
public import SymPlGH.Paper.Section14RecordMoveWBTermVacDenotes
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesRecord
public import SymPlGH.Paper.Section14OpenUnmarkedCanonClean
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvStage

/-!
# The unshaded bigon on records: the vacuum step (proof of Theorem 14.10, `The content`)

`wbVacSpec_holds`: the record after the vacuum step (`Record.vacRec`) describes the cleaned state after the vacuum
step of the term of the stored form of the disk, with the invariants, the forms, the shapes and the bounds of
`WBVacSpec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The face at the place of a dart** is the face holding it. -/
theorem vac_getD_faceIdx {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1) :
    r.vacFaceIdx j < r.faces.length ∧ r.faces.getD (r.vacFaceIdx j) ([], [], 0) = f := by
  have hex : ∃ g ∈ r.faces, decide (j ∈ g.1) = true := ⟨f, hf, by simpa using hj⟩
  have hlt : r.vacFaceIdx j < r.faces.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt]
  have hp : decide (j ∈ (r.faces[r.vacFaceIdx j]).1) = true := List.findIdx_getElem (w := hlt)
  exact eq_of_mem_flatMap_disjoint Prod.fst hnd (List.getElem_mem hlt) hf (by simpa using hp) hj

/-- **The disk reads `a₁` after the vacuum step.** -/
theorem vac_a₁_mem_disk {Dt : Type} [Fintype Dt] [DecidableEq Dt] {t : OState Dt} (pre post : List (VRec Dt)) (v₀ : Dt)
    (ds : List Dt) (T₀ : CTree) (r : Dt) (M : Letter) (a₁ a₂ : ℕ) {L : List Dt}
    (cyc : IsCycleList (facePerm t.S) L) (sep : t.S.left (t.S.left r) ∈ L → r ∉ L)
    (hbc : t.S.left r ≠ t.S.left⁻¹ r) (hW : t.S.left (t.S.left r) ∈ L) :
    a₁ ∈ itemLegs ((t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L) := by
  obtain ⟨A, B, -, h⟩ := (readChangeT t pre post v₀ ds T₀ r M a₁ a₂ cyc sep hbc).2.1 hW
  rw [h]
  simp [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs]

/-- **The vacuum step on records**, with operations of the kit on forms that rotate inverses. -/
theorem wbVacSpec_holds
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) :
    WBVacSpec Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbTermOf K K.wire) (Record.vacRec ops₀) := by
  intro laws wl _ _ hmc hK hbl hbase Dt _ _ st r nm e ds c d hu hcl hp spot hoi h hD hs hF hdisk hshX hshY hvsh hexp
  have hvr : Record.vacRec ops₀ r (e d).val = r.vacFull ops₀ (e d).val := rfl
  -- the cleared state and its canonical cleaned state
  obtain ⟨hc, -, basec, -, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hoi
  have hS : ((st.liftAt c).wbClear Kt d).S = (st.liftAt c).S := OState.S_of_base basec
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  have huc : UInv Kt letters decs PM ((st.liftAt c).wbClear Kt d).strip := OState.uinv_strip hc.inv hc.supply hpc
  have hrs : ∀ v ∈ ((st.liftAt c).wbClear Kt d).strip.verts, v.tree.RootSafe := by
    intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    exact h.wbClear_rootSafe laws hoi (liftAt_rootSafe hu hcl spot) u hu'
  have hsim : (((st.liftAt c).wbClear Kt d).strip.clean₃ Kt).Similar Kt.dim (((st.liftAt c).wbClear Kt d).canon Kt) := by
    rw [clean₃_eq_dropGhosts Kt hrs]
    exact clean_similar_canon huc hpc
  have hDt : DenotesE Kt K r nm e (((st.liftAt c).wbClear Kt d).canon Kt) := hD.of_similar hsim
  have hut : UInv Kt letters decs PM (((st.liftAt c).wbClear Kt d).canon Kt) := uinv_canon huc hpc
  -- the records of the two vertices and the disk of the cleared state
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  rw [← hS, ← cnamec] at hxc hyc
  rw [← hS] at hwc fr₁ fr₂
  have hcw : WBAt ((st.liftAt c).wbClear Kt d) d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨-, -, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  have hkz : ((st.liftAt c).wbClear Kt d).black _ = true := (OState.black_of_base basec).symm ▸ h.black_kz
  have hkb : ((st.liftAt c).wbClear Kt d).black _ = true := (OState.black_of_base basec).symm ▸ h.black_kb
  have hdk := diskOK_strip hc hpc hwc hkz hkb hxc hyc hread
  -- the disk of the record, its stored form, and the term
  obtain ⟨fD, hfD, hifD, hlistD, hlegsD, hsrcD, htgtD⟩ := hdisk
  have hnd := hs.facesNodup.1
  obtain ⟨hfiD, hgetD⟩ := vac_getD_faceIdx hnd hfD hifD
  obtain ⟨fm, hfo, hfmem, hfmn⟩ := Record.formOfNode_spec (hF.2 fD hfD)
  have hτ : wbTermOf K K.wire r (e d).val = formTerm K r K.wire fm := by
    simp [wbTermOf, Record.faceOf_eq hnd hfD hifD, hfo]
  have hfo' : r.formOfNode (r.faces.getD (r.vacFaceIdx (e d).val) ([], [], 0)).2.2 = some fm := by rw [hgetD]; exact hfo
  -- the disk reads no ghost
  have hcycD : IsCycleList (facePerm ((st.liftAt c).wbClear Kt d).S)
      [facePerm ((st.liftAt c).wbClear Kt d).S d, d] :=
    (hc.inv.records.whiteCycle _ (List.mem_map_of_mem hwc)).1
  have hφφ : ((st.liftAt c).wbClear Kt d).S.right (facePerm ((st.liftAt c).wbClear Kt d).S d) =
      ((st.liftAt c).wbClear Kt d).S.left⁻¹ d := by
    have h0 := hcycD.2.2 0 (by simp)
    simp only [List.length_cons, List.length_nil, List.getElem_cons_zero] at h0
    have h0' : facePerm ((st.liftAt c).wbClear Kt d).S (facePerm ((st.liftAt c).wbClear Kt d).S d) = d := h0
    rw [Equiv.Perm.eq_inv_iff_eq]
    exact h0'
  have hΛnd := hdk.nodup h.phi_ne.symm
  obtain ⟨hΛ, hcap⟩ := vac_diskCapMap_id hdk hΛnd (by rw [hφφ]; exact fr₂) fr₁
  have hτA : (wbTermOf K K.wire r (e d).val).A = fm.left.map K.wire := by rw [hτ]; rfl
  rcases hL : fm.left with _ | N
  · -- no `L` current: the record is kept
    have hvn : r.vacFull (ops₀) (e d).val = r := vacFull_eq_none _ hfo' hL
    rw [hvr, hvn]
    have hM : (wbTermOf K K.wire r (e d).val).A = none := by rw [hτA, hL]; rfl
    have hout : wbVacOut Kt vac st c d (wbTermOf K K.wire r (e d).val) =
        (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
          ((wbTermOf K K.wire r (e d).val).state Kt.dim vac), (st.liftAt c).wbPsY Kt d,
          (wbTermOf K K.wire r (e d).val).state Kt.dim vac) := by
      unfold wbVacOut OState.wbVacStage
      rw [hM]
    obtain ⟨hB, hA, hg, -⟩ := hexp.2 _ List.mem_cons_self
    have hR' : PM.mem (((st.liftAt c).wbClear Kt d).legWord
        (itemLegs (((st.liftAt c).wbClear Kt d).deco.reading [facePerm ((st.liftAt c).wbClear Kt d).S d, d])))
        ((wbTermOf K K.wire r (e d).val).state Kt.dim vac) := by
      rw [hread, itemLegs_map_inl]
      exact nfState_mem wl.emitL wl.vacPlane hg hB hA
    have hsW := hc.withDisk hR'
    have hrsc := h.wbClear_rootSafe laws hoi (liftAt_rootSafe hu hcl spot)
    have hsimN : ((wbVacOut Kt vac st c d (wbTermOf K K.wire r (e d).val)).1.strip.clean₃ Kt).Similar Kt.dim
        ((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
          ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).canon Kt) :=
      OState.wbVacStage_clean₃_none hM hsW hpc hrsc
    have hRc : ∀ l, Valid Kt.dim ((itemLegs ((((st.liftAt c).wbClear Kt d).canon Kt).deco.reading
          [facePerm ((st.liftAt c).wbClear Kt d).S d, d])).map (((st.liftAt c).wbClear Kt d).canon Kt).ltr) l →
        ghostCapMap (fun n => Kt.dim (((st.liftAt c).wbClear Kt d).strip.ltr n).1)
          ((st.liftAt c).wbClear Kt d).strip.ghostList
          (itemLegs (((st.liftAt c).wbClear Kt d).strip.deco.reading [facePerm ((st.liftAt c).wbClear Kt d).S d, d]))
          (itemLegs (((st.liftAt c).wbClear Kt d).strip.canonBase.deco.reading
            [facePerm ((st.liftAt c).wbClear Kt d).S d, d])) ((st.liftAt c).wbClearR Kt d) l =
        ghostCapMap (fun n => Kt.dim (((st.liftAt c).wbClear Kt d).strip.ltr n).1)
          ((st.liftAt c).wbClear Kt d).strip.ghostList
          (itemLegs (((st.liftAt c).wbClear Kt d).strip.deco.reading [facePerm ((st.liftAt c).wbClear Kt d).S d, d]))
          (itemLegs (((st.liftAt c).wbClear Kt d).strip.canonBase.deco.reading
            [facePerm ((st.liftAt c).wbClear Kt d).S d, d])) ((wbTermOf K K.wire r (e d).val).state Kt.dim vac) l := by
      intro l hl
      rw [hΛ] at hl
      have hlen : l.length = (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).length := by
        rw [Valid.length hl, List.length_map]
      rw [hcap _ l hlen, hcap _ l hlen, hexp.1 l hl]
      simp
    have hDW := hDt.of_similar (vac_canon_withDisk_similar hc.inv hut hwc hRc)
    rw [hout]
    exact ⟨nm, e, hDW.of_similar (by rw [← hout]; exact hsimN.symm), fun _ => rfl, hs, hF,
      ⟨fD, hfD, hifD, hlistD, hlegsD, hsrcD, htgtD⟩, hshX, hshY, hvsh, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by omega, by omega, by omega⟩
  · -- the left wire `N`: the darts of the step in the dart code
    have hcodes := vac_codes (S := (((st.liftAt c).wbClear Kt d).canon Kt).S) (c := r.graph) (e := e)
      (fun x => hDt.2.1.1 x) (fun x => hDt.2.1.2.1 x) d
    obtain ⟨hφc, hkbc, hbeyc⟩ := hcodes
    -- the vertex of `φ d` in the canonical cleaned state and its record tree
    obtain ⟨v, hvt, hvroot⟩ : ∃ v ∈ (((st.liftAt c).wbClear Kt d).canon Kt).verts,
        v.root = facePerm ((st.liftAt c).wbClear Kt d).S d :=
      ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hyc, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨w, hw, hw1, hm⟩ := vac_vertex_tree hDt hvt
    have hroots := vac_roots_nodup hut hDt
    have hφv : r.graph.vacPhi (e d).val = (e v.root).val := by rw [hvroot]; exact hφc
    have hwT : r.wbTreeAt (r.graph.vacPhi (e d).val) = w.2 := by
      rw [hφv, ← hw1, Record.wbTreeAt_eq hroots hw]
    have htS : (((st.liftAt c).wbClear Kt d).canon Kt).S = (st.liftAt c).S := hS
    rw [htS] at hφc hkbc hbeyc
    -- the dart `kb` of the deleted `Q`
    have hkbe : (((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
        ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root) = (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) := by
      rw [htS, hvroot, hS]; show (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left
        ((st.liftAt c).S.right d))) = _; simp
    have hkbB : (((st.liftAt c).wbClear Kt d).canon Kt).black ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
        ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root)) = true := by
      rw [hkbe]; exact (OState.black_of_base basec).symm ▸ h.black_kb
    have hkbN : ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) =
        r.vacCorner (e d).val := by
      unfold Record.vacCorner
      rw [hkbc]
      have := hDt.2.1.2.2.2.2.1 ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) (by rw [← hkbe]; exact hkbB)
      exact this
    -- the crossing above the leaf of `Q`, from the shape of the tree of `φ d`
    obtain ⟨T, hRT, hST⟩ := hvsh.1
    rw [← hφc] at hRT
    rw [hkbN] at hST
    have hcn : (r.wbTreeAt (r.graph.vacPhi (e d).val)).cornerNames.Nodup := by
      rw [hwT]; exact vac_cornerNames_nodup hut hvt hm
    obtain ⟨hcrN, hcrS⟩ := vacCross_of_top hRT hST hcn
    -- the face of `kb`
    have hcolkb : (((st.liftAt c).wbClear Kt d).canon Kt).C.faceColour
        ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) = false := by
      rw [← hkbe]
      have h2 := (((st.liftAt c).wbClear Kt d).canon Kt).black_leftInv
        ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root))
      rw [hkbB] at h2
      have h3 : (((st.liftAt c).wbClear Kt d).canon Kt).black ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
          ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
            v.root))) = (((st.liftAt c).wbClear Kt d).canon Kt).C.faceColour ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
          ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root)) := by
        show (((st.liftAt c).wbClear Kt d).canon Kt).C.faceColour ((((st.liftAt c).wbClear Kt d).canon Kt).S.left
          ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ _)) = _
        simp
      rw [← h3, h2]; rfl
    obtain ⟨fB, hfB, hkB⟩ := vac_white_dart_face hut hDt hcolkb
    rw [← hkbc] at hkB
    have hφd : facePerm (st.liftAt c).S d ≠ d := h.phi_ne
    have hφi : r.graph.vacPhi (e d).val ≠ (e d).val := by
      rw [hφc]; exact fun h' => hφd (e.injective (Fin.ext h'))
    have hkbd : (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) ≠ d := fun h' => by
      have := congrArg (st.liftAt c).C.shore h'
      rw [h.shore_kb, h.shoreL] at this
      exact absurd this (by decide)
    have hkbφ : (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) ≠ facePerm (st.liftAt c).S d := by
      have hnodv := (List.nodup_flatMap.mp hc.inv.records.vertNodup).1 _
        (List.mem_map_of_mem (f := fun v : VRec Dt => (v.root, v.ds)) hyc)
      rw [hS] at hnodv
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnodv
      exact fun h' => hnodv.1.2.1 h'.symm
    have hlistF : fD.1 = [r.graph.vacPhi (e d).val, (e d).val] := hlistD
    have hkD : r.graph.vacKb (e d).val ∉ fD.1 := by
      rw [hlistF, hkbc, hφc]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h' => hkbφ (e.injective (Fin.ext h')), fun h' => hkbd (e.injective (Fin.ext h'))⟩
    -- the places of the sides of the crossing
    have hlocS : ∀ κ p inv, r.vacCross (e d).val = some (κ, p, inv) → ∀ x : Dt, (∃ f ∈ r.faces, (e x).val ∈ f.1) →
        VacLocC r nm κ p v.root ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
          ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root))
          ((((st.liftAt c).wbClear Kt d).canon Kt).deco.fringeLegs ((((st.liftAt c).wbClear Kt d).canon Kt).S.right
            ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root))))
          x (r.vacEntryOf (e x).val) := by
      intro κ p inv hc
      by_cases hps : stackWord ((st.liftAt c).wbPsY Kt d) = []
      · rw [hcrN hps] at hc; exact absurd hc (by simp)
      · obtain ⟨κ', p', hc', -, htop⟩ := hcrS hps
        rw [hc] at hc'
        simp only [Option.some.injEq, Prod.mk.injEq] at hc'
        obtain ⟨rfl, rfl, -⟩ := hc'
        rw [hwT] at htop
        exact vac_locC_state hut hDt hs hvt hw hm htop hkbB
    have hWface : ∃ f ∈ r.faces, (e v.root).val ∈ f.1 := ⟨fD, hfD, by rw [← hφv, hlistF]; simp⟩
    have hKface : ∃ f ∈ r.faces, (e ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹
        ((((st.liftAt c).wbClear Kt d).canon Kt).S.left⁻¹ v.root))).val ∈ f.1 := ⟨fB, hfB, by rw [hkbe, ← hkbc]; exact hkB⟩
    have hsite : VacSite r (e d).val := by
      refine vac_site_of hs hfD hifD hfB hkB hkD hφi (Or.inl hlistF) (fun κ p inv hc => ?_) (fun κ p inv hc => ?_)
        (fun hc => ?_)
      · obtain ⟨E₀, hE₀, -⟩ := (hlocS κ p inv hc v.root hWface).2.1 rfl
        exact ⟨E₀, by rw [hφv]; exact hE₀⟩
      · obtain ⟨S, B, hSB, -⟩ := (hlocS κ p inv hc _ hKface).2.2.1 rfl
        exact ⟨S, B, by rw [hkbc, ← hkbe]; exact hSB⟩
      · have hb : r.graph.vacBeyond (e d).val = (e ((facePerm (((st.liftAt c).wbClear Kt d).canon Kt).S)⁻¹
            ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))).val := by
          rw [hbeyc]
          congr 2
          rw [htS, ← vac_right_facePerm_inv (st.liftAt c).S, (st.liftAt c).C.pairInvolutive]
        exact (vac_beyond_faces hut hDt hs hb).2 fB hfB (by rw [← hkbc]; exact hkB)
    -- the context of the record theorems of the vacuum step
    have hvshR : VisitShape r (e d).val (r.graph.vacPhi (e d).val) (r.vacCorner (e d).val)
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
        ((st.liftAt c).wbPsY Kt d) := by
      rw [hφc, ← hkbN]; exact hvsh
    have C := vac_ctx_of hut hDt hs hvt hφv hvshR rfl hsite
    have hdim : K.A.dim = Kt.dim := hDt.1
    have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
    have hvacb : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a :=
      fun b hb => (hbase b (Or.inl hb)).2.2
    have hFS := vacFull_formsSound C hF hK hdim PL (ops₀) hmc hbl hvacb
    have hCnt := vacFull_counts C hF hK hdim PL (ops₀) hmc hbl hvacb
    -- the state after the vacuum step
    have hMs : (wbTermOf K K.wire r (e d).val).A = some (K.wire N) := by rw [hτA, hL]; rfl
    have hout : wbVacOut Kt vac st c d (wbTermOf K K.wire r (e d).val) =
        ((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
          ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNext Kt.dim vac d ((st.liftAt c).wbRecY d).1
          ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 (wbTermOf K K.wire r (e d).val) (K.wire N)
          ((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
            ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNames (K.wire N)).1
          ((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
            ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNames (K.wire N)).2,
        (st.liftAt c).wbPsY Kt d ++ [([K.wire N],
          [((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
            ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNames (K.wire N)).1],
          [((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
            ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNames (K.wire N)).2])],
        insertLeg (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).length
          (wbVacMap Kt.dim vac (wbTermOf K K.wire r (e d).val))) := by
      unfold wbVacOut OState.wbVacStage
      rw [hMs]
    set a₁ := ((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
      ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNames (K.wire N)).1 with ha₁
    set a₂ := ((((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
      ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).vacNames (K.wire N)).2 with ha₂
    have hgr : (r.vacFull (ops₀) (e d).val).graph.count = r.graph.count := by rw [hCnt.1]
    let e' : Dt ≃ Fin (r.vacFull (ops₀) (e d).val).graph.count := e.trans (finCongr hgr.symm)
    have he' : ∀ x, (e' x).val = (e x).val := fun x => rfl
    rw [hvr, hout]
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀⟩ := hCnt
    -- the disk of the term, with the vacuum names
    obtain ⟨hB, hA, hg, -⟩ := hexp.2 _ List.mem_cons_self
    have hR' : PM.mem (((st.liftAt c).wbClear Kt d).legWord
        (itemLegs (((st.liftAt c).wbClear Kt d).deco.reading [facePerm ((st.liftAt c).wbClear Kt d).S d, d])))
        ((wbTermOf K K.wire r (e d).val).state Kt.dim vac) := by
      rw [hread, itemLegs_map_inl]
      exact nfState_mem wl.emitL wl.vacPlane hg hB hA
    have hsW := hc.withDisk hR'
    have hnames := VacNames.of_supply hsW.supply (K.wire N)
    have hW' : WBAt (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
        ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)) d := ⟨hcw.move, hcw.white, hcw.shoreL⟩
    have hwW : (⟨[facePerm ((st.liftAt c).wbClear Kt d).S d, d], (wbTermOf K K.wire r (e d).val).state Kt.dim vac⟩ :
        WRec Dt) ∈ (((st.liftAt c).wbClear Kt d).withDisk [facePerm ((st.liftAt c).wbClear Kt d).S d, d]
          ((wbTermOf K K.wire r (e d).val).state Kt.dim vac)).whites :=
      List.mem_map.mpr ⟨_, hwc, by simp⟩
    have hrsc := h.wbClear_rootSafe laws hoi (liftAt_rootSafe hu hcl spot)
    have hsimS := OState.wbVacStage_clean₃_some (letters := letters) (decs := decs) laws wl hMs hsW hW' hxc hyc fr₁
      fr₂ hwW hg hB hA hpc hrsc
    have e1 := congrArg Prod.fst hout
    refine ⟨vacNm r nm (e d).val a₁ a₂, e', ?_, he', ?_, hFS, ?_, ?_, ?_, ?_, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀⟩
    · dsimp only at e1 ⊢
      rw [← e1]
      have sp := hW'.vacSpot hsW hyc hwW hnames
      have hbc := sp.b_ne_c hsW.inv
      have huS : UInv Kt letters decs PM ((wbVacOut Kt vac st c d (wbTermOf K K.wire r (e d).val)).1.strip) := by
        rw [e1]
        obtain ⟨s', -, hs', -, hinv', -⟩ := hW'.vacNext_spec laws wl hsW hMs hxc hyc fr₁ fr₂ hwW hg hB hA hnames
        subst hs'
        exact OState.uinv_strip hinv'.inv hinv'.supply hpc
      have hpS : (wbVacOut Kt vac st c d (wbTermOf K K.wire r (e d).val)).1.strip.pieces = [.face dsc] := by
        rw [e1]; exact hpc
      have huV := UInv.of_similar hsimS (uinv_clean₃' huS hpS)
      refine DenotesE.of_similar (vacD_of_similar_uinv (vac_vacExitN_withDisk_similar
        (R' := (wbTermOf K K.wire r (e d).val).state Kt.dim vac) hc.inv hut hwc _ _ _ _ _ _ _ _ _ _ _ ?_) huV
        fun hX => ?_) hsimS.symm
      rotate_left
      · -- the denotation of the step on the canonical cleaned state
        obtain ⟨-, hgetB⟩ := vac_getD_faceIdx hnd hfB hkB
        obtain ⟨fm₂, hfo₂, -, -⟩ := Record.formOfNode_spec (hF.2 fB hfB)
        have hfo₂' : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb (e d).val)) ([], [], 0)).2.2 =
            some fm₂ := by rw [hgetB]; exact hfo₂
        have hSK := vacFull_shapeKept (ops₀) hfo' hL hfo₂'
        have hcr : ∀ x ∈ r.vacCross (e d).val, x.2.1 < r.program.length := fun x hx =>
          RTree.crossAt_lt (hs.treesBelow _ (wbTreeAt_mem_trees C.root C.roots)) hx
        have hvacL : ∀ b, K.bank false (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a :=
          fun b hb => (hbase b (Or.inr hb)).2.2
        obtain ⟨dV, bV, rf₁, rf₂, rf₃, rf₄, rf₅, rf₆, rf₇, rf₈⟩ := vac_faces_record (nm := nm) (a₁ := a₁) (a₂ := a₂)
          C hF hK hdim PL (ops₀) hmc hbl hvacb hvacL hfo' hL
        have hq := vacD_canon_mem (Kt := Kt) _ hyc
        have hrt := vacD_roots_nodup hut
        have hvq := List.inj_on_of_nodup_map hrt hvt hq hvroot
        have hkbBt : (((st.liftAt c).wbClear Kt d).canon Kt).black
            ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) = true := hkbe ▸ hkbB
        have hkn : (((st.liftAt c).wbClear Kt d).canon Kt).cname
            ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) = r.vacCorner (e d).val := hkbN
        have hleaf : r.vacCorner (e d).val ∈ v.tree.leaves := by
          rw [hvq, ← hkn]
          exact vacD_corner_leaf hut hq (by rw [← hS]; exact List.mem_cons_of_mem _ List.mem_cons_self) hkbBt
        have hLLP : (st.liftAt c).S.left ((st.liftAt c).S.left ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d))) =
            facePerm (st.liftAt c).S d := by
          show _ = (st.liftAt c).S.left ((st.liftAt c).S.right d); simp
        refine vac_denotesE he' hDt hs hSK hcr ?_ hrt ?_ ?_ hcn ?_ ?_ (fun v hv => SymPlGH.Decision.Even.Open.UInv.nodesRead_verts hX v hv)
          (SymPlGH.Decision.Even.Open.UInv.nodesRead_fringes hut) ?_
        · exact vacD_canon_verts_split _ hyc
        · rw [hS]; exact hφc.symm
        · rw [hS]; exact hkn
        · rw [hwT, ← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, ← hm.1.1, ← CTree.leaves_eq_items]
          exact hleaf
        · intro v' hv' hr'
          have := List.inj_on_of_nodup_map hrt hv' hvt (hr'.trans hvroot.symm)
          subst this
          exact ⟨hleaf, (List.nodup_flatMap.mp hut.leaves_nodup).1 _ hv'⟩
        · -- the faces
          have hb : r.graph.vacBeyond (e d).val = (e ((facePerm (((st.liftAt c).wbClear Kt d).canon Kt).S)⁻¹
              ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))).val := by
            rw [hbeyc]
            congr 2
            rw [htS, ← vac_right_facePerm_inv (st.liftAt c).S, (st.liftAt c).C.pairInvolutive]
          have hbf := vac_beyond_faces hut hDt hs hb
          have hLd : [facePerm (st.liftAt c).S d, d] ∈ (((st.liftAt c).wbClear Kt d).canon Kt).whites.map (·.ds) ++
              facePieces (((st.liftAt c).wbClear Kt d).canon Kt).pieces := by
            refine List.mem_append_left _ ?_
            rw [vacD_canon_whites_ds, ← hS]
            exact List.mem_map_of_mem (f := (·.ds)) hwc
          have hfi := C.site.fi_lt
          have hfj := C.site.fj_lt
          have gi : r.faces[r.vacFaceIdx (e d).val] = fD := by rw [← List.getD_eq_getElem _ ([], [], 0) hfi, hgetD]
          have gj : r.faces[r.vacFaceIdx (r.graph.vacKb (e d).val)] = fB := by
            rw [← List.getD_eq_getElem _ ([], [], 0) hfj, hgetB]
          refine vac_faces_denote (V := wbVacMap Kt.dim vac (formTerm K r K.wire fm)) he' hgr hut hDt hs hbc ?_ hcr ?_ ?_ ?_ ?_ ?_ (vacFull_word _ hfo' hL hfo₂') rf₁ hfi hfj
            ?_ ?_ ?_ ?_ ?_ sp.ne ?_ ?_ rf₂ ?_ rf₄ ?_ ?_ rf₅ rf₆ rf₇ ?_
          · simp only [htS, hS, hLLP]; exact fun h' => hkbφ h'.symm
          · intro κ p inv hc' w hw
            have h0 := hlocS κ p inv hc' w hw
            rw [hkbe, hvroot, hS] at h0
            simp only [htS, hS, hLLP] at h0 ⊢
            exact h0
          · exact fun _ w hw => vac_locN_all hs (vacD_fringeLegs hDt hs _) (hDt.2.1.2.1 _).symm w hw
          · simp only [htS, hS, hLLP]; exact hφc.symm
          · rw [hS]; exact hbf.1
          · rw [hS]; exact hbf.2
          · simp only [htS, hS, hLLP]; rw [gi, hlistF, hφc]; simp
          · rw [gj, hS, ← hkbc]; exact hkB
          · intro L hL hφL
            simp only [htS, hS, hLLP] at hφL ⊢
            have := vacD_region_eq hut hL hLd hφL List.mem_cons_self
            subst this
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨hkbφ, hkbd⟩
          · intro L hL
            refine not_mem_canon_reading (s := (st.liftAt c).wbClear Kt d) hc.inv sp.fresh₁ sp.fringe₁ ?_
            rw [vacD_canon_whites_ds] at hL; exact hL
          · intro L hL
            refine not_mem_canon_reading (s := (st.liftAt c).wbClear Kt d) hc.inv sp.fresh₂ sp.fringe₂ ?_
            rw [vacD_canon_whites_ds] at hL; exact hL
          · intro L hL
            refine uinv_reading_legs_nodup hX ?_
            simp only [OState.vacExitN, OState.vacExit₁, List.map_map, Function.comp_def]
            exact hL
          · intro L hp' hφL
            simp only [htS, hS, hLLP] at hφL
            refine vacD_white_not_piece hut (L := [facePerm (st.liftAt c).S d, d]) ?_ (L' := L) (by rw [hp']; simp [facePieces]) List.mem_cons_self hφL
            rw [vacD_canon_whites_ds, ← hS]
            exact List.mem_map_of_mem (f := (·.ds)) hwc
          · intro w hw hφw
            simp only [htS, hS, hLLP] at hφw
            have := vacD_region_eq hut (List.mem_append_left _ (List.mem_map_of_mem (f := (·.ds)) hw)) hLd hφw
              List.mem_cons_self
            rw [this, gi, hlegsD, ← hS]
            exact hΛ
          · intro L a hlen _
            refine (vac_diskCap_eq hdk hΛnd (by rw [hφφ]; exact fr₂) fr₁ _ (by rw [hlen, gi, hlegsD]) a).trans ?_
            rw [hτ]
          · have hl₁ : ((st.liftAt c).wbClear Kt d).ltr a₁ = flipLetter (K.wire N) := hnames.2.1
            intro o x ho hx
            refine rf₃ o x ho ?_
            have h' := hx
            rw [show (((st.liftAt c).wbClear Kt d).canon Kt).ltr a₁ = flipLetter (K.wire N) from hl₁] at h'
            exact h'
          · have hl₂ : ((st.liftAt c).wbClear Kt d).ltr a₂ = K.wire N := hnames.2.2.2
            intro x hx
            refine rf₈ x ?_
            have h' := hx
            rw [show (((st.liftAt c).wbClear Kt d).canon Kt).ltr a₂ = K.wire N from hl₂] at h'
            exact h'
      · have hLL : ((st.liftAt c).wbClear Kt d).S.left (((st.liftAt c).wbClear Kt d).S.left
            (((st.liftAt c).wbClear Kt d).S.left⁻¹ (((st.liftAt c).wbClear Kt d).S.right d))) =
            facePerm ((st.liftAt c).wbClear Kt d).S d := by
          show _ = ((st.liftAt c).wbClear Kt d).S.left (((st.liftAt c).wbClear Kt d).S.right d); simp
        refine vac_a₁_mem_disk _ _ _ _ _ _ _ _ _ hcycD (fun _ hk => ?_) hbc (by
          show ((st.liftAt c).wbClear Kt d).S.left (((st.liftAt c).wbClear Kt d).S.left _) ∈ _
          rw [hLL]; simp)
        rw [hS] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with hk | hk
        · exact hkbφ hk
        · exact hkbd hk
    · exact vacFull_stageInv C hF hK hdim PL (ops₀) (hrot₀) hmc hbl hvacb
    · dsimp only
      have hD0 : DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d)
          (((st.liftAt c).wbClear Kt d).legWord
            (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))) :=
        ⟨fD, hfD, hifD, hlistD, hlegsD, hsrcD, htgtD⟩
      have hDU := vacFull_diskUnrotated (a₁ := a₁) (a₂ := a₂) C hF hK hdim PL (ops₀) hmc hbl hvacb
        hfo' hL hD0
      convert hDU using 1
      have hst : stackFirst ((st.liftAt c).wbPsY Kt d ++ [([K.wire N], [a₁], [a₂])]) =
          stackFirst ((st.liftAt c).wbPsY Kt d) ++ [a₁] := by
        simp [stackFirst]
      rw [hst, ← List.append_assoc]
      show (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d) ++ [a₁]).map
          ((st.liftAt c).wbClear Kt d).ltr = _
      rw [List.map_append, List.map_singleton]
      congr 1
      show [((st.liftAt c).wbClear Kt d).ltr a₁] = _
      rw [show ((st.liftAt c).wbClear Kt d).ltr a₁ = flipLetter (K.wire N) from hnames.2.1]
      simp [WordNode.dualWord, flipLetter]
    · exact vacFull_stackX (ops₀) C hF hφi hshX
    · dsimp only
      rw [← hφc, hkbN]
      rw [← hφc, hkbN] at hshY
      exact vacFull_stackY (ops := ops₀) C hfo' hL hshY
    · dsimp only
      rw [← hφc, hkbN]
      exact vacFull_visitShape (ops := ops₀) C hfo' hL hφi

end SymPlGH.Paper.Section14Record
