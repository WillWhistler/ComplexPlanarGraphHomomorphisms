module

public import SymPlGH.Paper.Section14CompositeDiscsWBTerm
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBClearCore
public import SymPlGH.Paper.Section14RecordMoveWBClearPasses
public import SymPlGH.Paper.Section14RecordMoveWBClearClearsCanon
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreePass
public import SymPlGH.Paper.Section14RecordLiftCanonDenotes
public import SymPlGH.Paper.Section14OpenUnmarkedPlace
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpec
public import SymPlGH.Paper.Section14RecordMoveWBClearSpec
public import SymPlGH.Paper.Section14RecordMoveWBClearDiskFactsStrip

/-!
# The discs at the unshaded bigon (Theorem 14.10 on records; Section 14.10, Lemma 14.43)

Where the unshaded bigon applies on a record of the run, the clearing on records gives the record before the term
with the facts the vacuum step reads; there the items around the place of `β_N` name nodes of the program
(`vacSplit_items_of_spec`), and the vacuum step and the host visit give records with the invariants between the
stages, whose items and the node of `Q` name nodes of the program (`visitKeys_PQ_lt`). The record after the move holds,
so its program refers backwards with words on the listed letters, and so do the programs of the records between the
stages. So the clearing, the term and the normal form of the trees grow the record, and the unshaded bigon checks the
discs (`ubOp_moveSpecDisc_stages`), when the sides of the rotations are read (`RotReadSpecW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The node of `Q` names a node of the program**, in a record with the invariants between the stages. -/
theorem visitKeys_PQ_lt {K : RecordKit} {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (i : ℕ)
    (h : r.hasQ i = true) : (r.wbVisitKeys i).PQ < r.program.length := by
  have hT : (r.wbTreeAt (r.graph.F i)).NodesBelow r.program.length := by
    unfold Record.wbTreeAt
    rcases hf : r.vertexTrees.find? (fun w => decide (w.1 = r.graph.F i)) with _ | w
    · simp only [hf]; exact trivial
    · simp only [hf]
      exact hS.treesBelow w.2 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hf)))
  unfold Record.hasQ at h
  unfold Record.wbVisitKeys Record.stemQ
  generalize r.wbTreeAt (r.graph.F i) = T at hT h ⊢
  rcases T with cs | ⟨k, p, inv, c⟩ | ⟨k, j, p, dd⟩ | cn
  · rcases cs with _ | ⟨T, rest⟩
    · simp at h
    · rcases T with cs' | ⟨k, p, inv, c⟩ | ⟨k, j, p, dd⟩ | cn
      · simp at h
      · exact hT.1.1
      · simp at h
      · simp at h
  · exact hT.1
  · simp at h
  · simp at h

/-! ## The items of the face beyond at the vacuum step -/

section VacItems

open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The items around the place of `β_N` name nodes of the program**, at the record before the vacuum step, with the
hypotheses of the vacuum step on records. -/
theorem vacSplit_items_of_spec (laws : KitLaws Kt letters decs) {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    (st : OState Dt) (r : Record) (nm : Naming) (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt)
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hD : DenotesE Kt K r nm e (((st.liftAt c).wbClear Kt d).strip.clean₃ Kt)) (hs : StageInv K letters r)
    (hF : r.FormsSound K Kt)
    (hdisk : DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d)
      (((st.liftAt c).wbClear Kt d).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))))
    (hvsh : VisitShape r (e d).val (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsY Kt d)) :
    ∀ fm N, r.formOfNode (r.faces.getD (r.vacFaceIdx (e d).val) ([], [], 0)).2.2 = some fm → fm.left = some N →
      ∀ it ∈ (r.vacSplit (e d).val (K.wire N)).1 ++ (r.vacSplit (e d).val (K.wire N)).2,
        it.node < r.program.length := by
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
  have hcycD : IsCycleList (SymPlGH.Decision.Even.Open.facePerm ((st.liftAt c).wbClear Kt d).S)
      [SymPlGH.Decision.Even.Open.facePerm ((st.liftAt c).wbClear Kt d).S d, d] :=
    (hc.inv.records.whiteCycle _ (List.mem_map_of_mem hwc)).1
  have hφφ : ((st.liftAt c).wbClear Kt d).S.right (SymPlGH.Decision.Even.Open.facePerm ((st.liftAt c).wbClear Kt d).S d) =
      ((st.liftAt c).wbClear Kt d).S.left⁻¹ d := by
    have h0 := hcycD.2.2 0 (by simp)
    simp only [List.length_cons, List.length_nil, List.getElem_cons_zero] at h0
    have h0' : SymPlGH.Decision.Even.Open.facePerm ((st.liftAt c).wbClear Kt d).S (SymPlGH.Decision.Even.Open.facePerm ((st.liftAt c).wbClear Kt d).S d) = d := h0
    rw [Equiv.Perm.eq_inv_iff_eq]
    exact h0'
  have hΛnd := hdk.nodup h.phi_ne.symm
  obtain ⟨hΛ, hcap⟩ := vac_diskCapMap_id hdk hΛnd (by rw [hφφ]; exact fr₂) fr₁
  have hτA : (wbTermOf K K.wire r (e d).val).A = fm.left.map K.wire := by rw [hτ]; rfl
  rcases hL : fm.left with _ | N
  · intro fm' N' hfo'' hL'
    rw [hfo'] at hfo''
    cases hfo''
    rw [hL] at hL'
    cases hL'
  · -- the left wire `N`: the darts of the step in the dart code
    have hcodes := vac_codes (S := (((st.liftAt c).wbClear Kt d).canon Kt).S) (c := r.graph) (e := e)
      (fun x => hDt.2.1.1 x) (fun x => hDt.2.1.2.1 x) d
    obtain ⟨hφc, hkbc, hbeyc⟩ := hcodes
    -- the vertex of `φ d` in the canonical cleaned state and its record tree
    obtain ⟨v, hvt, hvroot⟩ : ∃ v ∈ (((st.liftAt c).wbClear Kt d).canon Kt).verts,
        v.root = SymPlGH.Decision.Even.Open.facePerm ((st.liftAt c).wbClear Kt d).S d :=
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
    have hφd : SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d ≠ d := h.phi_ne
    have hφi : r.graph.vacPhi (e d).val ≠ (e d).val := by
      rw [hφc]; exact fun h' => hφd (e.injective (Fin.ext h'))
    have hkbd : (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) ≠ d := fun h' => by
      have := congrArg (st.liftAt c).C.shore h'
      rw [h.shore_kb, h.shoreL] at this
      exact absurd this (by decide)
    have hkbφ : (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) ≠ SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d := by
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
      · have hb : r.graph.vacBeyond (e d).val = (e ((SymPlGH.Decision.Even.Open.facePerm (((st.liftAt c).wbClear Kt d).canon Kt).S)⁻¹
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
    obtain ⟨-, -, -, ⟨fm₂, -, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
    intro fm' N' _ _
    exact (vac_split_inputs C hF (K.wire N') hmem₂ hnode₂).1

end VacItems

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp) {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature}

/-- **A step followed by the normal form of the trees grows the record**, when the record after the normal form has
its program referring backwards with words on the listed letters. -/
theorem dGrow_normRec_of {letters : List ℕ} {r T r' : Record} (hop : normRec T = r')
    (h : Record.WordsOn letters T → Backward T.program → Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r T)
    (hon : Record.WordsOn letters r') (hB : Backward r'.program) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r r' := by
  subst hop
  have gN := dGrow_normRec (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
    (bank := fun s b => K.bank s (K.wire b)) T
  exact (h (hon.of_extends gN.ext) (backward_of_prefix_wb gN.ext.program hB)).trans gN

/-- **The unshaded bigon checks the discs** (Theorem 14.10 on records; Lemma 14.43), when the sides of the rotations of
banked forms are read, with the laws of the kit and its operations on forms. -/
theorem ubOp_moveSpecDisc_stages (vac : Letter → ℕ → ℂ) (hK : K.DetachedLocal)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hRW : RotReadSpecW Cat dimE wk m leg ops₀)
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c)
    (wl : WhiteLaws Kt decs PM K.bank vac K.gen) (hrot : ops₀.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbase : ∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a) :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg (fun s b => K.bank s (K.wire b)) .unshadedBigon
      (ubOp (Record.wbClearRec ops₀)
        (fun r₀ i => let v := Record.vacRec ops₀ r₀ i;
          (Record.visitRec ops₀ v i).mergeCloseRoot ops₀ i (v.hasQ i)) normRec) := by
  refine moveSpecDisc_of_dGrow' D ?_
  intro x r r' d hH hA hop hH'
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := id hH
  obtain ⟨hrun', -, -, -, -, -, -, -, -, _, _, _, _, _, _, _, _, hon', -, -⟩ := hH'
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  have hS := hrun.stageInv hon
  have hbk : ∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left :=
    fun fm hfm => ⟨fun b hb => (hrun.formsInBanks fm hfm).1 b hb, fun b hb => (hrun.formsInBanks fm hfm).2 b hb⟩
  -- the records between the stages of the clearing
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hde
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hP₂⟩ := wbClears_canon hK PL hmc laws hu hcl hp spot hoi hwbL hD₀ hS hfs
    hrun.normal
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi hwbL hcl
  have hpX : (st.liftAt c).pieces = [.face ds] := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hS₃, -, -, -, hfi₂, hfi₃⟩ :=
    wbPasses_next ops₀ hrot PL hmc hbank hK laws hoi hwbL hpX G₅ G₆ hD₂ hS₂ hF₂ hP₂
  have hi₂ : (e₂ x₀).val = (e x₀).val := he₂ x₀
  have hgr₂ : ((r.clearVertex (e x₀).val).clearVertex (r.graph.F (e x₀).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  rw [hi₂, hgr₂] at hS₃ hfi₃
  rw [hi₂] at hfi₂
  -- the clearing on records
  obtain ⟨nm₁, e₁, hd₁, he₁, hdisk, hshX, hshY, hvsh, -, hs₁, hfs₁, -⟩ :=
    wbClearSpec_rec (decs := decs) (PM := PM) ops₀ hK hbank st r nm e ds c x₀ laws hdimpos hrot PL hmc hbk hde hu hcl
      hS hrun.normal hfs hp spot hoi hwbL
  have he₁x : (e₁ x₀).val = (e x₀).val := he₁ x₀
  have hdisk' : DiskUnrotated K (Record.wbClearRec ops₀ r (e x₀).val) nm₁ (e₁ x₀).val ((st.liftAt c).wbPsX Kt x₀) ((st.liftAt c).wbPsY Kt x₀)
      (((st.liftAt c).wbClear Kt x₀).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt x₀) ++ stackFirst ((st.liftAt c).wbPsY Kt x₀))) := by
    rw [he₁x]; exact hdisk
  have hshX' : StackShape (Record.wbClearRec ops₀ r (e x₀).val) nm₁ (e₁ x₀).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ x₀)))
      ((st.liftAt c).wbPsX Kt x₀) := by rw [he₁x]; exact hshX
  have hshY' : StackShape (Record.wbClearRec ops₀ r (e x₀).val) nm₁ (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right x₀)))
      ((st.liftAt c).wbPsY Kt x₀) := by rw [he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)]; exact hshY
  have hvsh' : VisitShape (Record.wbClearRec ops₀ r (e x₀).val) (e₁ x₀).val
      (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right x₀)))
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ x₀)))
      ((st.liftAt c).wbPsY Kt x₀) := by
    rw [he₁x, he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)]; exact hvsh
  -- the items around the place of `β_N`
  have hY := vacSplit_items_of_spec laws st (Record.wbClearRec ops₀ r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk' hvsh'
  rw [he₁x] at hY
  -- the expansion of the disk and the vacuum step
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := wbDiskFacts_strip_clean₃ (PM := PM) laws st ds c x₀ hu hcl hp spot hoi hwbL
  have hexp := wbTermOf_disk (letters := letters) (wire := K.wire) (vac := vac) (bank := K.bank) (GenMap := K.gen)
    hd₁ hs₁ hfs₁ hbase (fun fm hfm => hs₁.formsInBanks fm hfm) (fun fm hfm => hs₁.formsGen fm hfm) hdisk' d₁ d₂ d₃
    d₄ d₅
  obtain ⟨nmV, eV, hdV, heV, hsV, hfsV, hdiskV, hshXV, hshYV, hvshV, -⟩ :=
    wbVacSpec_holds (decs := decs) (PM := PM) (vac := vac) ops₀ hrot laws wl ops₀ hrot hmc hK hbank hbase st (Record.wbClearRec ops₀ r (e x₀).val) nm₁ e₁
      ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk' hshX' hshY' hvsh' hexp
  have heVd : (eV x₀).val = (e₁ x₀).val := heV x₀
  have heVφ : (eV (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val =
      (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val := heV _
  -- the host visit
  have hW := wbVisitSpec_holds (decs := decs) (PM := PM) (vac := vac) ops₀ hrot laws wl ops₀ hrot hmc hK hbank st
    (Record.vacRec ops₀ (Record.wbClearRec ops₀ r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀
    (wbTermOf K K.wire (Record.wbClearRec ops₀ r (e x₀).val) (e₁ x₀).val) hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV)
    (by rw [heVd]; exact hshXV) (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  rw [heVd] at hW
  obtain ⟨nmW, eW, hdW, heW, hsW, -⟩ := hW
  rw [he₁x] at hsV hsW
  -- the move
  simp only [ubOp, ← hx₀, Option.some.injEq] at hop
  refine dGrow_normRec_of hop (fun hont hBt => ?_) hon' hrun'.backward
  have hBr : Banked (fun s b => K.bank s (K.wire b)) (Record.wbClearRec ops₀ r (e x₀).val) :=
    fun fm hfm => ⟨fun b hb => (hs₁.formsInBanks fm hfm).1 b hb, fun b hb => (hs₁.formsInBanks fm hfm).2 b hb⟩
  have gT := dGrow_wbTerm (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops₀ hRW
    (Record.wbClearRec ops₀ r (e x₀).val) (e x₀).val hBr hY
    (fun it hit => stage_item_node_lt hsV it hit) (fun h => visitKeys_PQ_lt hsV _ h)
    (fun it hit => stage_item_node_lt hsW it hit) hBt hont
  have gC := dGrow_wbClearRec (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops₀ hRW hS₂ hfi₂ hS₃
    hfi₃ (hont.of_extends gT.ext)
  exact gC.trans gT

end SymPlGH.Paper.Section14Composite
