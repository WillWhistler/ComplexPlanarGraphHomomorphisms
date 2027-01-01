module

public import SymPlGH.Paper.Section14RecordNodesWBMove
public import SymPlGH.Paper.Section14RecordNodesCertWBVac
public import SymPlGH.Paper.Section14RecordNodesStagesWBVac

/-!
# The vacuum step of the unshaded bigon writes every node for consecutive items (Lemma 14.39 (b))

At the bigon the vacuum step writes every node for consecutive items of the record before it or of the record of the
row after the disk and the addition (`VacNodesAt`, from `vacStage_nodeWritten`); so it does under the hypotheses of
`WBVacOcc` (`wbVacNodes_of_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

variable (Cat Kt K letters vac) in
/-- **The vacuum step at the bigon writes every node for consecutive items**, in the context of `VacOccAt`. -/
def VacNodesAt (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    Prop :=
  ∀ {r : Record} {i kb kz : ℕ} {ps : StripStack}, VacCtx K letters r i kb kz ps → r.FormsSound K Kt →
    K.DetachedLocal → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
    (∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) →
    (∀ b, K.bank false (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) →
    ∀ {fm : BVForm} {N : ℕ}, r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm →
      fm.left = some N →
    ExprsTgtShape r.exprs → r.RotSides →
    PlusInv Cat K r ∧ FaceCover Cat K r → Record.NodesConsecutive Cat K r (r.vacFull ops i)

/-- **The vacuum step writes every node for consecutive items** (`WBVacNodes`) when it does at the bigon. -/
theorem wbVacNodes_of_at
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hat : VacNodesAt Cat Kt K letters vac ops₀) :
    WBVacNodes Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbTermOf K K.wire)
      (Record.vacRec ops₀) := by
  intro _ _ _ laws wl _ _ hmc hK hbl hbase Dt _ _ st r nm e ds c d hu hcl hp spot hoi h hD hs hF hdisk hshX hshY hvsh
    hexp hts hrsR hP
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
  · rw [hvr, vacFull_eq_none _ hfo' hL]; exact Record.NodesConsecutive.of_program_eq rfl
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
    have hdim : K.A.dim = Kt.dim := hDt.1
    have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
    have hvacb : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a :=
      fun b hb => (hbase b (Or.inl hb)).2.2
    have hvacL : ∀ b, K.bank false (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a :=
      fun b hb => (hbase b (Or.inr hb)).2.2
    rw [hvr]
    exact hat C hF hK hdim PL hmc hbl hvacb hvacL hfo' hL hts hrsR hP

/-- **The vacuum step at the bigon writes every node for consecutive items**, for a catalogue whose expansion is flat
and whose bank wires spell one letter: of the record before it or of the record of the row after the addition. -/
theorem vacNodesAt_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hFC : Cat.FormsCovered K ops) (hinj : Cat.LettersApart) (hSp : Cat.LettersSpelled letters)
    (hw1 : ∀ b s, K.bank s (K.wire b) → (Cat.wl (K.wire b)).length = 1) (hFc : Cat.FlatCat) (hFR : Cat.FlatReach) :
    VacNodesAt Cat Kt K letters vac ops := by
  intro r i kb kz ps C hF hK hdim PL M hbl hvac hvacL fm N hfm hL hts hrs hP
  obtain ⟨-, -, -, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  obtain ⟨hR₃, hrow₃, hp₃⟩ := vacTrack₃_stage ops hrot hCat hNew htr hWL hOW hrc hFC hinj hSp hw1 hFc hFR C hF hK hdim
    PL M hbl hvac hfm hL hfm₂ hP.1 hP.2
  set s₃ := r.vacTrack₃ ops i N fm fm₂
  have hW := vacStage_nodeWritten ops C N fm fm₂ (Ls := r :: ([s₃] ++ [r.vacFull ops i])) (by simp) (by simp [s₃])
  have hpre : r.program <+: (r.vacFull ops i).program := by rw [← hp₃]; exact hrow₃.program_prefix
  exact ⟨hpre, [s₃], by simp only [List.mem_singleton, forall_eq]; exact ⟨hR₃, hrow₃, by rw [hp₃]⟩, hW⟩

end SymPlGH.Paper.Section14Record
