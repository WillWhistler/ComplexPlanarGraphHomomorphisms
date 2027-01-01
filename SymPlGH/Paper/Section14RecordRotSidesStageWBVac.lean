module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec
public import SymPlGH.Paper.Section14RecordRotSidesMoveWB
public import SymPlGH.Paper.Section14RecordRotSidesWB

/-!
# The vacuum step keeps the sides of the maps of the rotations (proof of Theorem 14.10, `The content`)

The vacuum step (`Record.vacFull`) writes the crossing of the base vector into the trees and the program, the emitted
vector of the disk, and rotates the content of the face beyond by the items `Y₁` before the place of `β_N` and back by
the items `Y₂` after it. Those items are items of the readings of the record (`vac_split_inputs`), so the rotations
turn across nodes of the program by the lengths of their strings, and the vacuum step keeps the sides of the maps of
the rotations (`vacFull_rotSides`, `wbVacRotSpec_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem vacPushWords_rotGrow (r : Record) (ns : List (WordNode ℕ ℕ)) : r.RotGrow (r.vacPushWords ns) :=
  Record.RotGrow.plain rfl (new := []) (by simp [Record.vacPushWords]) (by simp)

theorem vacDiskStep_rotGrow (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    r.RotGrow (vacDiskStep ops uTag pA fi fm r) := by
  unfold vacDiskStep
  refine ((vacPushWords_rotGrow r _).trans (Record.pushExprs_rotGrow _ _ ?_)).trans
    (Record.RotGrow.of_eq rfl rfl)
  intro e he tR tL j k
  cases hR : fm.right with
  | none =>
    rw [hR] at he
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | some b =>
    rw [hR] at he
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vacJuxtStep_rotGrow (N pA : ℕ) (rf : Record × BVForm) : rf.1.RotGrow (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  dsimp only
  refine (((Record.pushExprs_rotGrow _ _ (by simp)).trans (vacPushWords_rotGrow _ _)).trans
    (Record.pushExprs_rotGrow _ [_] (by simp))).trans (Record.pushExprs_rotGrow _ _ ?_)
  intro e he tR tL j k
  simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp

theorem vacRotStep_rotGrow (hinv : ops.rotInv = true) (r₀ : Record) (Y : List RItem) (rf : Record × BVForm)
    (hY : ∀ it ∈ Y, it.node < r₀.program.length) (hpre : ∃ more, rf.1.program = r₀.program ++ more) :
    rf.1.RotGrow (vacRotStep ops r₀ Y rf).1 := by
  obtain ⟨m, hm⟩ := hpre
  have hYn : ∀ it ∈ Y, it.node < rf.1.program.length ∧ rf.1.program.word it.node = r₀.program.word it.node :=
    fun it hit => ⟨by rw [hm, List.length_append]; have := hY it hit; omega,
      by rw [hm]; exact WordProgram.word_append _ _ (hY it hit)⟩
  refine ⟨?_, fun h => (vacRotStep_rotSides ops hinv r₀ Y h hYn).1⟩
  have := vacRotStep_rotSides ops hinv r₀ Y (rf := rf)
  by_cases hY0 : Y = []
  · subst hY0; exact ⟨[], by simp [vacRotStep]⟩
  · rw [vacRotStep_eq ops r₀ hY0 rf]
    exact ⟨_, by rw [Record.pushExprs_program]; rfl⟩

end Steps

/-- **The vacuum step keeps the sides of the maps of the rotations**, when the items around the place of `β_N` are
items of the program. -/
theorem vacFull_rotSides {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record} {i : ℕ}
    (h : r.RotSides) (hYn : ∀ M, ∀ it ∈ (r.vacSplit i M).1 ++ (r.vacSplit i M).2, it.node < r.program.length) :
    (r.vacFull ops i).RotSides := by
  unfold Record.vacFull
  dsimp only
  split
  · exact h
  · next fm _ =>
    split
    · exact h
    · next N _ =>
      have g₁ : r.RotGrow (r.vacTrees i (K.wire N)) :=
        Record.RotGrow.plain (by rw [vacTrees_program]) (new := []) (by rw [vacTrees_exprs, List.append_nil])
          (by simp)
      have g₂ := vacDiskStep_rotGrow ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
      have g₁₂ := g₁.trans g₂
      split
      · exact g₁₂.2 h
      · next fm₂ _ =>
        unfold vacBeyondStep
        dsimp only
        set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
        have hY₁ : ∀ it ∈ (r.vacSplit i (K.wire N)).1, it.node < r.program.length :=
          fun it hit => hYn _ it (List.mem_append_left _ hit)
        have hY₂ : ∀ it ∈ (r.vacSplit i (K.wire N)).2, it.node < r.program.length :=
          fun it hit => hYn _ it (List.mem_append_right _ hit)
        have k₁ := vacRotStep_rotGrow ops hinv r (r.vacSplit i (K.wire N)).1 (r₂, fm₂) hY₁ g₁₂.1
        have k₂ := vacJuxtStep_rotGrow ops N r.program.length
          (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r₂, fm₂))
        have k₃ := vacRotStep_rotGrow ops hinv r (r.vacSplit i (K.wire N)).2
          (vacJuxtStep ops N r.program.length (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r₂, fm₂))) hY₂
          (g₁₂.trans (k₁.trans k₂)).1
        exact Record.rotSides_congr rfl rfl ((g₁₂.trans ((k₁.trans k₂).trans k₃)).2 h)

/-- **The vacuum step keeps the sides of the maps of the rotations** in the context of the vacuum step. -/
theorem vacFull_rotSides_of_ctx {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hinv : ops.rotInv = true) {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps)
    (hF : r.FormsSound K Kt) (h : r.RotSides) : (r.vacFull ops i).RotSides := by
  obtain ⟨-, -, -, ⟨fm₂, -, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  exact vacFull_rotSides ops hinv h fun M => (vac_split_inputs C hF M hmem₂ hnode₂).1

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The vacuum step on records keeps the sides of the maps of the rotations**, with operations of the kit on forms
that rotate inverses. -/
theorem wbVacRotSpec_holds
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) :
    WBVacRotSpec Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbTermOf K K.wire) (Record.vacRec ops₀) := by
  intro laws wl _ _ hmc hK hbl hbase Dt _ _ st r nm e ds c d hu hcl hp spot hoi h hD hs hF hdisk hshX hshY hvsh hexp hRS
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
  · rw [hvr, vacFull_eq_none _ hfo' hL]; exact hRS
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
    rw [hvr]
    exact vacFull_rotSides_of_ctx ops₀ hrot₀ C hF hRS

end SymPlGH.Paper.Section14Record
