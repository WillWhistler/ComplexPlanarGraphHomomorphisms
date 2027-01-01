module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeSome
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsMerge
public import SymPlGH.Paper.Section14RecordWiringSeriesKinds

/-!
# The bigon merged into the face beyond keeps the old occurrences (Lemma 14.39 (b))

Two faces merged by a row of rotations past several items and closings (`Record.mergeL_oldOccs`), and so the bigon
merged into the face beyond at an unshaded doubled leaf, with or without a crossing (`Record.wlpMerge_oldOccs_some`,
`Record.wlpMerge_oldOccs_none`, `Record.wlpMerge_oldOccs`): every occurrence of a letter of a node below the nodes
written past the juxtaposition after the merge has one before it (`Record.MergeRun.oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem Record.mergeL_oldOccs {s R : Record} {fB fD mF n₀ : ℕ} {φ : ℕ → ℕ} {ss : List MgStep}
    {tB tD t' : List Item} {X' : List RItem}
    (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K) (hcov : s.Covered Cat K)
    (hRp : R.program = s.program) (hRe : R.exprs = s.exprs)
    (hfB : fB < s.faces.length) (hfD : fD < s.faces.length) (hne : fB ≠ fD) (hmF : mF < R.faces.length)
    (hlB : s.exprLegs K (Record.faceContent s fB) = some ([], tB))
    (hlD : s.exprLegs K (Record.faceContent s fD) = some ([], tD))
    (hwB : itemsWord s.program tB = (Record.faceReading (s.faces.getD fB ([], [], 0))).flatMap s.itemWord)
    (hwD : itemsWord s.program tD = (Record.faceReading (s.faces.getD fD ([], [], 0))).flatMap s.itemWord)
    (hrun : MgItemsRunL Cat s (.tensor (Record.nodeTagged Cat K s (Record.faceContent s fB))
        (Record.nodeTagged Cat K s (Record.faceContent s fD))) (tB ++ tD)
      (Record.faceReading (s.faces.getD fB ([], [], 0)) ++ Record.faceReading (s.faces.getD fD ([], [], 0))) ss
      (Record.nodeTagged Cat K R (Record.faceContent R mF)) t' X')
    (hread : Record.faceReading (R.faces.getD mF ([], [], 0)) = X')
    (kept : ∀ κ, ¬ mgRunGone ss κ → Record.SideAgree s R κ)
    (hnd : ((Record.faceReading (s.faces.getD fB ([], [], 0)) ++
      Record.faceReading (s.faces.getD fD ([], [], 0))).map RItem.vacPair).Nodup)
    (hnd' : ((Record.faceReading (s.faces.getD fB ([], [], 0)) ++
      Record.faceReading (s.faces.getD fD ([], [], 0))).map fun it => (it.key, it.side)).Nodup)
    (hfc : FaceCover Cat K s)
    (n₀_le : n₀ ≤ s.program.length)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s → (κ, p') ∈ Record.crossingItems s → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s → ∃ v, (Record.crossingInvs s).lookup κ = some v)
    (hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems s → p < s.program.length)
    (hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems s → (κ, p', d) ∈ Record.readoutItems s → False)
    (closes : ∀ st ∈ ss, ∀ t, st.close = some t →
      (∀ q < s.program.length, ∀ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q)
        (Cat.flatAddr s.program st.node, Record.sideDual s st.key farSide) →
        kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t.2.1) ∧
      ∀ q < n₀, ∀ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t.2.1 →
        kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q)
          (Cat.flatAddr s.program st.node, Record.sideDual s st.key farSide))
    (keys : ((ss.filter fun st => st.close.isSome).map MgStep.key).Nodup)
    (slotKept : ∀ j κ c k : ℕ, (Record.readingSlots Cat R mF)[j]? = some (κ, c, k) → ¬ mgRunGone ss κ)
    (newLetter : ∀ q, n₀ ≤ q → q < s.program.length → ∀ c o, s.program.getD q .empty ≠ .letter c o)
    (face_lt : ∀ f < R.faces.length, φ f < s.faces.length) (face_mF : φ mF = fB)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ fD)
    (face_onto : ∀ g < s.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K s (Record.faceContent s (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat s (φ f))
    (goneNew : ∀ κ, mgRunGone ss κ →
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d, (κ, p, d) ∉ Record.readoutItems R)
    (goneRead : ∀ κ, mgRunGone ss κ → ∀ p d, (κ, p, d) ∉ Record.readoutItems s)
    (goneFace : ∀ f < s.faces.length, ∀ j κ c k : ℕ, mgRunGone ss κ →
      (Record.readingSlots Cat s f)[j]? = some (κ, c, k) → f = fB ∨ f = fD)
    (hcodes : ∀ fx fx', (fx = fB ∨ fx = fD) → (fx' = fB ∨ fx' = fD) →
      ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < s.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat s e ∧ Record.markerAux Cat K R e = Record.markerAux Cat K s e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K s q))
    (habs : ∀ q, n₀ ≤ q → q < s.program.length → ∀ f < s.faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s f))
        (Cat.flatAddr s.program q) X)
    (hW : ∀ q, n₀ ≤ q → q < s.program.length →
      ∀ w ∈ Cat.ports s.program tB ++ Cat.ports s.program tD,
        portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w = [])
    (hRn : ∀ κ p, ((κ, p) ∈ Record.crossingItems R ∨ ∃ d', (κ, p, d') ∈ Record.readoutItems R) → p < n₀)
    (hB : Backward s.program)
    (hcapU : ∀ q, n₀ ≤ q → q < s.program.length →
      ∀ (ss₁ ss₂ ss₁' ss₂' : List MgStep) (st st' : MgStep) tt tt' kd kd', ss = ss₁ ++ st :: ss₂ →
      ss = ss₁' ++ st' :: ss₂' → st.close = some tt → st'.close = some tt' →
      kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt.2.1 →
      kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt'.2.1 → ss₁ = ss₁' ∧ kd = kd')
    (hr : PlusRunInvW Cat K s) {N : ℕ} (hN : N ≤ n₀) :
    Record.OldOccs Cat K N s R := by
  have sB := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov hlB
  have sD := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov hlD
  have wB : SlotTrack s tB (Record.faceReading (s.faces.getD fB ([], [], 0))) :=
    ⟨hwB, fun it hit => Record.exprLegs_inProgram K s hwt _ _ hlB it (List.mem_append_right _ hit)⟩
  have wD : SlotTrack s tD (Record.faceReading (s.faces.getD fD ([], [], 0))) :=
    ⟨hwD, fun it hit => Record.exprLegs_inProgram K s hwt _ _ hlD it (List.mem_append_right _ hit)⟩
  have hreadS : Record.readingSlots Cat R mF = Record.itemSlots Cat s X' := by
    rw [readingSlots_eq_itemSlots, hread]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  have hkeyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed s _ (List.Nodup.sublist ((List.sublist_append_left _ _).map _) hnd) κ c
    · rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed s _ (List.Nodup.sublist ((List.sublist_append_right _ _).map _) hnd) κ c
  have htgt : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < s.program.length,
      TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fx))
        (if fx = fB then Cat.ports s.program tB else Cat.ports s.program tD) (Cat.flatAddr s.program q) := by
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ hlB
    · rw [if_neg (Ne.symm hne)]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ hlD
  have h := Record.mergeRun_of_itemsL (K := K) hRp hfB hfD hne hmF sB sD wB wD hrun rfl hreadS kept hkeyed htgt
  have ho : Record.MergeRunOccs Cat K s R fB fD mF ss n₀ (Cat.ports s.program tB) (Cat.ports s.program tD) := by
    refine ⟨n₀_le, hcu, hinv, hcl, hdisj, fun st hst t ht => ⟨hrun.gone_key st hst t ht, closes st hst t ht⟩, keys,
      ?_, hfc _ hfB tB hlB, hfc _ hfD tD hlD, slotKept, newLetter⟩
    unfold Record.facePairs
    rw [List.map_append, List.map_fst_zip (by rw [List.length_map]; exact h.lB.le),
      List.map_fst_zip (by rw [List.length_map]; exact h.lD.le), readingSlots_eq_itemSlots,
      readingSlots_eq_itemSlots, ← itemSlots_append]
    exact itemSlots_nodup s hnd'
  have hf := h.faceMerge (φ := φ) face_lt face_mF face_inj face_ne face_onto tag slots goneNew goneRead goneFace
    ho.hnd hcu hcodes
    (fun e he => marker_letterAt he (by
      rw [markers_sbmE] at he
      rcases List.mem_append.mp he with h1 | h1
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [marker_port_length htr hcov _ hy]; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [marker_port_length htr hcov _ hy]; omega))
    legs shared
  have hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q →
      (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B' := by
    intro q hq0 hqR _ ⟨p, x, hx⟩
    have hq : q < s.program.length := by rw [← hRp]; exact hqR
    have hn : 0 < Record.itemLen Cat s q := by
      have := (block_of_wOcc Cat K hqR hx).1
      rw [itemLen_of_program Cat hRp] at this; omega
    refine h.newChains ho hqR hn ?_ ?_ ?_ ?_ (hW q hq0 hq) (hcapU q hq0 hq)
    · intro f hf' hfm X hX
      rw [tag f hf' hfm, hRp] at hX
      exact habs q hq0 hq (φ f) (face_lt f hf') X hX
    · rintro κ c sd ⟨-, p', hp', hk⟩
      have hpl := hRn κ p' hp'
      have hlt : Cat.flatAddr R.program p' < Cat.flatAddr R.program q :=
        (hF R.program (by rw [hRp]; exact hB) p' (by omega) q hqR).2.2 (by omega)
      rw [portOccs_of_lt _ (p := (Cat.flatAddr R.program p', Record.sideDual R κ c)) hlt] at hk
      exact absurd hk List.not_mem_nil
    · intro X hX; exact habs q hq0 hq _ hfB X hX
    · intro X hX; exact habs q hq0 hq _ hfD X hX
  exact Record.MergeRun.oldOccs h ho hf (h.plusRunInvW ho hf hnew hr).chains hN

end SymPlGH.Paper.Section14Record

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {letters : List ℕ} {Kt : OpenKit}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ}
  {dT : Bool → ℕ → ℕ}

section Main

theorem Record.wlpMerge_oldOccs_some (htr : Cat.TransColour) (hFl : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {r R r' : Record} {d : ℕ} {k p : ℕ} {inv : Bool} {cz : ℕ} {th : RForest}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R) (hr' : r' = wlpDead r d R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (some (k, p, inv), cz, th))
    (W : Record.WrapFacts Cat K (r.wlpTrackRun ops cT dT d r'))
    (hcov' : Record.Covered Cat K r')
    (hrun : PlusRunInvW Cat K (r.wlpTrackRun ops cT dT d r'))
    {N : ℕ} (hN : N ≤ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.program.length) :
    Record.OldOccs Cat K N (r.wlpTrackRun ops cT dT d r') R := by
  obtain ⟨Ab₁, Ab₂⟩ := Record.wlpMerge_absent_all (Cat := Cat) (K := K) hCat hNew hK H hcov'
  set lk := leafEmission ops cT dT with hlk
  set Run := r.wlpTrackRun ops cT dT d r' with hRun
  set U : Option (ℕ × ℕ × Bool) := some (k, p, inv) with hUdef
  have hS := H.stage
  have hU : r.leafU d = U := leafU_eq hs
  have hFl' : LeafFaces r d (r.leafU d) := H.shape.faces
  have hF : LeafFaces r d U := hU ▸ hFl'
  obtain ⟨hRp₀, hRe₀, -, -, hRl, -, -, hcB, -, hcD⟩ := Record.wlpTrackRun_fields ops cT dT (F := r') hFl'
  have hRp : R.program = Run.program := by rw [hRp₀, hr']; rfl
  have hRe : R.exprs = Run.exprs := by rw [hRe₀, hr']; rfl
  have hwtR : R.WellTyped K := wellTyped_congr_wlp hRp hRe W.typed
  have hcovR : R.Covered Cat K := by unfold Record.Covered; rw [hRp, hRe]; exact W.covered
  have hWLR : Cat.WordsListed R.program := hWL _
  have hOWR : Cat.OldWords R.program := hOW _
  set fB := r.wlpBigonIdx d
  set fD := r.wlpBeyondIdx d
  set mF := r.wlpMergeIdx d
  have hfB : fB < Run.faces.length := by rw [hRl]; exact hF.bigon_lt
  have hfD : fD < Run.faces.length := by rw [hRl]; exact hF.beyond_lt
  have hne : fB ≠ fD := hF.bigon_ne_beyond
  obtain ⟨hmF, hbf⟩ := Record.wlpMerge_beyond_face (lk := lk) hS hR hs hF
  -- the contents and target items of the bigon and of the face beyond
  obtain ⟨tB, hlB, hwB⟩ := W.words fB hfB
  obtain ⟨tD, hlD, hwD⟩ := W.words fD hfD
  have hlegs : R.exprLegs K = Run.exprLegs K := exprLegs_congr hRp hRe
  have hnt : Record.nodeTagged Cat K R = Record.nodeTagged Cat K Run := nodeTagged_congr hRp hRe
  have hcB' : Record.faceContent Run fB = (r.wlpCE lk d).node := by
    rw [hcB, Record.wlpRunBigonNode_eq]; rfl
  have hcD' : Record.faceContent Run fD = (r.wlpCX₁ ops lk d).2.node := by
    rw [hcD, Record.wlpRunBeyondNode_eq]
  have hXB : Record.ExpAt Cat K R (r.wlpCE lk d).node (Record.nodeTagged Cat K Run (Record.faceContent Run fB)) tB := by
    rw [hcB', ← hnt]
    exact Record.expAt_of_legs hWLR hOWR hwtR hcovR (by rw [hlegs, ← hcB']; exact hlB)
  have hXD : Record.ExpAt Cat K R (r.wlpCX₁ ops lk d).2.node
      (Record.nodeTagged Cat K Run (Record.faceContent Run fD)) tD := by
    rw [hcD', ← hnt]
    exact Record.expAt_of_legs hWLR hOWR hwtR hcovR (by rw [hlegs, ← hcD']; exact hlD)
  -- bounds of the two nodes
  have hal := H.aligned
  obtain ⟨hbm, hbmap, hbnode⟩ := Record.bigonForm_mem H.sound hF
  obtain ⟨-, ⟨meA, hmeA⟩⟩ := leafAligned_wlpExt ops r d
  have hAn : (r.leafAligned ops d).2.node < (r.leafAligned ops d).1.exprs.length := by
    unfold Record.leafAligned
    cases h : (r.bigonPre d).map r.wlpItemPair with
    | nil => simp only [wlpRotStep]; exact hbnode
    | cons y l =>
      rw [(wlpRotStep_rotate ops r (r.bigonForm d) y l).1]
      exact (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops r (r.bigonForm d) y l).2).1
  have hEn := emitStep_node_lt ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2 hAn
  have hLn : (r.leafRun ops cT d).2.node < (r.leafRun ops cT d).1.exprs.length := by
    unfold Record.leafRun
    cases h : r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
        ((r.leafAligned ops d).1.program.length + 1) with
    | nil => exact hEn
    | cons y l =>
      rw [(wlpRotStep_rotate ops _ _ y l).1]
      exact (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops _ _ y l).2).1
  obtain ⟨hs₀p, hs₀e⟩ := leafEmission_s₀ ops cT dT r d
  obtain ⟨⟨mx₁, hmx₁⟩, ⟨ex₁, hex₁⟩⟩ := wlpRotStep_ext ops (r.wlpC₀ lk d) (r.wlpCρ d) ((r.wlpPre d).map r.wlpItemPair)
  have hBl : (r.wlpCE lk d).node < (r.wlpCX₁ ops lk d).1.exprs.length := by
    show (r.leafRun ops cT d).2.node < _
    unfold Record.wlpCX₁; rw [hex₁]
    show _ < (r.exprs ++ lk.exprs r d ++ ex₁).length
    rw [hs₀e]; simp; omega
  have hcρ : (r.faceWith (r.graph.leafKi d)).2.2 < r.exprs.length := by
    rcases stageInv_faceContent_lt hS (r.wlpBeyondIdx d) with h | h
    · unfold Record.faceContent at h; rwa [hF.beyond_eq] at h
    · exact absurd h (List.ne_nil_of_length_pos (by have := hF.beyond_lt; omega))
  have hDl : (r.wlpCX₁ ops lk d).2.node < (r.wlpCX₁ ops lk d).1.exprs.length := by
    unfold Record.wlpCX₁
    cases h : (r.wlpPre d).map r.wlpItemPair with
    | nil =>
      simp only [wlpRotStep]
      have : (r.wlpCρ d).node = (r.faceWith (r.graph.leafKi d)).2.2 := Record.wlpFormBeyond_node r d
      rw [this]; show _ < (r.exprs ++ _).length; simp; omega
    | cons y l =>
      rw [(wlpRotStep_rotate ops _ _ y l).1]
      exact (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops _ _ y l).2).1
  have hcr : (k, p) ∈ Record.crossingItems Run := by
    rw [Record.wlpTrackRun_crossingItems hF]; exact leafU_crossing hs
  -- the node of `U` lies in the program of `r`
  have hpr : p < r.program.length := by
    apply vac_item_node_lt hS (it := ⟨k, some false, p⟩)
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, hF.bigonItems.symm.subset (by simp [leafNear, hUdef])⟩
  obtain ⟨⟨mx₂, hmx₂⟩, -⟩ := wlpJuxtStep_ext ops (r.wlpCX₁ ops lk d).1 (r.wlpCE lk d) (r.wlpCX₁ ops lk d).2
  have hx₂p : (r.wlpCX₂ ops lk d).1.program = r.program ++ (lk.prog r d ++ mx₁ ++ mx₂) := by
    show (wlpJuxtStep ops _ _ _).1.program = _
    rw [hmx₂]; unfold Record.wlpCX₁; rw [hmx₁]; show r.program ++ lk.prog r d ++ mx₁ ++ mx₂ = _; simp
  have hpl : p < (r.wlpCX₂ ops lk d).1.program.length := by rw [hx₂p]; simp; omega
  obtain ⟨hCn', hCe', hCp', hCl'⟩ := wlpCloseStep_close (r.wlpCX₂ ops lk d).1 (r.wlpCX₂ ops lk d).2
    (itemsLetters (r.wlpC₀ lk d).program (r.leafNew lk d)) k p inv
  obtain ⟨⟨m₄, hm₄⟩, -⟩ := wlpRotStep_ext ops (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1
    (r.wlpCX₃ ops lk d U (r.leafNew lk d)).2 ((r.leafNew lk d ++ r.wlpSuf d U).map r.wlpItemPair)
  have hRprog : R.program = (r.wlpCX₂ ops lk d).1.program ++ (if inv then [] else [.dual p]) ++ m₄ := by
    rw [(wlpStep_faces hR hs).2.1, Record.wlpContent_eq]
    rw [hm₄]; congr 1
  have hword : (R.program.word (if inv then p else (r.wlpCX₂ ops lk d).1.program.length)).length =
      (Run.program.word p).length := by
    rw [← hRp]
    refine Record.wlpMerge_word (by omega) fun hi => ?_
    rw [hi] at hRprog
    simp only [Bool.false_eq_true, ite_false] at hRprog
    rw [hRprog]
    refine ⟨by simp, ?_⟩
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]; simp
  have hRunWP : Run.wlpItemPair = r.wlpItemPair := Record.wlpTrackRun_wlpItemPair r r' d
  have hpD : ∀ m, (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m →
      (r.leafAligned ops d).1.program.length + 1 < (r.leafRun ops cT d).1.program.length := by
    intro m hm
    obtain ⟨⟨mpR, hmpR⟩, -⟩ := leafRun_wlpExt ops cT r d
    rw [hmpR]
    have : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program =
        (r.leafAligned ops d).1.program ++ emitWords K (r.leafAligned ops d).1.program.length m
          ((r.leafAligned ops d).2.sideWire !(r.hubSide d)) := by
      unfold emitStep; rw [hm]; exact Record.pushExprs_program' _ _
    rw [this]; simp [emitWords] <;> omega
  have hnewlt : ∀ it ∈ r.leafNew lk d, it.node < (r.wlpC₀ lk d).program.length := by
    intro it hit
    have hC : (r.wlpC₀ lk d).program = (r.leafRun ops cT d).1.program := hs₀p
    rw [hC]
    obtain ⟨⟨mpR, hmpR⟩, -⟩ := leafRun_wlpExt_r ops cT r d
    unfold Record.leafNew at hit
    rcases List.mem_append.mp hit with h | h
    · have : it.node < r.program.length := by
        apply vac_item_node_lt hS
        rw [Record.allItems_eq]
        exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, hF.bigonItems.symm.subset (List.mem_append_left _ h)⟩
      rw [hmpR]; simp; omega
    · unfold Record.leafReadout at h
      simp only [lk, leafEmission] at h
      rcases hw : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
      · rw [hw] at h; simp [_root_.SymPlGH.Paper.Section14Record.readoutItems] at h
      · rw [hw] at h
        simp only [Option.map_some, _root_.SymPlGH.Paper.Section14Record.readoutItems, List.mem_singleton] at h
        subst h
        exact hpD m hw
  have hpos : itemsLetters (r.wlpC₀ lk d).program (r.leafNew lk d) = ((r.leafNew lk d).flatMap Run.itemWord).length := by
    obtain ⟨⟨m₀, hm₀⟩, -⟩ := wlpStepDead_wlpExt_leafRun ops cT dT H.step
    refine (flatMap_itemWord_length (s := Run) (ws := (r.wlpC₀ lk d).program) (more := m₀) ?_ _ hnewlt).symm
    rw [hRp₀, show (r.wlpC₀ lk d).program = (r.leafRun ops cT d).1.program from hs₀p]; exact hm₀
  have hsp := beyond_split (lk := lk) hS hF
  have hreadIt : ∀ it ∈ Record.faceReading (r.faceWith (r.graph.leafKi d)), it.node < r.program.length := by
    intro it hit
    apply vac_item_node_lt hS
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.beyond.1, (faceReading_mem_iff _ _).mp hit⟩
  have hx₃p : (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1.program = (r.wlpCX₂ ops lk d).1.program ++
      (if inv then [] else [.dual p]) := hCp'
  have hk₃ : (itemsString (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1.program
      ((r.leafNew lk d ++ r.wlpSuf d U).map r.wlpItemPair)).length =
        ((r.leafNew lk d ++ r.wlpSuf d U).flatMap Run.itemWord).length := by
    rw [flatMap_itemWord (r := Run), hRunWP]
    have hRun3 : Run.program = (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1.program ++ m₄ := by
      rw [← hRp, hRprog, hx₃p]
    rw [hRun3, itemsString_grow]
    intro y hy
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
    rw [hx₃p, hx₂p]
    rcases List.mem_append.mp hit with h | h
    · have := hnewlt it h
      rw [show (r.wlpC₀ lk d).program = r.program ++ lk.prog r d from rfl] at this
      simp only [Record.wlpItemPair, List.length_append] at this ⊢
      split <;> simp <;> omega
    · have := hreadIt it (by rw [hsp.1]; simp [h])
      simp only [Record.wlpItemPair, List.length_append]
      split <;> simp <;> omega
  -- the row
  obtain ⟨ss, x', t', hrow, hEx, hcl, hkeys, hshape⟩ := wlpMerge_row_some ops hRp hwtR hFl W.backward
    (wlpStep_wlpExt_content hR hs) hXB hXD hBl hDl hcr hpl hword (Record.wlpMerge_ab Run k p) hpos hk₃
    (pre := r.wlpPre d)
  -- the merged face
  have hcm : Record.faceContent R mF = (wlpContent ops lk r d U (r.leafNew lk d)).2.node := by
    unfold Record.faceContent; rw [hbf]
  have htag : Record.nodeTagged Cat K R (Record.faceContent R mF) = x' := by
    rw [hcm]; unfold Record.nodeTagged; have := hEx.1; unfold Record.plusAt at this; rw [this]; rfl
  have hread : Record.faceReading (R.faces.getD mF ([], [], 0)) = r.wlpPre d ++ (r.leafNew lk d ++ r.wlpSuf d U) := by
    rw [hbf]; show (r.leafEntries lk d U _).reverse.flatten = _; rw [hsp.2, List.append_assoc]
  have hreadB : Record.faceReading (Run.faces.getD fB ([], [], 0)) = r.leafNew lk d ++ [⟨k, some false, p⟩] := by
    rw [Record.wlpRun_bigon_reading ops cT dT hFl' hal, hU]; rfl
  have hreadD : Record.faceReading (Run.faces.getD fD ([], [], 0)) =
      ⟨k, some true, p⟩ :: (r.wlpSuf d U ++ r.wlpPre d) := by
    rw [Record.wlpRun_beyond_reading ops cT dT hS hF]; simp [leafFar, hUdef]
  have hrun' : MgItemsRunL Cat Run (.tensor (Record.nodeTagged Cat K Run (Record.faceContent Run fB))
      (Record.nodeTagged Cat K Run (Record.faceContent Run fD))) (tB ++ tD)
      (Record.faceReading (Run.faces.getD fB ([], [], 0)) ++ Record.faceReading (Run.faces.getD fD ([], [], 0))) ss
      (Record.nodeTagged Cat K R (Record.faceContent R mF)) t' (r.wlpPre d ++ (r.leafNew lk d ++ r.wlpSuf d U)) := by
    rw [hreadB, hreadD, htag]; simpa [List.append_assoc] using hrow
  have hgone : ∀ κ, mgRunGone ss κ ↔ κ = k := by
    intro κ
    constructor
    · rintro ⟨st, hst, ⟨t, ht⟩, rfl⟩
      exact (hcl st hst t ht).1
    · intro hκk
      rw [hκk]
      have : k ∈ (ss.filter fun st => st.close.isSome).map MgStep.key := by rw [hkeys]; simp
      obtain ⟨st, hst, hk⟩ := List.mem_map.mp this
      obtain ⟨hst, hc⟩ := List.mem_filter.mp hst
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨st, hst, ⟨t, ht⟩, hk⟩
  have hUk : ∀ κ, κ ∈ leafUKey U ↔ κ = k := by intro κ; simp [leafUKey, hUdef]
  have kept : ∀ κ, ¬ mgRunGone ss κ → Record.SideAgree Run R κ := fun κ hκ =>
    Record.wlpMerge_sideAgree hS hR hs hF H.shape (by rw [hr']; rfl) κ
      (fun h => hκ ((hgone κ).mpr ((hUk κ).mp h)))
  have hnd := faces_two_readings_nodup W.keyed hfB hfD hne
  have hcrRun := Record.wlpTrackRun_crossingItems (ops := ops) (cT := cT) (dT := dT) (F := r') hF
  have hinvRun := Record.wlpTrackRun_crossingInvs (ops := ops) (cT := cT) (dT := dT) (F := r') hF
  have hrdRun := Record.wlpTrackRun_readout_iff (ops := ops) (cT := cT) (dT := dT) (F := r') hF
    H.shape.trees.vertexKeys hs
  have hkn : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
  have hfreshNot : ∀ κ p₁, (κ, p₁) ∈ Record.crossingItems r → κ ≠ r.freshKey := by
    intro κ p₁ h he
    unfold Record.crossingItems at h
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
    exact freshKey_not_mem r ht (he ▸ (RTree.crossingsKN_keys_sub t).subset (List.mem_map.mpr ⟨_, hx, rfl⟩))
  have hdisj : ∀ κ p₁ p₂ d₂, (κ, p₁) ∈ Record.crossingItems Run → (κ, p₂, d₂) ∈ Record.readoutItems Run → False := by
    intro κ p₁ p₂ d₂ hc hr
    rw [hcrRun] at hc
    rcases (hrdRun _).mp hr with h | h
    · exact cross_read_disjoint hkn hc h
    · unfold Record.leafReadout at h
      rcases hro : (leafEmission ops cT dT).readout r d with _ | ⟨a, b⟩
      · rw [hro] at h; simp [readoutKND] at h
      · rw [hro] at h
        simp only [Option.map_some, readoutKND, List.mem_singleton, Prod.mk.injEq] at h
        exact hfreshNot κ p₁ hc h.1
  set n := (r.wlpCX₂ ops lk d).1.program.length with hn
  set n₀ := if inv then R.program.length else n with hn₀
  have hnR : inv = false → n < R.program.length := by
    intro hi; rw [hRprog, hi]; simp [hn]
  -- the orientation of `U`
  have hlkU : (Record.crossingInvs Run).lookup k = some inv := by
    rw [hinvRun]
    have hnd' : ((Record.crossingInvs r).map Prod.fst).Nodup := by
      exact crossingInvs_keys_nodup hkn
    refine lookup_of_mem_nodup hnd' ?_
    have hhubmem : r.vertexTreeAt (r.graph.leafR₂ d) ∈ r.trees := by
      rcases vertexTreeAt_mem_rtrees r (r.graph.leafR₂ d) with h | h
      · exact h
      · rw [h] at hs; simp [hubSplit] at hs
    refine List.mem_flatMap.mpr ⟨_, hhubmem, ?_⟩
    rcases leafHub_cases hs with ⟨k', p', inv', he, h1 | ⟨h1, -⟩⟩ | ⟨he, -⟩
    · simp only [hUdef, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨e1, e2, e3⟩ := he
      rw [h1, ← e1, ← e2, ← e3]; simp [RTree.crossingsKI, RForest.crossingsKI]
    · simp only [hUdef, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨e1, e2, e3⟩ := he
      rw [h1, ← e1, ← e2, ← e3]; simp [RTree.crossingsKI]
    · simp [hUdef] at he
  have hsd : Record.sideDual Run k farSide = inv := by
    unfold Record.sideDual farSide; rw [hlkU]; rfl
  have hBR : Backward Run.program := W.backward
  have hpn : p < n := hpl
  have hflat : ∀ {q : ℕ}, q < Run.program.length → p < q → Cat.flatAddr Run.program p < Cat.flatAddr Run.program q :=
    fun {q} hq hpq => (hFl Run.program hBR p (by omega) q hq).2.2 hpq
  have hdualn : inv = false → Run.program[n]? = some (.dual p) := by
    intro hi
    rw [← hRp, hRprog, hi]; simp only [Bool.false_eq_true, ite_false]
    rw [List.getElem?_append_left (by simp [hn]), List.getElem?_append_right hn.le]; simp [hn]
  have closes : ∀ st ∈ ss, ∀ t, st.close = some t →
      (∀ q < Run.program.length, ∀ kd, kd ∈ portOccs (Cat.plusProgram Run.program) (Cat.flatAddr Run.program q)
        (Cat.flatAddr Run.program st.node, Record.sideDual Run st.key farSide) →
        kd ∈ portOccs (Cat.plusProgram Run.program) (Cat.flatAddr Run.program q) t.2.1) ∧
      ∀ q < n₀, ∀ kd, kd ∈ portOccs (Cat.plusProgram Run.program) (Cat.flatAddr Run.program q) t.2.1 →
        kd ∈ portOccs (Cat.plusProgram Run.program) (Cat.flatAddr Run.program q)
          (Cat.flatAddr Run.program st.node, Record.sideDual Run st.key farSide) := by
    intro st hst t ht
    obtain ⟨hk, hp', ht'⟩ := hcl st hst t ht
    rw [hk, hp', hsd, ht']
    cases inv
    · simp only [Bool.false_eq_true, ite_false]
      have hnl : n < Run.program.length := by rw [← hRp]; exact hnR rfl
      refine ⟨fun q hq kd hkd => ?_, fun q hq kd hkd => ?_⟩
      · by_cases hqn : q = n
        · subst hqn
          rw [portOccs_of_lt _ (p := (Cat.flatAddr Run.program p, false)) (hflat hnl hpn)] at hkd
          exact absurd hkd List.not_mem_nil
        · exact (portOccs_dual_node hFl hBR hnl hq (Ne.symm hqn) (hdualn rfl) kd).mpr hkd
      · have hq' : q < n := by simpa [hn₀] using hq
        exact (portOccs_dual_node hFl hBR hnl (by omega) (by omega) (hdualn rfl) kd).mp hkd
    · simp only [ite_true]
      exact ⟨fun q _ kd hkd => hkd, fun q _ kd hkd => hkd⟩
  obtain ⟨m₄', hm₄', hm₄l⟩ := wlpRotStep_noLetter (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1
    (r.wlpCX₃ ops lk d U (r.leafNew lk d)).2 ((r.leafNew lk d ++ r.wlpSuf d U).map r.wlpItemPair)
  have newLetter : ∀ q, n₀ ≤ q → q < Run.program.length → ∀ c o, Run.program.getD q .empty ≠ .letter c o := by
    cases inv
    · simp only [hn₀, Bool.false_eq_true, ite_false]
      have hRp4 : Run.program = (r.wlpCX₂ ops lk d).1.program ++ [.dual p] ++ m₄' := by
        rw [← hRp, (wlpStep_faces hR hs).2.1, Record.wlpContent_eq, hm₄', hx₃p]; rfl
      rw [hRp4]
      refine NoLetterFrom.append (NoLetterFrom.append (noLetterFrom_self _) _ ?_) _ hm₄l
      simp
    · simp only [hn₀, ite_true]
      intro q hq hql; rw [← hRp] at hql; omega
  have slotKept : ∀ j κ c k' : ℕ, (Record.readingSlots Cat R mF)[j]? = some (κ, c, k') → ¬ mgRunGone ss κ := by
    intro j κ c k' hj hg
    rw [hgone] at hg
    rw [readingSlots_eq_itemSlots, hread] at hj
    obtain ⟨it, hit, hk⟩ := key_of_mem_itemSlots (List.mem_of_getElem? hj)
    exact Record.wlpMerge_reading_not_U hS hs hF (lk := lk) (by simpa [List.append_assoc] using hit) (hk.symm.trans hg)
  -- the other faces
  have hother := Record.wlpMerge_other_face (ops := ops) (cT := cT) (dT := dT) (F := r') hS hR hs hF
  have hφ : ∀ f, f ≠ mF → r.wlpMergeMap d f = r.wlpFaceMap d f := fun f hf => by
    unfold Record.wlpMergeMap; rw [if_neg hf]
  have tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K Run (Record.faceContent Run (r.wlpMergeMap d f)) := by
    intro f hf hfm
    obtain ⟨-, -, -, -, hc⟩ := hother f hf hfm
    rw [hφ f hfm, hnt, hc]
  have slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f =
      Record.readingSlots Cat Run (r.wlpMergeMap d f) := by
    intro f hf hfm
    obtain ⟨-, -, -, hrd, -⟩ := hother f hf hfm
    rw [hφ f hfm, readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, hrd]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  -- the key of `U`
  obtain ⟨gC, gR⟩ := Record.wlpMerge_U_gone (lk := lk) hS hR hs H.shape
  have goneNew : ∀ κ, mgRunGone ss κ →
      (∀ p', (κ, p') ∉ Record.crossingItems R) ∧ ∀ p' e, (κ, p', e) ∉ Record.readoutItems R := by
    intro κ hg; rw [hgone] at hg; subst hg; exact ⟨gC, gR⟩
  have goneRead : ∀ κ, mgRunGone ss κ → ∀ p' e, (κ, p', e) ∉ Record.readoutItems Run := by
    intro κ hg p' e h
    rw [hgone] at hg; subst hg
    exact hdisj κ p p' e hcr h
  have goneFace : ∀ f < Run.faces.length, ∀ j κ c k' : ℕ, mgRunGone ss κ →
      (Record.readingSlots Cat Run f)[j]? = some (κ, c, k') → f = fB ∨ f = fD := by
    intro f hf j κ c k' hg hj
    by_contra hne'
    push_neg at hne'
    rw [hgone] at hg; subst hg
    obtain ⟨-, -, -, -, -, hoth, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := r') hF
    rw [readingSlots_eq_itemSlots, hoth f hne'.1 hne'.2] at hj
    obtain ⟨it, hit, hk⟩ := key_of_mem_itemSlots (List.mem_of_getElem? hj)
    have hfl : f < r.faces.length := by rw [← hRl]; exact hf
    apply leafOther_key_not_U hS hs hF (it := it) _ (by simp [leafUKey, hUdef]; simpa using hk.symm)
    unfold Record.leafOther
    refine List.mem_flatMap.mpr ⟨r.faces.getD f ([], [], 0), ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hfl]; exact List.getElem_mem hfl
    · have h1 : ¬ r.graph.leafKi d ∈ (r.faces.getD f ([], [], 0)).1 := by
        rw [List.getD_eq_getElem _ _ hfl]; exact fun h => hne'.2 ((hF.beyond_iff hS _ hfl).mp h)
      have h2 : ¬ d ∈ (r.faces.getD f ([], [], 0)).1 := by
        rw [List.getD_eq_getElem _ _ hfl]; exact fun h => hne'.1 ((hF.bigon_iff hS _ hfl).mp h)
      simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]
      exact (faceReading_mem_iff _ _).mp hit
  obtain ⟨l1, l2, l3⟩ := Record.legs_congr_pe (Cat := Cat) (K := K) hRp hRe
  have hport : ∀ k₀ p₀ inv₀, U = some (k₀, p₀, inv₀) → ∃ p₁ ∈ R.exprs.flatMap ENode.portRoots,
      ProgReach R.program p₁ p₀ := by
    intro k₀ p₀ inv₀ he
    simp only [hUdef, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hmemC : ENode.close ((r.wlpCX₁ ops lk d).1.exprs.length + 4) (itemsLetters (r.wlpC₀ lk d).program
        (r.leafNew lk d)) (if inv then p else n) ∈ R.exprs := by
      obtain ⟨-, ⟨m₃, hm₃⟩⟩ := wlpRotStep_ext ops (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1
        (r.wlpCX₃ ops lk d U (r.leafNew lk d)).2 ((r.leafNew lk d ++ r.wlpSuf d U).map r.wlpItemPair)
      have hRex : R.exprs = (r.wlpCX₃ ops lk d U (r.leafNew lk d)).1.exprs ++ m₃ := by
        rw [(wlpStep_faces hR hs).2.2, Record.wlpContent_eq, hm₃]
      rw [hRex]
      refine List.mem_append_left _ (List.mem_of_getElem? (i := (r.wlpCX₂ ops lk d).1.exprs.length + 1) ?_)
      have hJn₀ : (r.wlpCX₂ ops lk d).2.node = (r.wlpCX₁ ops lk d).1.exprs.length + 4 :=
        (wlpJuxtStep_juxt ops (r.wlpCX₁ ops lk d).1 (r.wlpCE lk d) (r.wlpCX₁ ops lk d).2).1
      have := hCe'
      rw [hJn₀] at this
      exact this
    refine ⟨if inv then p else n, List.mem_flatMap.mpr ⟨_, hmemC, by simp [ENode.portRoots]⟩, ?_⟩
    cases inv
    · simp only [Bool.false_eq_true, ite_false]
      refine ProgReach.dual ?_ (ProgReach.refl p)
      rw [List.getD_eq_getElem?_getD, hRp, hdualn rfl]; rfl
    · exact ProgReach.refl p
  have hnn₀ : n ≤ n₀ := by
    rw [hn₀]; split
    · rw [hRprog, hn]; simp
    · exact le_refl _
  have hRlen : R.program.length = Run.program.length := by rw [hRp]
  have hr'len : r'.program.length = Run.program.length := by rw [hRp₀]
  have hRn : ∀ κ p', ((κ, p') ∈ Record.crossingItems R ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems R) → p' < n₀ := by
    obtain ⟨hcR, hrR⟩ := Record.wlpMerge_cross_read (F := r') hS hR hs hF H.shape
    have hrn : r.program.length ≤ n := by rw [hn, hx₂p]; simp
    intro κ p' h
    refine lt_of_lt_of_le ?_ hnn₀
    rcases h with h | ⟨e, h⟩
    · have h' := (hcR _).mpr (.inr h)
      rw [hcrRun] at h'
      unfold Record.crossingItems at h'
      obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h'
      exact lt_of_lt_of_le (RTree.crossKN_below t (hS.treesBelow t ht) _ hct) hrn
    · rcases (hrdRun _).mp ((hrR _).mpr h) with h' | h'
      · unfold Record.readoutItems at h'
        obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h'
        exact lt_of_lt_of_le (RTree.readKND_below t (hS.treesBelow t ht) _ hct) hrn
      · unfold Record.leafReadout at h'
        simp only [lk, leafEmission] at h'
        rcases hw : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
        · rw [hw] at h'; simp [readoutKND] at h'
        · rw [hw] at h'
          simp only [Option.map_some, readoutKND, List.mem_singleton, Prod.mk.injEq] at h'
          rw [h'.2.1]
          have h1 := hpD m hw
          have h2 : (r.leafRun ops cT d).1.program.length ≤ n := by
            rw [hn, hx₂p, ← hs₀p]; simp [hlk] <;> omega
          omega
  obtain ⟨Ayb₀, rest₀, hss, hrest⟩ := hshape
  have hfirst : ∀ ss₁ ss₂ (st : MgStep) tt, ss = ss₁ ++ st :: ss₂ → st.close = some tt → ss₁ = [] := by
    intro ss₁ ss₂ st tt he hc
    cases ss₁ with
    | nil => rfl
    | cons a ss₁' =>
      rw [hss, List.cons_append, List.cons.injEq] at he
      have : st ∈ rest₀ := by rw [he.2]; simp
      rw [hrest st this] at hc; cases hc
  have hcapU : ∀ q, n₀ ≤ q → q < Run.program.length →
      ∀ (ss₁ ss₂ ss₁' ss₂' : List MgStep) (st st' : MgStep) tt tt' kd kd', ss = ss₁ ++ st :: ss₂ →
      ss = ss₁' ++ st' :: ss₂' → st.close = some tt → st'.close = some tt' →
      kd ∈ portOccs (Cat.plusProgram Run.program) (Cat.flatAddr Run.program q) tt.2.1 →
      kd' ∈ portOccs (Cat.plusProgram Run.program) (Cat.flatAddr Run.program q) tt'.2.1 → ss₁ = ss₁' ∧ kd = kd' := by
    intro q hq hql ss₁ ss₂ ss₁' ss₂' st st' tt tt' kd kd' e1 e2 h1 h2 hk hk'
    have hs1 := hfirst _ _ _ _ e1 h1
    have hs1' := hfirst _ _ _ _ e2 h2
    refine ⟨by rw [hs1, hs1'], ?_⟩
    cases inv
    · simp only [hn₀, Bool.false_eq_true, ite_false] at hq
      have hst : st ∈ ss := by rw [e1]; simp
      have hst' : st' ∈ ss := by rw [e2]; simp
      rw [(hcl st hst tt h1).2.2] at hk
      rw [(hcl st' hst' tt' h2).2.2] at hk'
      simp only [Bool.false_eq_true, ite_false] at hk hk'
      have hcn : CloseNode Run.program n true p n := .inr ⟨rfl, le_refl n, hdualn rfl⟩
      obtain ⟨-, -, hu⟩ := bend_portOccs_fresh hFl hBR hcn (by omega) hql (by omega) hk
      exact (hu kd' hk').symm
    · simp only [hn₀, ite_true] at hq; omega
  exact Record.mergeL_oldOccs (s := Run) (R := R) (fB := fB) (fD := fD) (mF := mF) (n₀ := n₀)
    (φ := r.wlpMergeMap d) htr hFl (hWL _) (hOW _) W.typed W.covered hRp hRe hfB hfD hne hmF hlB hlD hwB hwD
    hrun' hread kept hnd hnd W.cover
    (by rw [← hRlen, hn₀]; split
        · exact le_refl _
        · rw [hRprog, hn]; simp)
    (fun κ p₁ p₂ h₁ h₂ => by rw [hcrRun] at h₁ h₂; exact crossing_node_unique hkn h₁ h₂)
    (fun κ p₁ h => crossing_inv_lookup h) W.crossLt hdisj closes (by rw [hkeys]; simp) slotKept newLetter
    (fun f hf => by rw [hRl]; exact Record.wlpMergeMap_lt hS hR hs hF f hf) (Record.wlpMergeMap_mF hS hR hs hF) (Record.wlpMergeMap_inj hS hR hs hF)
    (Record.wlpMergeMap_ne hS hR hs hF) (fun g hg => Record.wlpMergeMap_onto hS hR hs hF g (by rw [← hRl]; exact hg)) tag slots goneNew goneRead goneFace
    (fun fx fx' hfx hfx' e he e' he' hc => by
      have hl1 : fx < Run.faces.length := by rcases hfx with rfl | rfl <;> assumption
      have hl2 : fx' < Run.faces.length := by rcases hfx' with rfl | rfl <;> assumption
      exact hrun.codes fx fx' e e' he he' hl1 hl2 hc)
    (fun f _ e _ => ⟨by rw [l1], by rw [l2], by rw [l3]⟩)
    (fun q _ _ => Record.wlpMerge_shared hS hR hs hF hFl' H.shape hal (by rw [hr']; rfl) (by rw [hr']; rfl) hport q)
    (fun q hq hql f _ X => Ab₁ q (by omega) (by omega) f X)
    (fun q hq hql w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact Ab₂ q (by omega) (by omega) fB [] tB hlB w hw
      · exact Ab₂ q (by omega) (by omega) fD [] tD hlD w hw)
    hRn hBR hcapU hrun (N := N) (by omega)

theorem Record.wlpMerge_oldOccs_none (htr : Cat.TransColour) (hFl : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {r R r' : Record} {d : ℕ} {cz : ℕ} {th : RForest}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R) (hr' : r' = wlpDead r d R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (none, cz, th))
    (W : Record.WrapFacts Cat K (r.wlpTrackRun ops cT dT d r'))
    (hrun : PlusRunInvW Cat K (r.wlpTrackRun ops cT dT d r'))
    {N : ℕ} (hN : N ≤ (r.wlpTrackRun ops cT dT d r').program.length) :
    Record.OldOccs Cat K N (r.wlpTrackRun ops cT dT d r') R := by
  set lk := leafEmission ops cT dT with hlk
  set Run := r.wlpTrackRun ops cT dT d r' with hRun
  have hS := H.stage
  have hU : r.leafU d = none := leafU_eq hs
  have hFl' : LeafFaces r d (r.leafU d) := H.shape.faces
  have hF : LeafFaces r d none := hU ▸ hFl'
  obtain ⟨hRp₀, hRe₀, -, -, hRl, -, -, hcB, -, hcD⟩ := Record.wlpTrackRun_fields ops cT dT (F := r') hFl'
  have hRp : R.program = Run.program := by rw [hRp₀, hr']; rfl
  have hRe : R.exprs = Run.exprs := by rw [hRe₀, hr']; rfl
  have hwtR : R.WellTyped K := wellTyped_congr_wlp hRp hRe W.typed
  have hcovR : R.Covered Cat K := by unfold Record.Covered; rw [hRp, hRe]; exact W.covered
  have hWLR : Cat.WordsListed R.program := hWL _
  have hOWR : Cat.OldWords R.program := hOW _
  set fB := r.wlpBigonIdx d
  set fD := r.wlpBeyondIdx d
  set mF := r.wlpMergeIdx d
  have hfB : fB < Run.faces.length := by rw [hRl]; exact hF.bigon_lt
  have hfD : fD < Run.faces.length := by rw [hRl]; exact hF.beyond_lt
  have hne : fB ≠ fD := hF.bigon_ne_beyond
  obtain ⟨hmF, hbf⟩ := Record.wlpMerge_beyond_face (lk := lk) hS hR hs hF
  obtain ⟨tB, hlB, hwB⟩ := W.words fB hfB
  obtain ⟨tD, hlD, hwD⟩ := W.words fD hfD
  have hlegs : R.exprLegs K = Run.exprLegs K := exprLegs_congr hRp hRe
  have hnt : Record.nodeTagged Cat K R = Record.nodeTagged Cat K Run := nodeTagged_congr hRp hRe
  have hcB' : Record.faceContent Run fB = (r.wlpCE lk d).node := by
    rw [hcB, Record.wlpRunBigonNode_eq]; rfl
  have hcD' : Record.faceContent Run fD = (r.wlpCX₁ ops lk d).2.node := by
    rw [hcD, Record.wlpRunBeyondNode_eq]
  have hXB : Record.ExpAt Cat K R (r.wlpCE lk d).node (Record.nodeTagged Cat K Run (Record.faceContent Run fB)) tB := by
    rw [hcB', ← hnt]
    exact Record.expAt_of_legs hWLR hOWR hwtR hcovR (by rw [hlegs, ← hcB']; exact hlB)
  have hXD : Record.ExpAt Cat K R (r.wlpCX₁ ops lk d).2.node
      (Record.nodeTagged Cat K Run (Record.faceContent Run fD)) tD := by
    rw [hcD', ← hnt]
    exact Record.expAt_of_legs hWLR hOWR hwtR hcovR (by rw [hlegs, ← hcD']; exact hlD)
  have hal := H.aligned
  obtain ⟨hbm, hbmap, hbnode⟩ := Record.bigonForm_mem H.sound hF
  have hAn : (r.leafAligned ops d).2.node < (r.leafAligned ops d).1.exprs.length := by
    unfold Record.leafAligned
    cases h : (r.bigonPre d).map r.wlpItemPair with
    | nil => simp only [wlpRotStep]; exact hbnode
    | cons y l =>
      rw [(wlpRotStep_rotate ops r (r.bigonForm d) y l).1]
      exact (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops r (r.bigonForm d) y l).2).1
  have hEn := emitStep_node_lt ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2 hAn
  have hLn : (r.leafRun ops cT d).2.node < (r.leafRun ops cT d).1.exprs.length := by
    unfold Record.leafRun
    cases h : r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
        ((r.leafAligned ops d).1.program.length + 1) with
    | nil => exact hEn
    | cons y l =>
      rw [(wlpRotStep_rotate ops _ _ y l).1]
      exact (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops _ _ y l).2).1
  obtain ⟨hs₀p, hs₀e⟩ := leafEmission_s₀ ops cT dT r d
  obtain ⟨⟨mx₁, hmx₁⟩, ⟨ex₁, hex₁⟩⟩ := wlpRotStep_ext ops (r.wlpC₀ lk d) (r.wlpCρ d) ((r.wlpPre d).map r.wlpItemPair)
  have hBl : (r.wlpCE lk d).node < (r.wlpCX₁ ops lk d).1.exprs.length := by
    show (r.leafRun ops cT d).2.node < _
    unfold Record.wlpCX₁; rw [hex₁]
    show _ < (r.exprs ++ lk.exprs r d ++ ex₁).length
    rw [hs₀e]; simp; omega
  have hcρ : (r.faceWith (r.graph.leafKi d)).2.2 < r.exprs.length := by
    rcases stageInv_faceContent_lt hS (r.wlpBeyondIdx d) with h | h
    · unfold Record.faceContent at h; rwa [hF.beyond_eq] at h
    · exact absurd h (List.ne_nil_of_length_pos (by have := hF.beyond_lt; omega))
  have hDl : (r.wlpCX₁ ops lk d).2.node < (r.wlpCX₁ ops lk d).1.exprs.length := by
    unfold Record.wlpCX₁
    cases h : (r.wlpPre d).map r.wlpItemPair with
    | nil =>
      simp only [wlpRotStep]
      have : (r.wlpCρ d).node = (r.faceWith (r.graph.leafKi d)).2.2 := Record.wlpFormBeyond_node r d
      rw [this]; show _ < (r.exprs ++ _).length; simp; omega
    | cons y l =>
      rw [(wlpRotStep_rotate ops _ _ y l).1]
      exact (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops _ _ y l).2).1
  obtain ⟨⟨mx₂, hmx₂⟩, -⟩ := wlpJuxtStep_ext ops (r.wlpCX₁ ops lk d).1 (r.wlpCE lk d) (r.wlpCX₁ ops lk d).2
  have hx₂p : (r.wlpCX₂ ops lk d).1.program = r.program ++ (lk.prog r d ++ mx₁ ++ mx₂) := by
    show (wlpJuxtStep ops _ _ _).1.program = _
    rw [hmx₂]; unfold Record.wlpCX₁; rw [hmx₁]; show r.program ++ lk.prog r d ++ mx₁ ++ mx₂ = _; simp
  obtain ⟨⟨m₄, hm₄⟩, -⟩ := wlpRotStep_ext ops (r.wlpCX₂ ops lk d).1 (r.wlpCX₂ ops lk d).2
    ((r.leafNew lk d ++ r.wlpSuf d none).map r.wlpItemPair)
  have hRprog : R.program = (r.wlpCX₂ ops lk d).1.program ++ m₄ := by
    rw [(wlpStep_faces hR hs).2.1, Record.wlpContent_eq]
    exact hm₄
  have hRunWP : Run.wlpItemPair = r.wlpItemPair := Record.wlpTrackRun_wlpItemPair r r' d
  have hpD : ∀ m, (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m →
      (r.leafAligned ops d).1.program.length + 1 < (r.leafRun ops cT d).1.program.length := by
    intro m hm
    obtain ⟨⟨mpR, hmpR⟩, -⟩ := leafRun_wlpExt ops cT r d
    rw [hmpR]
    have : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program =
        (r.leafAligned ops d).1.program ++ emitWords K (r.leafAligned ops d).1.program.length m
          ((r.leafAligned ops d).2.sideWire !(r.hubSide d)) := by
      unfold emitStep; rw [hm]; exact Record.pushExprs_program' _ _
    rw [this]; simp [emitWords] <;> omega
  have hnewlt : ∀ it ∈ r.leafNew lk d, it.node < (r.wlpC₀ lk d).program.length := by
    intro it hit
    have hC : (r.wlpC₀ lk d).program = (r.leafRun ops cT d).1.program := hs₀p
    rw [hC]
    obtain ⟨⟨mpR, hmpR⟩, -⟩ := leafRun_wlpExt_r ops cT r d
    unfold Record.leafNew at hit
    rcases List.mem_append.mp hit with h | h
    · have : it.node < r.program.length := by
        apply vac_item_node_lt hS
        rw [Record.allItems_eq]
        exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, hF.bigonItems.symm.subset (List.mem_append_left _ h)⟩
      rw [hmpR]; simp; omega
    · unfold Record.leafReadout at h
      simp only [lk, leafEmission] at h
      rcases hw : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
      · rw [hw] at h; simp [_root_.SymPlGH.Paper.Section14Record.readoutItems] at h
      · rw [hw] at h
        simp only [Option.map_some, _root_.SymPlGH.Paper.Section14Record.readoutItems, List.mem_singleton] at h
        subst h
        exact hpD m hw
  have hsp := beyond_split (lk := lk) hS hF
  have hreadIt : ∀ it ∈ Record.faceReading (r.faceWith (r.graph.leafKi d)), it.node < r.program.length := by
    intro it hit
    apply vac_item_node_lt hS
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.beyond.1, (faceReading_mem_iff _ _).mp hit⟩
  have hk₃ : (itemsString (r.wlpCX₂ ops lk d).1.program
      ((r.leafNew lk d ++ r.wlpSuf d none).map r.wlpItemPair)).length =
        ((r.leafNew lk d ++ r.wlpSuf d none).flatMap Run.itemWord).length := by
    rw [flatMap_itemWord (r := Run), hRunWP]
    have hRun3 : Run.program = (r.wlpCX₂ ops lk d).1.program ++ m₄ := by
      rw [← hRp, hRprog]
    rw [hRun3, itemsString_grow]
    intro y hy
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
    rw [hx₂p]
    rcases List.mem_append.mp hit with h | h
    · have := hnewlt it h
      rw [show (r.wlpC₀ lk d).program = r.program ++ lk.prog r d from rfl] at this
      simp only [Record.wlpItemPair, List.length_append] at this ⊢
      omega
    · have := hreadIt it (by rw [hsp.1]; simp [h])
      simp only [Record.wlpItemPair, List.length_append]
      omega
  -- the row
  obtain ⟨ss, x', t', hrow, hEx, hcl⟩ := wlpMerge_row_none ops hRp hwtR
    (wlpStep_wlpExt_content hR hs) hXB hXD hBl hDl hk₃ (pre := r.wlpPre d)
  -- the merged face
  have hcm : Record.faceContent R mF = (wlpContent ops lk r d none (r.leafNew lk d)).2.node := by
    unfold Record.faceContent; rw [hbf]
  have htag : Record.nodeTagged Cat K R (Record.faceContent R mF) = x' := by
    rw [hcm]; unfold Record.nodeTagged; have := hEx.1; unfold Record.plusAt at this; rw [this]; rfl
  have hread : Record.faceReading (R.faces.getD mF ([], [], 0)) = r.wlpPre d ++ (r.leafNew lk d ++ r.wlpSuf d none) := by
    rw [hbf]; show (r.leafEntries lk d none _).reverse.flatten = _; rw [hsp.2, List.append_assoc]
  have hreadB : Record.faceReading (Run.faces.getD fB ([], [], 0)) = r.leafNew lk d := by
    rw [Record.wlpRun_bigon_reading ops cT dT hFl' hal, hU]; simp [leafNear, hlk]
  have hreadD : Record.faceReading (Run.faces.getD fD ([], [], 0)) = r.wlpSuf d none ++ r.wlpPre d := by
    rw [Record.wlpRun_beyond_reading ops cT dT hS hF]; simp [leafFar]
  have hrun' : MgItemsRunL Cat Run (.tensor (Record.nodeTagged Cat K Run (Record.faceContent Run fB))
      (Record.nodeTagged Cat K Run (Record.faceContent Run fD))) (tB ++ tD)
      (Record.faceReading (Run.faces.getD fB ([], [], 0)) ++ Record.faceReading (Run.faces.getD fD ([], [], 0))) ss
      (Record.nodeTagged Cat K R (Record.faceContent R mF)) t' (r.wlpPre d ++ (r.leafNew lk d ++ r.wlpSuf d none)) := by
    rw [hreadB, hreadD, htag]; exact hrow
  have hng : ∀ κ, ¬ mgRunGone ss κ := by
    rintro κ ⟨st, hst, ⟨t, ht⟩, -⟩
    rw [hcl st hst] at ht; cases ht
  have kept : ∀ κ, ¬ mgRunGone ss κ → Record.SideAgree Run R κ := fun κ _ =>
    Record.wlpMerge_sideAgree hS hR hs hF H.shape (by rw [hr']; rfl) κ (by simp [leafUKey])
  have hnd := faces_two_readings_nodup W.keyed hfB hfD hne
  have hcrRun := Record.wlpTrackRun_crossingItems (ops := ops) (cT := cT) (dT := dT) (F := r') hF
  have hrdRun := Record.wlpTrackRun_readout_iff (ops := ops) (cT := cT) (dT := dT) (F := r') hF
    H.shape.trees.vertexKeys hs
  have hkn : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
  have hfreshNot : ∀ κ p₁, (κ, p₁) ∈ Record.crossingItems r → κ ≠ r.freshKey := by
    intro κ p₁ h he
    unfold Record.crossingItems at h
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
    exact freshKey_not_mem r ht (he ▸ (RTree.crossingsKN_keys_sub t).subset (List.mem_map.mpr ⟨_, hx, rfl⟩))
  have hdisj : ∀ κ p₁ p₂ d₂, (κ, p₁) ∈ Record.crossingItems Run → (κ, p₂, d₂) ∈ Record.readoutItems Run → False := by
    intro κ p₁ p₂ d₂ hc hr
    rw [hcrRun] at hc
    rcases (hrdRun _).mp hr with h | h
    · exact cross_read_disjoint hkn hc h
    · unfold Record.leafReadout at h
      rcases hro : (leafEmission ops cT dT).readout r d with _ | ⟨a, b⟩
      · rw [hro] at h; simp [readoutKND] at h
      · rw [hro] at h
        simp only [Option.map_some, readoutKND, List.mem_singleton, Prod.mk.injEq] at h
        exact hfreshNot κ p₁ hc h.1
  have hBR : Backward Run.program := W.backward
  have hRlen : R.program.length = Run.program.length := by rw [hRp]
  -- the other faces
  have hother := Record.wlpMerge_other_face (ops := ops) (cT := cT) (dT := dT) (F := r') hS hR hs hF
  have hφ : ∀ f, f ≠ mF → r.wlpMergeMap d f = r.wlpFaceMap d f := fun f hf => by
    unfold Record.wlpMergeMap; rw [if_neg hf]
  have tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K Run (Record.faceContent Run (r.wlpMergeMap d f)) := by
    intro f hf hfm
    obtain ⟨-, -, -, -, hc⟩ := hother f hf hfm
    rw [hφ f hfm, hnt, hc]
  have slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f =
      Record.readingSlots Cat Run (r.wlpMergeMap d f) := by
    intro f hf hfm
    obtain ⟨-, -, -, hrd, -⟩ := hother f hf hfm
    rw [hφ f hfm, readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, hrd]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  obtain ⟨l1, l2, l3⟩ := Record.legs_congr_pe (Cat := Cat) (K := K) hRp hRe
  have hrn : r.program.length ≤ Run.program.length := by rw [← hRlen, hRprog, hx₂p]; simp
  have hRn : ∀ κ p', ((κ, p') ∈ Record.crossingItems R ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems R) →
      p' < Run.program.length := by
    obtain ⟨hcR, hrR⟩ := Record.wlpMerge_cross_read (F := r') hS hR hs hF H.shape
    intro κ p' h
    rcases h with h | ⟨e, h⟩
    · have h' := (hcR _).mpr (.inr h)
      rw [hcrRun] at h'
      unfold Record.crossingItems at h'
      obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h'
      exact lt_of_lt_of_le (RTree.crossKN_below t (hS.treesBelow t ht) _ hct) hrn
    · rcases (hrdRun _).mp ((hrR _).mpr h) with h' | h'
      · unfold Record.readoutItems at h'
        obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h'
        exact lt_of_lt_of_le (RTree.readKND_below t (hS.treesBelow t ht) _ hct) hrn
      · unfold Record.leafReadout at h'
        simp only [lk, leafEmission] at h'
        rcases hw : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
        · rw [hw] at h'; simp [readoutKND] at h'
        · rw [hw] at h'
          simp only [Option.map_some, readoutKND, List.mem_singleton, Prod.mk.injEq] at h'
          rw [h'.2.1]
          have h1 := hpD m hw
          have h2 : (r.leafRun ops cT d).1.program.length ≤ Run.program.length := by
            rw [← hRlen, hRprog, hx₂p, ← hs₀p]; simp [hlk] <;> omega
          omega
  exact Record.mergeL_oldOccs (s := Run) (R := R) (fB := fB) (fD := fD) (mF := mF) (n₀ := Run.program.length)
    (φ := r.wlpMergeMap d) htr hFl (hWL _) (hOW _) W.typed W.covered hRp hRe hfB hfD hne hmF hlB hlD hwB hwD
    hrun' hread kept hnd hnd W.cover (le_refl _)
    (fun κ p₁ p₂ h₁ h₂ => by rw [hcrRun] at h₁ h₂; exact crossing_node_unique hkn h₁ h₂)
    (fun κ p₁ h => crossing_inv_lookup h) W.crossLt hdisj
    (fun st hst t ht => by rw [hcl st hst] at ht; cases ht)
    (by rw [List.filter_eq_nil_iff.mpr (fun st hst => by simp [hcl st hst])]; simp)
    (fun _ κ _ _ _ => hng κ) (fun q hq hql => absurd hql (Nat.not_lt.mpr hq))
    (fun f hf => by rw [hRl]; exact Record.wlpMergeMap_lt hS hR hs hF f hf) (Record.wlpMergeMap_mF hS hR hs hF)
    (Record.wlpMergeMap_inj hS hR hs hF)
    (Record.wlpMergeMap_ne hS hR hs hF) (fun g hg => Record.wlpMergeMap_onto hS hR hs hF g (by rw [← hRl]; exact hg))
    tag slots (fun κ h => absurd h (hng κ)) (fun κ h => absurd h (hng κ)) (fun _ _ _ κ _ _ h => absurd h (hng κ))
    (fun fx fx' hfx hfx' e he e' he' hc => by
      have hl1 : fx < Run.faces.length := by rcases hfx with rfl | rfl <;> assumption
      have hl2 : fx' < Run.faces.length := by rcases hfx' with rfl | rfl <;> assumption
      exact hrun.codes fx fx' e e' he he' hl1 hl2 hc)
    (fun f _ e _ => ⟨by rw [l1], by rw [l2], by rw [l3]⟩)
    (fun q _ _ => Record.wlpMerge_shared hS hR hs hF hFl' H.shape hal (by rw [hr']; rfl) (by rw [hr']; rfl)
      (fun _ _ _ h => by cases h) q)
    (fun q hq hql => absurd hql (Nat.not_lt.mpr hq))
    (fun q hq hql => absurd hql (Nat.not_lt.mpr hq))
    hRn hBR (fun q hq hql => absurd hql (Nat.not_lt.mpr hq)) hrun (N := N) hN

theorem Record.wlpMerge_oldOccs (htr : Cat.TransColour) (hFl : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {r R r' : Record} {d : ℕ}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R) (hr' : r' = wlpDead r d R)
    (W : Record.WrapFacts Cat K (r.wlpTrackRun ops cT dT d r'))
    (hcov' : Record.Covered Cat K r')
    (hrun : PlusRunInvW Cat K (r.wlpTrackRun ops cT dT d r'))
    {N : ℕ} (hN₁ : N ≤ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.program.length)
    (hN₂ : N ≤ (r.wlpTrackRun ops cT dT d r').program.length) :
    Record.OldOccs Cat K N (r.wlpTrackRun ops cT dT d r') R := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts hR
  rcases U with _ | ⟨k, p, inv⟩
  · exact Record.wlpMerge_oldOccs_none htr hFl hWL hOW H hR hr' hs W hrun hN₂
  · exact Record.wlpMerge_oldOccs_some htr hFl hCat hNew hK hWL hOW H hR hr' hs W hcov' hrun hN₁

end Main

end SymPlGH.Paper.Section14Record
