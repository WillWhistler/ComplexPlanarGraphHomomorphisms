module

public import SymPlGH.Paper.Section14RecordWiringSeriesKindsMerge
public import SymPlGH.Paper.Section14RecordWiringShadedLeafPost
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubBoxFacts

/-!
# The occurrences of the old nodes along the merge of `W` with the box of the shaded doubled leaf (Lemma 14.39 (d),
proof of Lemma 14.23)

The merge of the face `W` with the box merges two faces into one (`Record.MergeRun.faceMerge`), so every occurrence of
an old node in the merged record lies on the run of an occurrence of the same letter of the node before the merge
(`Record.MergeRun.wOcc_below`): from the record before the merge to the record after it the old nodes, those below the
program before the closings, occur only where they occurred (`Record.slMerge_oldOccs`). Away from the final digon this
holds from the record after the box to the record after the merge (`slBoxMerge_oldOccs`), and with the normal form of
the hub (`Record.slPost_oldOccs_of_run`) from the record after the box to the record after the move
(`slBoxPost_oldOccs`), the nodes below the program of the record before the move taken as old.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Merge

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "CL" => Record.slCl ops scale r d N

/-- **The merge of the face `W` with the box: the old nodes occur only where they occurred**, from the record before
the merge to the record after it, when the record after it keeps the runs of the diagram, the nodes below `n` taken as
old, `n` at most the length of the program before the closings. -/
theorem Record.slMerge_oldOccs (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N : ℕ)
    {s : Record} {fB fD : ℕ} (htr : Cat.TransColour)
    (hp : s.program = (CL).1.program) (he : s.exprs = (CL).1.exprs)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K)
    (hcov : s.Covered Cat K) (hF : Cat.FlatCat) (hB : Backward s.program)
    (hcB : Record.faceContent s fB = (r.slRf₂ ops d).2.node)
    (hcD : Record.faceContent s fD = (r.slBoxR ops scale d N).2.node)
    (hn₂ : (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length)
    (hnD : (r.slBoxR ops scale d N).2.node < (r.slBoxR ops scale d N).1.exprs.length)
    {ps : List (ℕ × ℕ)} (hps : ps.map Prod.snd = (r.slNV ops scale d N).1)
    (hnVp : ∀ x ∈ ps, x.2 < (r.slNV ops scale d N).2.length)
    (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s)
    {Sg M' Cr : List RItem} (hSg : Sg.map RItem.node = (r.slSegR d).map RItem.node)
    (hZn : ∀ x ∈ Sg ++ M' ++ Cr, x.node < (r.slRf₂ ops d).1.program.length)
    (hZk : ∀ x ∈ Sg ++ M' ++ Cr, x.key ∉ ps.map Prod.fst)
    (hi₀ : sbItemsLen (r.slRf₂ ops d).1.program (Sg ++ M' ++ Cr) = r.slI₀ ops d)
    (hcl : SbMergeCloses s (r.slStubsH d) (M' ++ Cr ++ Sg))
    (hmatch : ItemsMatch (M' ++ Cr ++ Sg) (r.slReading₀ d))
    (hits : ∀ x ∈ r.slReading₀ d, x.node < (r.slRf₂ ops d).1.program.length)
    (hstub : ∀ e ∈ r.slStubsH d, e.2.1 < (r.slRf₂ ops d).1.program.length)
    {tB tD : List Item} (htB : Record.FaceTrack K s fB (slFarIts ps ++ (Sg ++ M')) tB)
    (htD : Record.FaceTrack K s fD (Cr ++ (slNearIts ps).reverse) tD) (hne : fB ≠ fD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s → (κ, p') ∈ Record.crossingItems s → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s → ∃ v, (Record.crossingInvs s).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems s → p < s.program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems s → (κ, p', d') ∈ Record.readoutItems s → False)
    (hkeys : (ps.map Prod.fst ++ (r.slStubsH d).map Prod.fst).Nodup)
    (hinvC : ∀ x ∈ ps, (Record.crossingInvs s).lookup x.1 = some true)
    (hinvs : ∀ e ∈ r.slStubsH d, (Record.crossingInvs s).lookup e.1 = some e.2.2)
    (hnd : (((slFarIts ps ++ (Sg ++ M')) ++ (Cr ++ (slNearIts ps).reverse)).map RItem.vacPair).Nodup)
    (hfc : FaceCover Cat K s)
    (keyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < s.program.length,
      TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fx))
        (if fx = fB then Cat.ports s.program tB else Cat.ports s.program tD) (Cat.flatAddr s.program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = s.program) (hRe : R.exprs = s.exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (CL).2.1.node)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) = stubsFilter (r.slStubsH d) (M' ++ Cr ++ Sg))
    (kept : ∀ κ, κ ∉ ps.map Prod.fst → κ ∉ (r.slStubsH d).map Prod.fst → Record.SideAgree s R κ)
    (face_lt : ∀ f < R.faces.length, φ f < s.faces.length) (face_mF : φ mF = fB)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ fD)
    (face_onto : ∀ g < s.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K s (Record.faceContent s (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat s (φ f))
    (goneNew : ∀ κ, (κ ∈ ps.map Prod.fst ∨ κ ∈ (r.slStubsH d).map Prod.fst) →
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ, (κ ∈ ps.map Prod.fst ∨ κ ∈ (r.slStubsH d).map Prod.fst) →
      ∀ p d', (κ, p, d') ∉ Record.readoutItems s)
    (goneFace : ∀ f < s.faces.length, ∀ j κ c k : ℕ, (κ ∈ ps.map Prod.fst ∨ κ ∈ (r.slStubsH d).map Prod.fst) →
      (Record.readingSlots Cat s f)[j]? = some (κ, c, k) → f = fB ∨ f = fD)
    (hcodes : ∀ fx fx', (fx = fB ∨ fx = fD) → (fx' = fB ∨ fx' = fD) →
      ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < s.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat s e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K s e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K s q))
    (hR : PlusRunInvW Cat K R) {n : ℕ} (hn : n ≤ (r.slRf₄ ops scale d N).1.program.length) :
    Record.OldOccs Cat K n s R := by
  set stubs := r.slStubsH d with hstubs
  set n₀ := (r.slRf₄ ops scale d N).1.program.length with hn₀
  have hndps : (ps.map Prod.fst).Nodup := (List.nodup_append.mp hkeys).1
  obtain ⟨ssV, ssC, ssS, ssH, v, hrun, hv, hnoneV, hnoneS, hkeysC, hkeysH, hinfoC, hinfoH, hpairH,
    ⟨mD, hmD, hdD⟩, hlenW, hlenV⟩ := Record.slMerge_row ops scale r d N hp he hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD
      htB.legs htD.legs hps hnVp hndps hcr hSg hZn hZk hi₀ hcl hmatch hits hstub
  have hsomeC : ∀ st ∈ ssC, ∃ t, st.close = some t := fun st hst => by
    obtain ⟨-, -, -, -, tt, h, -⟩ := hinfoC st hst; exact ⟨tt, h⟩
  have hsomeH : ∀ st ∈ ssH, ∃ t, st.close = some t := fun st hst => by
    obtain ⟨-, -, -, -, tt, h, -⟩ := hinfoH st hst; exact ⟨tt, h⟩
  have hgone : ∀ κ, mgRunGone (ssV ++ ssC ++ ssS ++ ssH) κ ↔
      (κ ∈ ps.map Prod.fst ∨ κ ∈ stubs.map Prod.fst) := fun κ => by
    simp only [mgRunGone_append, mgRunGone_some hsomeC, mgRunGone_some hsomeH, hkeysC, hkeysH]
    have h1 := mgRunGone_none hnoneV κ
    have h2 := mgRunGone_none hnoneS κ
    tauto
  have hfilt : (ssV ++ ssC ++ ssS ++ ssH).filter (fun s => s.close.isSome) = ssC ++ ssH := by
    simp only [List.filter_append, filter_isSome_none hnoneV, filter_isSome_none hnoneS, filter_isSome_some hsomeC,
      filter_isSome_some hsomeH, List.nil_append, List.append_nil]
  -- the contents of the two faces
  have sB := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov htB.legs
  have sD := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov htD.legs
  have wB : SlotTrack s tB (Record.faceReading (s.faces.getD fB ([], [], 0))) :=
    ⟨by rw [htB.reading]; exact htB.words, fun it hit =>
      Record.exprLegs_inProgram K s hwt _ _ htB.legs it (List.mem_append_right _ hit)⟩
  have wD : SlotTrack s tD (Record.faceReading (s.faces.getD fD ([], [], 0))) :=
    ⟨by rw [htD.reading]; exact htD.words, fun it hit =>
      Record.exprLegs_inProgram K s hwt _ _ htD.legs it (List.mem_append_right _ hit)⟩
  have hrun' : MgItemsRun Cat s (.tensor (Record.nodeTagged Cat K s (Record.faceContent s fB))
      (Record.nodeTagged Cat K s (Record.faceContent s fD))) (tB ++ tD)
      (Record.faceReading (s.faces.getD fB ([], [], 0)) ++ Record.faceReading (s.faces.getD fD ([], [], 0)))
      (ssV ++ ssC ++ ssS ++ ssH) (Record.nodeTagged Cat K s (CL).2.1.node) v (stubsFilter stubs (M' ++ Cr ++ Sg)) := by
    rw [htB.reading, htD.reading]; exact hrun
  have htag : Record.nodeTagged Cat K R (Record.faceContent R mF) = Record.nodeTagged Cat K s (CL).2.1.node := by
    rw [hRc, nodeTagged_congr (Cat := Cat) (K := K) hRp hRe]
  have hread : Record.readingSlots Cat R mF = Record.itemSlots Cat s (stubsFilter stubs (M' ++ Cr ++ Sg)) := by
    rw [readingSlots_eq_itemSlots, hRread]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  have h := Record.mergeRun_of_items (K := K) hRp htB.fi_lt htD.fi_lt hne hmF sB sD wB wD hrun' htag hread
    (fun κ hκ => kept κ (fun hm => hκ ((hgone κ).mpr (.inl hm))) (fun hm => hκ ((hgone κ).mpr (.inr hm))))
    keyed tgtCov
  -- the occurrences
  have hsp : s.program = (r.slRf₄ ops scale d N).1.program ++ mD := hmD
  have hdual : ∀ e ∈ stubs, ∀ p₀ q, s.program[p₀]? = some (.dual e.2.1) → q < s.program.length → q ≠ p₀ →
      ∀ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program p₀, true) ↔
        kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program e.2.1, false) :=
    fun e he p₀ q hp' hq hqp kd =>
      portOccs_dual_node hF hB (List.getElem?_eq_some_iff.mp hp').1 hq (Ne.symm hqp) hp' kd
  have hcrs := hrun.gone_key
  have ho : Record.MergeRunOccs Cat K s R fB fD mF (ssV ++ ssC ++ ssS ++ ssH) n₀ (Cat.ports s.program tB)
      (Cat.ports s.program tD) := by
    refine ⟨by rw [hsp, List.length_append]; omega, hcu, hinv, hcrl, hdisj, fun st hst t ht => ?_, ?_, ?_,
      hfc _ htB.fi_lt tB htB.legs, hfc _ htD.fi_lt tD htD.legs, ?_, ?_⟩
    · -- the closings
      have hcr' := hcrs st hst t ht
      simp only [List.mem_append] at hst
      rcases hst with ((h1 | h2) | h3) | h4
      · rw [hnoneV st h1] at ht; cases ht
      · -- a closing of the block, against its node
        obtain ⟨e, he', hk, hnd', tt, htt, hy, hel⟩ := hinfoC st h2
        rw [ht] at htt; cases htt
        have hsd : Record.sideDual s st.key farSide = true := by
          unfold Record.sideDual; rw [hk, hinvC e he']; rfl
        refine ⟨hcr', fun q hq kd hkd => ?_, fun q hq kd hkd => ?_⟩
        · rw [hy]; rw [hsd, hnd'] at hkd; exact hkd
        · rw [hy] at hkd; rw [hsd, hnd']; exact hkd
      · rw [hnoneS st h3] at ht; cases ht
      · obtain ⟨e, he', hk, hnd', tt, htt, p₀, hy, hp₀, hcase⟩ := hinfoH st h4
        rw [ht] at htt; cases htt
        have hsd : Record.sideDual s st.key farSide = e.2.2 := by
          unfold Record.sideDual; rw [hk, hinvs e he']; rfl
        refine ⟨hcr', fun q hq kd hkd => ?_, fun q hq kd hkd => ?_⟩
        · rw [hy]
          rw [hsd, hnd'] at hkd
          rcases hcase with ⟨rfl, hinvt⟩ | ⟨hinvf, hpd, hle⟩
          · rw [hinvt] at hkd; exact hkd
          · rw [hinvf] at hkd
            by_cases hqp : q = p₀
            · subst hqp
              have hlt : e.2.1 < q := by
                have := hB q hp₀; rw [List.getElem?_eq_getElem hp₀] at hpd
                rw [Option.some.inj hpd] at this; exact this
              have hlt' : Cat.flatAddr s.program e.2.1 < Cat.flatAddr s.program q :=
                (hF s.program hB e.2.1 (by omega) q hp₀).2.2 hlt
              rw [portOccs_of_lt _ (p := (Cat.flatAddr s.program e.2.1, false)) hlt'] at hkd
              exact absurd hkd List.not_mem_nil
            · exact (hdual e he' p₀ q hpd hq hqp kd).mpr hkd
        · rw [hy] at hkd
          rw [hsd, hnd']
          rcases hcase with ⟨rfl, hinvt⟩ | ⟨hinvf, hpd, hle⟩
          · rw [hinvt]; exact hkd
          · rw [hinvf]
            exact (hdual e he' p₀ q hpd (by rw [hsp, List.length_append]; omega) (by omega) kd).mp hkd
    · -- the closed keys are distinct
      rw [hfilt, List.map_append, hkeysC, hkeysH]; exact hkeys
    · -- the letters of the two readings are distinct
      unfold Record.facePairs
      rw [List.map_append, List.map_fst_zip (by rw [List.length_map]; exact h.lB.le),
        List.map_fst_zip (by rw [List.length_map]; exact h.lD.le), readingSlots_eq_itemSlots,
        readingSlots_eq_itemSlots, htB.reading, htD.reading, ← itemSlots_append]
      exact itemSlots_nodup s hnd
    · -- the merged reading keeps no closed key
      intro j κ c k hj hg
      rw [hread] at hj
      obtain ⟨it, hit, hk⟩ := key_of_mem_itemSlots (List.mem_of_getElem? hj)
      rw [stubsFilter_eq] at hit
      have hf := List.mem_filter.mp hit
      simp only [decide_eq_true_eq] at hf
      have hk' : it.key = κ := hk.symm
      rcases (hgone κ).mp hg with hm | hm
      · exact hZk it (by have := hf.1; simp only [List.mem_append] at this ⊢; tauto) (by rw [hk']; exact hm)
      · exact hf.2 (by rw [hk']; exact hm)
    · -- the nodes written by the closings are duals, no letters
      intro q hq0 hq c o hlet
      have hlt : q - n₀ < mD.length := by
        rw [hsp, List.length_append] at hq; omega
      obtain ⟨a, ha⟩ := hdD _ (List.getElem_mem hlt)
      rw [List.getD_eq_getElem?_getD, hsp, List.getElem?_append_right hq0, List.getElem?_eq_getElem hlt, ha] at hlet
      cases hlet
  have hf := h.faceMerge (φ := φ) face_lt face_mF face_inj face_ne face_onto tag slots
    (fun κ hg => goneNew κ ((hgone κ).mp hg)) (fun κ hg => goneRead κ ((hgone κ).mp hg))
    (fun f hf j κ c k hg hs => goneFace f hf j κ c k ((hgone κ).mp hg) hs) ho.hnd hcu hcodes
    (fun e he => marker_letterAt he (by
      rw [markers_sbmE] at he
      rcases List.mem_append.mp he with h1 | h1
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [marker_port_length htr hcov _ hy]; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [marker_port_length htr hcov _ hy]; omega))
    legs shared
  intro q hq p x hx
  obtain ⟨y, hy, -⟩ := h.wOcc_below ho hf hR.chains (lt_of_lt_of_le hq hn) hx
  exact ⟨y, hy⟩

end Merge

section Stage

variable {k : ℕ} {P : Presentation k k} {R : ResiduePalette P} {D : FramedProductData P R}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **The box and the merge away from the final digon: the old nodes occur only where they occurred**, from the
record after the box (`Record.slBoxRec`) to the record after the merge (`Record.slPostMerge`), the nodes below `n`
taken as old, `n` at most the length of the program of the record before the move. -/
theorem slBoxMerge_oldOccs (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedMergeFactsNonfinal D Cat K Kt letters decs PM ops test scale) :
    ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
      shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
      r.graph.slFinal d = false →
      test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      PlusRunInvW Cat K (r.slPreBox ops r' d) → ∀ n ≤ r.program.length,
        Record.OldOccs Cat K n (r.slBoxRec ops scale r' d N) (r.slPostMerge d ops scale N) := by
  intro x r r' d N hH ha hPG hRS hNS hFCG hop hH' hcov' hfin hN hpre n hn
  have hbox := hBox x r r' d N hH ha (fun h => absurd h (by rw [hfin]; decide)) hPG hRS hNS hFCG hop hH' hcov' hN hpre
  have Fa := hFacts hCat hNew hK htr hF hWL hOW x r r' d N hH ha hPG hRS hFCG hop hH' hcov' hfin hN
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h := slShape_of_denotes hde hu hI ha
  have hcnt := sl_hub_counts hde hu ha
  have hFS := slFaceShape_of_denotes hde hu hI ha hfin
  have hU := sl_sbE_gone hde hu ha
  obtain ⟨N', hN', hprog, hexprs, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hfin
  rw [hN] at hN'
  cases hN'
  set SB := r.slBoxRec ops scale r' d N with hSB
  set PS := r.slBoxPs ops scale r' d N with hPS
  set RM := r.slPostMerge d ops scale N with hRM
  have hW := hFS.W_lt
  have hlenS : SB.faces.length = r.faces.length + 1 := Record.slBoxRec_faces_length ops scale r r' d N
  have hlenR : RM.faces.length = r.faces.length := Record.slPostMerge_faces_length ops scale N
  have hp : SB.program = (r.slCl ops scale d N).1.program := hprog
  have he : SB.exprs = (r.slCl ops scale d N).1.exprs := hexprs
  have hRp : RM.program = SB.program := hp.symm
  have hRe : RM.exprs = SB.exprs := he.symm
  have hread := Record.slBox_reading hI h hFS
  obtain ⟨tB, htB⟩ := Fa.trackW
  obtain ⟨tD, htD⟩ := Fa.trackD
  have hne : Section14Record.faceOf r (r.graph.L d) ≠ r.faces.length := by omega
  have hWl : Section14Record.faceOf r (r.graph.L d) < SB.faces.length := by rw [hlenS]; omega
  have hDl : r.faces.length < SB.faces.length := by rw [hlenS]; omega
  -- the fresh crossings after the box
  have hcr : ∀ x ∈ PS, (x.1, x.2) ∈ Record.crossingItems SB := fun x hx =>
    (Record.mem_crossingItems_iff_sb _ _ _).mpr ⟨true, (Record.slBoxRec_crossT ops scale r' N _).mpr
      (.inr (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, x.2, true)) hx))⟩
  have hA0 : ∀ κ ∈ PS.map Prod.fst,
      (((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI).lookup κ = none := by
    intro κ hκ
    refine lookup_none_of_keys fun v hv => Fa.fresh κ hκ ?_
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hv
    exact List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, crossingsKI_key_sl hm⟩
  have hinvC : ∀ x ∈ PS, (Record.crossingInvs SB).lookup x.1 = some true := by
    intro x hx
    rw [slBoxRec_invs, lookup_append_sl, hA0 x.1 (List.mem_map_of_mem hx)]
    simp only
    rw [lookup_append_sl, lookup_all_true_sl (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; rfl)
      (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) hx)]
  have hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems SB → ∃ v, (Record.crossingInvs SB).lookup κ = some v :=
    fun κ p hc => Record.lookup_of_crossing _ hc
  -- the readings of the two faces
  have hrW : Record.faceReading (SB.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      slFarIts PS ++ (r.slBoxSg d ++ r.slBoxM d) := Record.slBoxRec_reading_W ops scale r r' d N hW
  have hrD : Record.faceReading (SB.faces.getD r.faces.length ([], [], 0)) =
      r.slBoxCr d ++ (slNearIts PS).reverse := Record.slBoxRec_reading_box ops scale r r' d N
  have hnd : (((slFarIts PS ++ (r.slBoxSg d ++ r.slBoxM d)) ++ (r.slBoxCr d ++ (slNearIts PS).reverse)).map
      RItem.vacPair).Nodup := by
    exact Record.slBox_nd ops scale r r' d N hW Fa.preKeyed
  have keyed : ∀ fx, (fx = Section14Record.faceOf r (r.graph.L d) ∨ fx = r.faces.length) → ∀ κ c : ℕ,
      ∃ b : ℕ, ∀ j k : ℕ, (Record.readingSlots Cat SB fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots, htB.reading]; exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [readingSlots_eq_itemSlots, htD.reading]; exact itemSlots_keyed_nd _ _ htD.keyed κ c
  have tgtCov : ∀ fx, (fx = Section14Record.faceOf r (r.graph.L d) ∨ fx = r.faces.length) →
      ∀ q < SB.program.length,
      TgtCover Cat SB.program (Record.nodeTagged Cat K SB (Record.faceContent SB fx))
        (if fx = Section14Record.faceOf r (r.graph.L d) then Cat.ports SB.program tB else Cat.ports SB.program tD)
        (Cat.flatAddr SB.program q) := by
    rintro fx (rfl | rfl) q hq
    · simp only [↓reduceIte]
      exact Record.tgtCover_nodeTagged Cat K Fa.wordsListed Fa.oldWords Fa.typed Fa.covered hq _ htB.legs
    · simp only [Ne.symm hne, ↓reduceIte]
      exact Record.tgtCover_nodeTagged Cat K Fa.wordsListed Fa.oldWords Fa.typed Fa.covered hq _ htD.legs
  have hcodes : ∀ fx fx', (fx = Section14Record.faceOf r (r.graph.L d) ∨ fx = r.faces.length) →
      (fx' = Section14Record.faceOf r (r.graph.L d) ∨ fx' = r.faces.length) →
      ∀ e ∈ markers (Record.nodeTagged Cat K SB (Record.faceContent SB fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K SB (Record.faceContent SB fx')), e.2.1 = e'.2.1 →
        fx = fx' ∧ e = e' := by
    intro fx fx' hfx hfx' e₁ he₁ e₂ he₂ hc
    have lt : ∀ g, (g = Section14Record.faceOf r (r.graph.L d) ∨ g = r.faces.length) → g < SB.faces.length := by
      rintro g (rfl | rfl)
      · exact hWl
      · exact hDl
    exact hbox.codes fx fx' e₁ e₂ he₁ he₂ (lt fx hfx) (lt fx' hfx') hc
  have hcB : Record.faceContent SB (Section14Record.faceOf r (r.graph.L d)) = (r.slRf₂ ops d).2.node :=
    Record.slBoxRec_content_W ops scale r r' d N hW
  have hcD : Record.faceContent SB r.faces.length = (r.slBoxR ops scale d N).2.node :=
    Record.slBoxRec_content_box ops scale r r' d N
  have hSg : (r.slBoxSg d).map RItem.node = (r.slSegR d).map RItem.node := by
    unfold Record.slBoxSg
    rw [List.map_map]
    refine List.map_congr_left fun it _ => ?_
    show (relabel _ _ it).node = it.node
    unfold relabel; split <;> rfl
  have hmatch : ItemsMatch (r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d) (r.slReading₀ d) := by
    rw [← hread]; exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩
  have hits : ∀ x ∈ r.slReading₀ d, x.node < (r.slRf₂ ops d).1.program.length := by
    intro x hx
    rw [← hread] at hx
    refine Fa.zn x ?_
    simp only [List.mem_append] at hx ⊢
    rcases hx with (h' | h') | h'
    · exact .inl (.inr h')
    · exact .inr h'
    · exact .inl (.inl h')
  have hstub : ∀ e ∈ r.slStubsH d, e.2.1 < (r.slRf₂ ops d).1.program.length := by
    intro e he
    obtain ⟨m, hm⟩ := Record.slRf₂_prog_ex ops r d
    have := Record.sl_stubsH_lt hI d e he
    rw [hm, List.length_append]; omega
  have hRc : Record.faceContent RM (Section14Record.faceOf r (r.graph.L d)) = (r.slCl ops scale d N).2.1.node := by
    unfold Record.faceContent
    rw [Record.slPostMerge_getD_W ops scale N hW]; rfl
  have hRread : Record.faceReading (RM.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      stubsFilter (r.slStubsH d) (r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d) := by
    rw [Record.slPostMerge_getD_W ops scale N hW, hread]; exact faceReading_single _ _ _
  have hRM : PlusRunInvW Cat K RM :=
    slBoxMergeStage_of hCat hNew hK htr hF hWL hOW hBox hFacts x r r' d N hH ha hPG hRS hNS hFCG hop hH' hcov' hfin hN
      hpre
  have hn' : n ≤ (r.slRf₄ ops scale d N).1.program.length := by
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    obtain ⟨m₃, hm₃⟩ := Record.slRf₃_prog ops scale r d N
    obtain ⟨m₄, hm₄⟩ := (slRotItems_extends ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)).program
    show n ≤ (slRotItems ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)).1.program.length
    rw [hm₄, hm₃, hm₀]
    simp only [List.length_append]
    omega
  refine Record.slMerge_oldOccs (fB := Section14Record.faceOf r (r.graph.L d)) (fD := r.faces.length)
    (R := RM) (mF := Section14Record.faceOf r (r.graph.L d)) (φ := id) (Sg := r.slBoxSg d) (M' := r.slBoxM d)
    (Cr := r.slBoxCr d) ops scale r d N htr hp he (Fa.wordsListed) (Fa.oldWords) Fa.typed Fa.covered hF
    Fa.backward hcB hcD Fa.n₂ Fa.nD (Record.slBoxPs_snd ops scale r r' d N) Fa.nVp hcr hSg Fa.zn Fa.zk Fa.i₀
    Fa.closes hmatch hits hstub htB htD hne Fa.cu hinv Fa.crl Fa.disj
    (Record.slBoxMerge_keys ops scale r' N hI h hU hfin hcnt Fa.fresh) hinvC
    (Record.slBoxMerge_stubInvs ops scale r' N hI h hU hfin hcnt Fa.fresh) hnd Fa.cover keyed tgtCov hRp hRe
    (by rw [hlenR]; exact hW) hRc hRread (Record.slBoxMerge_kept ops scale r' N hI h hU hfin hcnt hRp)
    (fun f hf => by rw [hlenR] at hf; show f < SB.faces.length; omega) rfl (fun f _ f' _ h' => h')
    (fun f hf => by rw [hlenR] at hf; show f ≠ r.faces.length; omega)
    (fun g hg hgD => ⟨g, by rw [hlenR]; rw [hlenS] at hg; omega, rfl⟩)
    (Record.slBoxMerge_tag ops scale r' N hRp hRe)
    (Record.slBoxMerge_slots ops scale r' N hI h hRp)
    (Record.slBoxMerge_goneNew ops scale r' N hI h hU hfin hcnt Fa.fresh)
    (Record.slBoxMerge_goneRead ops scale r' N hI h hU hfin hcnt Fa.fresh)
    (Record.slBoxMerge_goneFace ops scale r' N hI h hcnt hW Fa.preKeyed Fa.closes) hcodes
    (fun f _ e _ => ⟨congrFun (markerLeaf_congr_sw (Cat := Cat) hRp hRe) e,
      congrFun (markerAux_congr_sw (Cat := Cat) (K := K) hRp hRe) e,
      by rw [runStarts_congr_sw (Cat := Cat) (K := K) hRp hRe]⟩)
    (fun q _ _ => Record.slBoxMerge_shared ops scale r' N hI h hU hfin hcnt hFS Fa.fresh hRp hRe Fa.closes Fa.cu
      Fa.roots Fa.stubRoots q)
    hRM hn'

set_option maxHeartbeats 1000000 in
/-- **The box, the merge and the normal form of the hub away from the final digon: the old nodes occur only where
they occurred**, from the record after the box (`Record.slBoxRec`) to the record after the move, the nodes below `n`
taken as old, `n` at most the length of the program of the record before the move. -/
theorem slBoxPost_oldOccs (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedMergeFactsNonfinal D Cat K Kt letters decs PM ops test scale)
    (hSteps : SLPostSteps D Cat K Kt letters decs PM ops test scale) :
    ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
      shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
      r.graph.slFinal d = false →
      test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      PlusRunInvW Cat K (r.slPreBox ops r' d) → ∀ n ≤ r.program.length,
        Record.OldOccs Cat K n (r.slBoxRec ops scale r' d N) r' := by
  intro x r r' d N hH ha hPG hRS hNS hFCG hop hH' hcov' hfin hN hpre n hn
  have hM := slBoxMerge_oldOccs hCat hNew hK htr hF hWL hOW hBox hFacts x r r' d N hH ha hPG hRS hNS hFCG hop hH'
    hcov' hfin hN hpre n hn
  obtain ⟨hstepO, hstepM, hab, hpc⟩ :=
    hSteps hF hFR hWL hOW hCat hNew hK x r r' d N hH ha hPG hFCG hop hH' hcov' hfin hN
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI ha
  have hcnt := sl_hub_counts hde hu ha
  have hFS := slFaceShape_of_denotes hde hu hI ha hfin
  obtain ⟨N', hN', hprog, -, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hfin
  rw [hN] at hN'
  cases hN'
  obtain ⟨hnd, hlt⟩ := Record.slPostTrees_keys hI h hcnt
  have hi : r.slIh d < r.vertexTrees.length := by
    unfold Record.slIh; split
    · exact h.ix_lt
    · exact h.iy_lt
  have hk : r.slIl d < r.vertexTrees.length := by
    unfold Record.slIl; split
    · exact h.iy_lt
    · exact h.ix_lt
  have hne : r.slIh d ≠ r.slIl d := by
    unfold Record.slIh Record.slIl; split
    · exact h.ix_ne
    · exact h.ix_ne.symm
  have hnd' : ((r'.trees.flatMap RTree.crossT).map Prod.fst).Nodup :=
    (List.nodup_append.mp ((keys_perm_flat _).nodup_iff.mp hI'.keysNodup)).1
  have hRB : Backward (r.slCl ops scale d N).1.program := hprog ▸ hI'.backward
  have hIB := Record.slPost_stepInvB ops scale hI h hcnt hRB hab (Record.slReading₀_keys hI h hFS)
  exact hM.trans (Record.slPost_oldOccs_of_run ops test scale hI hop hfin hN hstepO hstepM hi hk hne hnd hlt
    (Record.slHub_stub_lt hI h hcnt) hnd' hF (slCl_prog_hub ops scale r d N) le_rfl hab hIB le_rfl hpc hn)

end Stage

end SymPlGH.Paper.Section14Record
