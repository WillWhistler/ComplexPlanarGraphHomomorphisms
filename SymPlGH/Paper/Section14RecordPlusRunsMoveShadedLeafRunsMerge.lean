module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsMergeRow

/-!
# The runs of the shaded doubled leaf: the merge of the face `W` with the box (Lemma 14.9(b), proof of Lemma 14.23)

From a record `s` whose face `W` holds the rotated content of `W` and whose box face holds the regrouped box of the
closed tree of the leaf, to a record `R` whose merged face holds the merged content of the shaded doubled leaf
(`Record.slCl`), reading the merged reading without the removed crossings of the hub, the other faces kept and the
keys of the crossings of the block and of the removed crossings closed: the two faces merge into one
(`Record.MergeRun.faceMerge`) through the row of the merged content (`Record.slMerge_row`), the closings of the block
closing its crossings against their nodes, those of the removed crossings against their nodes or the duals written at
the end of the program, and `R` keeps the runs of the diagram (`Record.slMerge_plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- A step of a row split after a prefix lies in the prefix or after it. -/
theorem split_or_mem {ss₁ ss₂ A B : List MgStep} {st : MgStep} (h : ss₁ ++ ss₂ = A ++ st :: B) :
    st ∈ ss₁ ∨ ∃ A₂, A = ss₁ ++ A₂ ∧ ss₂ = A₂ ++ st :: B := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · exact .inr ⟨a', rfl, h2⟩
  · cases c' with
    | nil => exact .inr ⟨[], by simp, by simpa using h2.symm⟩
    | cons c c'' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact .inl (by simp)

theorem mgRunGone_none {ss : List MgStep} (h : ∀ st ∈ ss, st.close = none) (κ : ℕ) : ¬ mgRunGone ss κ := by
  rintro ⟨st, hst, ⟨t, ht⟩, -⟩
  rw [h st hst] at ht; cases ht

theorem mgRunGone_some {ss : List MgStep} (h : ∀ st ∈ ss, ∃ t, st.close = some t) (κ : ℕ) :
    mgRunGone ss κ ↔ κ ∈ ss.map MgStep.key := by
  constructor
  · rintro ⟨st, hst, -, rfl⟩; exact List.mem_map.mpr ⟨st, hst, rfl⟩
  · intro hm
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hm
    exact ⟨st, hst, h st hst, rfl⟩

theorem filter_isSome_none {ss : List MgStep} (h : ∀ st ∈ ss, st.close = none) :
    ss.filter (fun s => s.close.isSome) = [] :=
  List.filter_eq_nil_iff.mpr fun st hst => by simp [h st hst]

theorem filter_isSome_some {ss : List MgStep} (h : ∀ st ∈ ss, ∃ t, st.close = some t) :
    ss.filter (fun s => s.close.isSome) = ss :=
  List.filter_eq_self.mpr fun st hst => by obtain ⟨t, ht⟩ := h st hst; simp [ht]

set_option hygiene false in
local notation "CL" => Record.slCl ops scale r d N

/-- **The merge of the face `W` with the box keeps the runs of the diagram** (see the head of the file). -/
theorem Record.slMerge_plusRunInvW (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N : ℕ)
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
    (habs : ∀ q, (r.slRf₄ ops scale d N).1.program.length ≤ q → q < s.program.length → ∀ f < s.faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s f))
        (Cat.flatAddr s.program q) X)
    (hW : ∀ q, (r.slRf₄ ops scale d N).1.program.length ≤ q → q < s.program.length →
      ∀ w ∈ Cat.ports s.program tB ++ Cat.ports s.program tD,
        portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w = [])
    (hRn : ∀ κ p, ((κ, p) ∈ Record.crossingItems R ∨ ∃ d', (κ, p, d') ∈ Record.readoutItems R) →
      p < (r.slRf₄ ops scale d N).1.program.length)
    (hr : PlusRunInvW Cat K s) : PlusRunInvW Cat K R := by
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
  -- the chains of the nodes written by the closings
  have hcapU : ∀ q, n₀ ≤ q → q < s.program.length →
      ∀ (ss₁' ss₂' ss₁'' ss₂'' : List MgStep) (st st' : MgStep) tt tt' kd kd',
      ssV ++ ssC ++ ssS ++ ssH = ss₁' ++ st :: ss₂' →
      ssV ++ ssC ++ ssS ++ ssH = ss₁'' ++ st' :: ss₂'' → st.close = some tt → st'.close = some tt' →
      kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt.2.1 →
      kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt'.2.1 → ss₁' = ss₁'' ∧ kd = kd' := by
    intro q hq0 hq ss₁' ss₂' ss₁'' ss₂'' st st' tt tt' kd kd' e1 e2 ht ht' hkd hkd'
    -- a step before the closings of the removed crossings reads nothing at `q`
    have early : ∀ (st₀ : MgStep) (t₀ : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) (k₀ : ℕ × Bool),
        st₀ ∈ ssV ++ ssC ++ ssS → st₀.close = some t₀ →
        k₀ ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t₀.2.1 → False := by
      intro st₀ t₀ k₀ hst₀ ht₀ hk₀
      simp only [List.mem_append] at hst₀
      rcases hst₀ with (h1 | h2) | h3
      · rw [hnoneV st₀ h1] at ht₀; cases ht₀
      · obtain ⟨e, he', -, -, tt₀, htt₀, hy, hel⟩ := hinfoC st₀ h2
        rw [ht₀] at htt₀; cases htt₀
        rw [hy] at hk₀
        have hlt : Cat.flatAddr s.program e.2 < Cat.flatAddr s.program q :=
          (hF s.program hB e.2 hel q hq).2.2 (by have := hnVp e he'; omega)
        rw [portOccs_of_lt _ (p := (Cat.flatAddr s.program e.2, true)) hlt] at hk₀
        exact absurd hk₀ List.not_mem_nil
      · rw [hnoneS st₀ h3] at ht₀; cases ht₀
    rcases split_or_mem e1 with hm | ⟨A₂, rfl, hA⟩
    · exact (early st tt kd hm ht hkd).elim
    rcases split_or_mem e2 with hm' | ⟨A₂', rfl, hA'⟩
    · exact (early st' tt' kd' hm' ht' hkd').elim
    -- a closing whose bend reads `q` closes against `q`
    have atQ : ∀ (st₀ : MgStep) (t₀ : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) (k₀ : ℕ × Bool), st₀ ∈ ssH →
        st₀.close = some t₀ → k₀ ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t₀.2.1 →
        t₀.2.1 = (Cat.flatAddr s.program q, true) ∧ ∀ k₁, k₁ ∈ portOccs (Cat.plusProgram s.program)
          (Cat.flatAddr s.program q) t₀.2.1 → k₁ = k₀ := by
      intro st₀ t₀ k₀ hst₀ ht₀ hk₀
      obtain ⟨e, he, -, -, tt₀, htt₀, p₀, hy, hp₀, hcase⟩ := hinfoH st₀ hst₀
      rw [ht₀] at htt₀; cases htt₀
      rw [hy] at hk₀ ⊢
      have hel : e.2.1 < (r.slRf₂ ops d).1.program.length := hstub e he
      rcases hcase with ⟨rfl, -⟩ | ⟨-, hpd, hle⟩
      · exfalso
        have hlt : Cat.flatAddr s.program e.2.1 < Cat.flatAddr s.program q :=
          (hF s.program hB e.2.1 (by omega) q hq).2.2 (by omega)
        rw [portOccs_of_lt _ (p := (Cat.flatAddr s.program e.2.1, true)) hlt] at hk₀
        exact absurd hk₀ List.not_mem_nil
      · obtain ⟨he', -, hu⟩ := bend_portOccs_fresh hF hB (n := 0) (b := true) (.inr ⟨rfl, Nat.zero_le _, hpd⟩)
          (by omega) hq hp₀ hk₀
        subst he'
        exact ⟨rfl, hu⟩
    have hst : st ∈ ssH := by rw [hA]; simp
    have hst' : st' ∈ ssH := by rw [hA']; simp
    obtain ⟨hy, hu⟩ := atQ st tt kd hst ht hkd
    obtain ⟨hy', hu'⟩ := atQ st' tt' kd' hst' ht' hkd'
    rcases pairwise_two_pos hpairH hA hA' with h0 | h0 | h0
    · subst h0
      have e3 : st :: ss₂' = st' :: ss₂'' := List.append_cancel_left (hA.symm.trans hA')
      obtain ⟨rfl, -⟩ := List.cons.inj e3
      rw [ht] at ht'; cases ht'
      exact ⟨rfl, (hu kd' hkd').symm⟩
    · exact (h0 tt tt' q q ht ht' hy hy' hq hq (by omega) rfl).elim
    · exact (h0 tt' tt q q ht' ht hy' hy hq hq (by omega) rfl).elim
  have hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q →
      (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B' := by
    intro q hq0 hqR _ ⟨p, x, hx⟩
    have hq : q < s.program.length := by rw [← hRp]; exact hqR
    have hn : 0 < Record.itemLen Cat s q := by
      have := (block_of_wOcc Cat K hqR hx).1
      rw [itemLen_of_program Cat hRp] at this; omega
    refine h.newChains ho hqR hn ?_ ?_ ?_ ?_ (hW q hq0 hq) (hcapU q hq0 hq)
    · intro f hf hfm X hX
      rw [tag f hf hfm, hRp] at hX
      exact habs q hq0 hq (φ f) (face_lt f hf) X hX
    · rintro κ c sd ⟨-, p', hp', hk⟩
      have hpl := hRn κ p' hp'
      have hlt : Cat.flatAddr R.program p' < Cat.flatAddr R.program q :=
        (hF R.program (by rw [hRp]; exact hB) p' (by rw [hRp]; omega) q hqR).2.2 (by omega)
      rw [portOccs_of_lt _ (p := (Cat.flatAddr R.program p', Record.sideDual R κ c)) hlt] at hk
      exact absurd hk List.not_mem_nil
    · intro X hX; exact habs q hq0 hq _ htB.fi_lt X hX
    · intro X hX; exact habs q hq0 hq _ htD.fi_lt X hX
  exact h.plusRunInvW ho hf hnew hr

end SymPlGH.Paper.Section14Record
