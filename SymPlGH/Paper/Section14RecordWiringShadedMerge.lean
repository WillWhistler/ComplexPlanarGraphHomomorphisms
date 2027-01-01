module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePostRun
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsMerge
public import SymPlGH.Paper.Section14RecordWiringSeriesKinds

/-!
# The merge of the shaded bigon sends the old occurrences back (Lemma 14.39 (b), (d))

From the record before the juxtaposition (`Record.sbPreMerge`) to the record after the merge (`Record.sbPostMerge`),
the two faces across the bigon are merged into one by a juxtaposition and a row of rotations and closings
(`Record.MergeRun`), so every occurrence of an old node after the merge has an occurrence of the same letter before
it (`Record.MergeRun.oldOccs`). So the merge sends the old occurrences back (`Record.sbMerge_oldOccs_post`), below
every bound up to the program of the strings of the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_oldOccs (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hrotn : ∀ a ∈ r.sbRotIts d, a.node < (r.sb d).program.length)
    (hits : ∀ x ∈ r.sbReading₀ d, x.node < (r.sb d).program.length)
    (hcl : SbMergeCloses (XS) (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (hmatch : ItemsMatch (r.sbMergedRot d) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (XS) → (κ, p', d') ∈ Record.readoutItems (XS) → False)
    (hkeys : ((NormStep.stubs (r.sbParts d).steps).map Prod.fst).Nodup)
    (hinvs : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, (Record.crossingInvs (XS)).lookup e.1 = some e.2.2)
    (hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup) (hfc : FaceCover Cat K (XS))
    (keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d', (κ, p, d') ∉ Record.readoutItems (XS))
    (goneFace : ∀ f < (XS).faces.length, ∀ j κ c k : ℕ, κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
      (Record.readingSlots Cat (XS) f)[j]? = some (κ, c, k) → f = r.sbI₂ d ∨ f = r.sbI₁ d)
    (hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    (habs : ∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length → ∀ f < (XS).faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram (XS).program) (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f))
        (Cat.flatAddr (XS).program q) X)
    (hW : ∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length →
      ∀ w ∈ Cat.ports (XS).program tB ++ Cat.ports (XS).program tD,
        portOccs (Cat.plusProgram (XS).program) (Cat.flatAddr (XS).program q) w = [])
    (hRn : ∀ κ p, ((κ, p) ∈ Record.crossingItems R ∨ ∃ d', (κ, p, d') ∈ Record.readoutItems R) →
      p < (r.sb d).program.length)
    {N : ℕ} (hN : N ≤ (r.sb d).program.length)
    (hr : PlusRunInvW Cat K (XS)) : Record.OldOccs Cat K N (XS) R := by
  set s := XS with hsdef
  set stubs := NormStep.stubs (r.sbParts d).steps with hstubs
  obtain ⟨ss₁, ss₂, v, hrun, hv, hnone, hkeys₂, hinfo, hpair⟩ := Record.sbMerge_row r d ops hI hfs hFS hWL hOW hwt hcov hF hB
    hlen hrotn hits hcl hmatch htB.legs htD.legs
  have hsome : ∀ st ∈ ss₂, ∃ t, st.close = some t := fun st hst => by
    obtain ⟨-, -, -, -, tt, h, -⟩ := hinfo st hst; exact ⟨tt, h⟩
  have hgone : ∀ κ, mgRunGone (ss₁ ++ ss₂) κ ↔ κ ∈ stubs.map Prod.fst := fun κ => by
    rw [mgRunGone_split hnone hsome, hkeys₂]
  -- the contents of the two faces
  have sB := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov htB.legs
  have sD := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov htD.legs
  have wB : SlotTrack s tB (Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0))) :=
    ⟨by rw [htB.reading]; exact htB.words, fun it hit =>
      Record.exprLegs_inProgram K s hwt _ _ htB.legs it (List.mem_append_right _ hit)⟩
  have wD : SlotTrack s tD (Record.faceReading (s.faces.getD (r.sbI₁ d) ([], [], 0))) :=
    ⟨by rw [htD.reading]; exact htD.words, fun it hit =>
      Record.exprLegs_inProgram K s hwt _ _ htD.legs it (List.mem_append_right _ hit)⟩
  have hrun' : MgItemsRun Cat s (.tensor (Record.nodeTagged Cat K s (Record.faceContent s (r.sbI₂ d)))
      (Record.nodeTagged Cat K s (Record.faceContent s (r.sbI₁ d)))) (tB ++ tD)
      (Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0)) ++ Record.faceReading (s.faces.getD (r.sbI₁ d) ([], [], 0)))
      (ss₁ ++ ss₂) (Record.nodeTagged Cat K s ((r.sbPipe d ops).contentOf 0)) v (stubsFilter stubs (r.sbMergedRot d)) := by
    rw [htB.reading, htD.reading]; exact hrun
  have htag : Record.nodeTagged Cat K R (Record.faceContent R mF) =
      Record.nodeTagged Cat K s ((r.sbPipe d ops).contentOf 0) := by
    rw [hRc, nodeTagged_congr (Cat := Cat) (K := K) hRp hRe]
  have hread : Record.readingSlots Cat R mF = Record.itemSlots Cat s (stubsFilter stubs (r.sbMergedRot d)) := by
    rw [readingSlots_eq_itemSlots, hRread]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  have hne : r.sbI₂ d ≠ r.sbI₁ d := fun h => hFS.ne h.symm
  have h := Record.mergeRun_of_items (K := K) hRp htB.fi_lt htD.fi_lt hne hmF sB sD wB wD hrun' htag hread
    (fun κ hκ => kept κ (fun hm => hκ ((hgone κ).mpr hm))) keyed tgtCov
  -- the occurrences
  set n₀ := (r.sbPipe₆ d ops).program.length with hn₀
  obtain ⟨more, hmore, hduals⟩ := Record.sbCloses_duals (r.sb d).program 0 stubs (r.sbReading₀ d) (r.sbPipe₆ d ops)
  have hsp : s.program = (r.sbPipe₆ d ops).program ++ more := hmore
  have hdual : ∀ e ∈ stubs, ∀ p₀ q, s.program[p₀]? = some (.dual e.2.1) → q < s.program.length → q ≠ p₀ →
      ∀ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program p₀, true) ↔
        kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program e.2.1, false) :=
    fun e he p₀ q hp hq hqp kd =>
      portOccs_dual_node hF hB (List.getElem?_eq_some_iff.mp hp).1 hq (Ne.symm hqp) hp kd
  have hcrs := hrun.gone_key
  have ho : Record.MergeRunOccs Cat K s R (r.sbI₂ d) (r.sbI₁ d) mF (ss₁ ++ ss₂) n₀ (Cat.ports s.program tB)
      (Cat.ports s.program tD) := by
    refine ⟨by rw [hsp, List.length_append]; omega, hcu, hinv, hcrl, hdisj, fun st hst t ht => ?_, ?_, ?_,
      hfc _ htB.fi_lt tB htB.legs, hfc _ htD.fi_lt tD htD.legs, ?_, ?_⟩
    · -- the closings
      have hcr := hcrs st hst t ht
      rcases List.mem_append.mp hst with h1 | h2
      · rw [hnone st h1] at ht; cases ht
      obtain ⟨e, he, hk, hnd', tt, htt, p₀, hy, hp₀, hcase⟩ := hinfo st h2
      rw [ht] at htt; cases htt
      have hsd : Record.sideDual s st.key farSide = e.2.2 := by
        unfold Record.sideDual; rw [hk, hinvs e he]; rfl
      refine ⟨hcr, fun q hq kd hkd => ?_, fun q hq kd hkd => ?_⟩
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
          · exact (hdual e he p₀ q hpd hq hqp kd).mpr hkd
      · rw [hy] at hkd
        rw [hsd, hnd']
        rcases hcase with ⟨rfl, hinvt⟩ | ⟨hinvf, hpd, hle⟩
        · rw [hinvt]; exact hkd
        · rw [hinvf]
          exact (hdual e he p₀ q hpd (by rw [hsp, List.length_append]; omega) (by omega) kd).mp hkd
    · -- the closed keys are distinct
      rw [filter_isSome_split hnone hsome, hkeys₂]; exact hkeys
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
      have := (List.mem_filter.mp hit).2
      simp only [decide_eq_true_eq] at this
      exact this (by rw [← hk]; exact (hgone κ).mp hg)
    · -- the nodes written by the closings are duals, no letters
      intro q hq0 hq c o hlet
      have hlt : q - (r.sbPipe₆ d ops).program.length < more.length := by
        rw [hsp, List.length_append] at hq; omega
      obtain ⟨a, ha⟩ := hduals _ (List.getElem_mem hlt)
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
  have hsb : (r.sb d).program.length ≤ n₀ := by
    rw [hn₀, show (r.sbPipe₆ d ops) = Record.rotItems ops 0 (r.sbRotItems d)
      (((r.sbPr₄ d ops).sbJuxt ops 1 0).dropFace 0) from rfl]
    obtain ⟨m₄, hm₄⟩ := Record.sbPr₄_grows r d ops
    obtain ⟨m₅, hm₅⟩ := Record.sbJuxt_grows ops (r.sbPr₄ d ops) 1 0
    obtain ⟨m₆, hm₆⟩ := Record.rotItems_grows ops 0 (r.sbRotItems d) (((r.sbPr₄ d ops).sbJuxt ops 1 0).dropFace 0)
    rw [hm₆, show (((r.sbPr₄ d ops).sbJuxt ops 1 0).dropFace 0).program = ((r.sbPr₄ d ops).sbJuxt ops 1 0).program
      from rfl, hm₅, hm₄]
    simp only [List.length_append]; omega
  have hcapU : ∀ q, n₀ ≤ q → q < s.program.length →
      ∀ (ss₁' ss₂' ss₁'' ss₂'' : List MgStep) (st st' : MgStep) tt tt' kd kd', ss₁ ++ ss₂ = ss₁' ++ st :: ss₂' →
      ss₁ ++ ss₂ = ss₁'' ++ st' :: ss₂'' → st.close = some tt → st'.close = some tt' →
      kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt.2.1 →
      kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt'.2.1 → ss₁' = ss₁'' ∧ kd = kd' := by
    intro q hq0 hq ss₁' ss₂' ss₁'' ss₂'' st st' tt tt' kd kd' e1 e2 ht ht' hkd hkd'
    obtain ⟨A₂, rfl, hA⟩ := split_after_none hnone ⟨tt, ht⟩ e1
    obtain ⟨A₂', rfl, hA'⟩ := split_after_none hnone ⟨tt', ht'⟩ e2
    -- a closing whose bend reads `q` closes against `q`
    have atQ : ∀ (st₀ : MgStep) (t₀ : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) (k₀ : ℕ × Bool), st₀ ∈ ss₂ →
        st₀.close = some t₀ → k₀ ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t₀.2.1 →
        t₀.2.1 = (Cat.flatAddr s.program q, true) ∧ ∀ k₁, k₁ ∈ portOccs (Cat.plusProgram s.program)
          (Cat.flatAddr s.program q) t₀.2.1 → k₁ = k₀ := by
      intro st₀ t₀ k₀ hst₀ ht₀ hk₀
      obtain ⟨e, he, -, -, tt₀, htt₀, p₀, hy, hp₀, hcase⟩ := hinfo st₀ hst₀
      rw [ht₀] at htt₀; cases htt₀
      rw [hy] at hk₀ ⊢
      rcases hcase with ⟨rfl, -⟩ | ⟨-, hpd, hle⟩
      · exfalso
        have hel : e.2.1 < (r.sb d).program.length := Record.sb_stub_lt hI d e he
        have hlt : Cat.flatAddr s.program e.2.1 < Cat.flatAddr s.program q :=
          (hF s.program hB e.2.1 (by omega) q hq).2.2 (by omega)
        rw [portOccs_of_lt _ (p := (Cat.flatAddr s.program e.2.1, true)) hlt] at hk₀
        exact absurd hk₀ List.not_mem_nil
      · have hel : e.2.1 < (r.sb d).program.length := Record.sb_stub_lt hI d e he
        obtain ⟨he', -, hu⟩ := bend_portOccs_fresh hF hB (n := 0) (b := true) (.inr ⟨rfl, Nat.zero_le _, hpd⟩)
          (by omega) hq hp₀ hk₀
        subst he'
        exact ⟨rfl, hu⟩
    have hst : st ∈ ss₂ := by rw [hA]; simp
    have hst' : st' ∈ ss₂ := by rw [hA']; simp
    obtain ⟨hy, hu⟩ := atQ st tt kd hst ht hkd
    obtain ⟨hy', hu'⟩ := atQ st' tt' kd' hst' ht' hkd'
    rcases pairwise_two_pos hpair hA hA' with h0 | h0 | h0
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
  exact h.oldOccs ho hf (h.plusRunInvW ho hf hnew hr).chains (le_trans hN hsb)

/-- **The merge of the shaded bigon keeps the runs of the diagram**, the facts of the merged reading discharged at the
shaded bigon (see the head of the file). -/
theorem Record.sbMerge_oldOccs' (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (XS) → (κ, p', d') ∈ Record.readoutItems (XS) → False)
    (hinvs : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, (Record.crossingInvs (XS)).lookup e.1 = some e.2.2)
    (hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup) (hfc : FaceCover Cat K (XS))
    (keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d', (κ, p, d') ∉ Record.readoutItems (XS))
    (goneFace : ∀ f < (XS).faces.length, ∀ j κ c k : ℕ, κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
      (Record.readingSlots Cat (XS) f)[j]? = some (κ, c, k) → f = r.sbI₂ d ∨ f = r.sbI₁ d)
    (hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    (habs : ∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length → ∀ f < (XS).faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram (XS).program) (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f))
        (Cat.flatAddr (XS).program q) X)
    (hW : ∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length →
      ∀ w ∈ Cat.ports (XS).program tB ++ Cat.ports (XS).program tD,
        portOccs (Cat.plusProgram (XS).program) (Cat.flatAddr (XS).program q) w = [])
    {N : ℕ} (hN : N ≤ (r.sb d).program.length)
    (hr : PlusRunInvW Cat K (XS)) : Record.OldOccs Cat K N (XS) R := by
  have hrot := Record.sbMergedRot_eq hI d h hFS
  have hits := Record.sbReading₀_node_lt hI d hFS
  have hkeys := Record.sb_stub_keys_nodup hI d h
  have hn₀ := Record.sbPreMerge_nodes_lt hI d ops
  refine Record.sbMerge_oldOccs r d ops hI hfs hFS htr hWL hOW hwt hcov hF hB hlen
    (fun a ha => hits a (by rw [← hrot]; unfold Record.sbMergedRot; exact List.mem_append_right _ ha)) hits
    (by rw [hrot]; exact sbMergeCloses_of_blocks _ _ _ hkeys (Record.sb_stub_cross h ops) hblk)
    (by rw [hrot]; exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)
    htB htD hcu hinv hcrl hdisj hkeys hinvs hnd hfc keyed tgtCov hRp hRe hmF hRc hRread kept face_lt face_mF face_inj
    face_ne face_onto tag slots goneNew goneRead goneFace hcodes legs shared habs hW ?_ hN hr
  rintro κ p hκ
  by_cases hs : κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst
  · exfalso
    obtain ⟨g₁, g₂⟩ := goneNew κ hs
    rcases hκ with hκ | ⟨d', hκ⟩
    · exact g₁ p hκ
    · exact g₂ p d' hκ
  · have hk := kept κ hs
    refine hn₀ κ p ?_
    rcases hκ with hκ | ⟨d', hκ⟩
    · exact .inl ((hk.cross p).mp hκ)
    · exact .inr ⟨d', (hk.read p d').mp hκ⟩

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_oldOccs'' (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (XS) → (κ, p', d') ∈ Record.readoutItems (XS) → False)
    (hinvs : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, (Record.crossingInvs (XS)).lookup e.1 = some e.2.2)
    (hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup) (hfc : FaceCover Cat K (XS))
    (keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d', (κ, p, d') ∉ Record.readoutItems (XS))
    (goneFace : ∀ f < (XS).faces.length, ∀ j κ c k : ℕ, κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
      (Record.readingSlots Cat (XS) f)[j]? = some (κ, c, k) → f = r.sbI₂ d ∨ f = r.sbI₁ d)
    (hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    {N : ℕ} (hN : N ≤ (r.sb d).program.length)
    (hr : PlusRunInvW Cat K (XS)) : Record.OldOccs Cat K N (XS) R := by
  obtain ⟨habs, hW⟩ := Record.sbMerge_absent r d ops hI hfs hFS hCat hNew hK hcovr hWL hOW hwt hcov hF hB hlen
    htB.legs htD.legs
  exact Record.sbMerge_oldOccs' r d ops hI hfs hFS h htr hWL hOW hwt hcov hF hB hlen hblk htB htD hcu hinv hcrl hdisj hinvs hnd hfc keyed tgtCov hRp hRe hmF hRc hRread kept face_lt face_mF face_inj face_ne face_onto tag slots goneNew goneRead goneFace hcodes legs shared habs hW hN hr

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_oldOccs_pre (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hfc : FaceCover Cat K (XS)) (hkX : ((XS).allItems.map RItem.vacPair).Nodup)
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    {N : ℕ} (hN : N ≤ (r.sb d).program.length)
    (hr : PlusRunInvW Cat K (XS)) : Record.OldOccs Cat K N (XS) R := by
  have hne : r.sbI₂ d ≠ r.sbI₁ d := fun e => hFS.ne e.symm
  have hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v :=
    fun κ p hc => Record.lookup_of_crossing _ hc
  have hdisj := Record.sbPreMerge_disj ops hI h
  have hinvs := Record.sbPreMerge_stub_inv ops hI h
  have hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup := by
    have := Record.two_faces_nodup hkX htB.fi_lt htD.fi_lt hne
    rwa [htB.reading, htD.reading] at this
  have keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [show Record.readingSlots Cat (XS) (r.sbI₂ d) = _ from readingSlots_eq_itemSlots _ _ _, htB.reading]
      exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [show Record.readingSlots Cat (XS) (r.sbI₁ d) = _ from readingSlots_eq_itemSlots _ _ _, htD.reading]
      exact itemSlots_keyed_nd _ _ htD.keyed κ c
  have tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q) := by
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htB.legs
    · rw [if_neg hne.symm]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htD.legs
  have hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e' := by
    intro fx fx' hfx hfx' e he e' he' hc
    have lt : ∀ g, (g = r.sbI₂ d ∨ g = r.sbI₁ d) → g < (XS).faces.length := by
      rintro g (rfl | rfl); exacts [htB.fi_lt, htD.fi_lt]
    exact hr.codes fx fx' e e' he he' (lt fx hfx) (lt fx' hfx') hc
  have goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d',
      (κ, p, d') ∉ Record.readoutItems (XS) := by
    intro κ hκ p d' hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
    exact hdisj _ _ _ _ (Record.sb_stub_cross h ops e he) hr'
  have goneFace := Record.sbPreMerge_goneFace (Cat := Cat) ops hI h hFS hlen hblk hkX
  exact Record.sbMerge_oldOccs'' r d ops hI hfs hFS h hCat hNew hK hcovr htr hWL hOW hwt hcov hF hB hlen hblk htB htD hcu hinv hcrl hdisj hinvs hnd hfc keyed tgtCov hRp hRe hmF hRc hRread kept face_lt face_mF face_inj face_ne face_onto tag slots goneNew goneRead goneFace hcodes legs shared hN hr

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_oldOccs_post (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hfc : FaceCover Cat K (XS)) (hkX : ((XS).allItems.map RItem.vacPair).Nodup)
    {N : ℕ} (hN : N ≤ (r.sb d).program.length)
    (hr : PlusRunInvW Cat K (XS)) : Record.OldOccs Cat K N (XS) (r.sbPostMerge d ops) := by
  have F := Record.sbPhi_facts ops hFS hlen
  have TS := Record.sbPost_tag_slots (Cat := Cat) (K := K) ops hI h
  have hRc : Record.faceContent (r.sbPostMerge d ops) (r.sbMF d) = (r.sbPipe d ops).contentOf 0 := by
    unfold Record.faceContent
    rw [show (r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops from
      Record.sbPostFaces_mF r d ops]
    rfl
  have hRread : Record.faceReading ((r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d) := by
    rw [show (r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops from
      Record.sbPostFaces_mF r d ops]
    simp [Record.faceReading, Record.sbPostFace]
  exact Record.sbMerge_oldOccs_pre (R := r.sbPostMerge d ops) r d ops hI hfs hFS h hCat hNew hK hcovr htr hWL hOW hwt hcov hF hB hlen hblk htB htD hcu hcrl hfc hkX rfl rfl (Record.sbMF_lt r d ops) hRc hRread (Record.sbPost_sideAgree hI h ops) F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2 TS.1 TS.2 (Record.sbPostMerge_gone ops hI h) (Record.sbPost_legs ops) (fun q _ _ => Record.sbPost_shared (Cat := Cat) ops hI h hFS hlen hblk hfs q) hN hr

end SymPlGH.Paper.Section14Record
