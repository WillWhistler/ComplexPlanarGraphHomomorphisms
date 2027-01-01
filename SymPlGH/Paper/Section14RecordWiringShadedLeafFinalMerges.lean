module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalMerge

/-!
# The occurrences of the old nodes along the two retirements of the final digon of the shaded doubled leaf
(Lemma 14.39 (d), proof of Lemma 14.23)

The merge of a content with the box of a retired tree merges two faces into one (`Record.MergeRun.faceMerge`), so
every occurrence of an old node in the merged record lies on the run of an occurrence of the same letter of the node
before the merge (`Record.MergeRun.wOcc_below`): the old nodes, those below the program of the record before the
merge, occur only where they occurred (`Record.slRetire_oldOccs`). This is the form of the two retirements of the final
digon: the first, from the record after the box of the leaf to the record after it (`Record.slFinal_firstMerge_oldOccs`),
and the last, from the record before it to the record after the move (`Record.slFinal_lastMerge_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

section Retire

set_option hygiene false in
local notation "BOX" => slRetBox ops scale σ t t₀ N stubs V cf rf
set_option hygiene false in
local notation "NV" => slRetNV ops scale σ t t₀ N stubs V cf rf
set_option hygiene false in
local notation "RES" => slRetire ops scale σ t t₀ N stubs V nX cf rf

/-- **The merge of a content with the box of a retired tree: the old nodes occur only where they occurred**, when the
record after it keeps the runs of the diagram, the nodes below `n` taken as old, `n` at most the length of the program
of the record before it. -/
theorem Record.slRetire_oldOccs (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (σ : Bool)
    (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ)
    (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) {s : Record} {fB fD : ℕ} (htr : Cat.TransColour)
    (hext : (RES).1.Extends s)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K)
    (hcov : s.Covered Cat K) (hF : Cat.FlatCat) (hB : Backward s.program)
    (hcB : Record.faceContent s fB = rf.2.node) (hcD : Record.faceContent s fD = (BOX).2.node)
    (hn₂ : rf.2.node < rf.1.exprs.length) (hnD : (BOX).2.node < (BOX).1.exprs.length)
    {ps : List (ℕ × ℕ)} (hps : ps.map Prod.snd = (NV).1)
    (hnVp : ∀ x ∈ ps, x.2 < (NV).2.length) (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s)
    {ZW ZD : List RItem} (hZn : ∀ x ∈ ZW ++ ZD, x.node < rf.1.program.length)
    (hZk : ∀ x ∈ ZW ++ ZD, x.key ∉ ps.map Prod.fst)
    (hi₀ : sbItemsLen rf.1.program (ZW ++ ZD) = slRetI₀ t₀ V nX rf)
    {tB tD : List Item} (htB : Record.FaceTrack K s fB (slFarIts ps ++ ZW) tB)
    (htD : Record.FaceTrack K s fD (ZD ++ (slNearIts ps).reverse) tD) (hne : fB ≠ fD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s → (κ, p') ∈ Record.crossingItems s → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s → ∃ v, (Record.crossingInvs s).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems s → p < s.program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems s → (κ, p', d') ∈ Record.readoutItems s → False)
    (hkeys : (ps.map Prod.fst).Nodup)
    (hinvC : ∀ x ∈ ps, (Record.crossingInvs s).lookup x.1 = some true)
    (hnd : (((slFarIts ps ++ ZW) ++ (ZD ++ (slNearIts ps).reverse)).map RItem.vacPair).Nodup)
    (hfc : FaceCover Cat K s)
    (keyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < s.program.length,
      TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fx))
        (if fx = fB then Cat.ports s.program tB else Cat.ports s.program tD) (Cat.flatAddr s.program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = s.program) (hRe : R.exprs = s.exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (RES).2.node)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) = ZW ++ ZD)
    (kept : ∀ κ, κ ∉ ps.map Prod.fst → Record.SideAgree s R κ)
    (face_lt : ∀ f < R.faces.length, φ f < s.faces.length) (face_mF : φ mF = fB)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ fD)
    (face_onto : ∀ g < s.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K s (Record.faceContent s (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat s (φ f))
    (goneNew : ∀ κ ∈ ps.map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ ∈ ps.map Prod.fst, ∀ p d', (κ, p, d') ∉ Record.readoutItems s)
    (goneFace : ∀ f < s.faces.length, ∀ j κ c k : ℕ, κ ∈ ps.map Prod.fst →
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
    (hR : PlusRunInvW Cat K R) {n : ℕ} (hn : n ≤ s.program.length) :
    Record.OldOccs Cat K n s R := by
  obtain ⟨ssV, ssC, v, hrun, hv, -, hnoneV, hkeysC, hinfoC⟩ := Record.slRetire_row ops scale σ t t₀ N stubs V nX cf
    rf hext hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD htB.legs htD.legs hps hnVp hkeys hcr hZn hZk hi₀
  have hsomeC : ∀ st ∈ ssC, ∃ t, st.close = some t := fun st hst => by
    obtain ⟨-, -, -, -, tt, h, -⟩ := hinfoC st hst; exact ⟨tt, h⟩
  have hgone : ∀ κ, mgRunGone (ssV ++ ssC) κ ↔ κ ∈ ps.map Prod.fst := fun κ => by
    rw [mgRunGone_split hnoneV hsomeC, hkeysC]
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
      (ssV ++ ssC) (Record.nodeTagged Cat K s (RES).2.node) v (ZW ++ ZD) := by
    rw [htB.reading, htD.reading]; exact hrun
  have htag : Record.nodeTagged Cat K R (Record.faceContent R mF) = Record.nodeTagged Cat K s (RES).2.node := by
    rw [hRc, nodeTagged_congr (Cat := Cat) (K := K) hRp hRe]
  have hread : Record.readingSlots Cat R mF = Record.itemSlots Cat s (ZW ++ ZD) := by
    rw [readingSlots_eq_itemSlots, hRread]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  have h := Record.mergeRun_of_items (K := K) hRp htB.fi_lt htD.fi_lt hne hmF sB sD wB wD hrun' htag hread
    (fun κ hκ => kept κ (fun hm => hκ ((hgone κ).mpr hm))) keyed tgtCov
  have hcrs := hrun.gone_key
  have ho : Record.MergeRunOccs Cat K s R fB fD mF (ssV ++ ssC) s.program.length (Cat.ports s.program tB)
      (Cat.ports s.program tD) := by
    refine ⟨le_refl _, hcu, hinv, hcrl, hdisj, fun st hst t ht => ?_, ?_, ?_,
      hfc _ htB.fi_lt tB htB.legs, hfc _ htD.fi_lt tD htD.legs, ?_, fun q hq0 hq => absurd hq (by omega)⟩
    · have hcr' := hcrs st hst t ht
      rcases List.mem_append.mp hst with h1 | h2
      · rw [hnoneV st h1] at ht; cases ht
      · obtain ⟨e, he', hk, hnd', tt, htt, hy, hel⟩ := hinfoC st h2
        rw [ht] at htt; cases htt
        have hsd : Record.sideDual s st.key farSide = true := by
          unfold Record.sideDual; rw [hk, hinvC e he']; rfl
        refine ⟨hcr', fun q hq kd hkd => ?_, fun q hq kd hkd => ?_⟩
        · rw [hy]; rw [hsd, hnd'] at hkd; exact hkd
        · rw [hy] at hkd; rw [hsd, hnd']; exact hkd
    · rw [filter_isSome_split hnoneV hsomeC, hkeysC]; exact hkeys
    · unfold Record.facePairs
      rw [List.map_append, List.map_fst_zip (by rw [List.length_map]; exact h.lB.le),
        List.map_fst_zip (by rw [List.length_map]; exact h.lD.le), readingSlots_eq_itemSlots,
        readingSlots_eq_itemSlots, htB.reading, htD.reading, ← itemSlots_append]
      exact itemSlots_nodup s hnd
    · intro j κ c k hj hg
      rw [hread] at hj
      obtain ⟨it, hit, hk⟩ := key_of_mem_itemSlots (List.mem_of_getElem? hj)
      have hk' : it.key = κ := hk.symm
      exact hZk it hit (by rw [hk']; exact (hgone κ).mp hg)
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

end Retire

section First

set_option hygiene false in
local notation "BOX" => slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
  (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
set_option hygiene false in
local notation "NV" => slRetNV ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
  (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale r' d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale r' d N
set_option hygiene false in
local notation "R1" => r.slFin₁ ops scale r' d N

set_option maxHeartbeats 2000000 in
/-- **The first retirement of the final digon: the old nodes occur only where they occurred**, from the record after
the box of the leaf to the record after the retirement, the nodes below `n` taken as old, `n` at most the length of the
program of the record after the box. -/
theorem Record.slFinal_firstMerge_oldOccs (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) {r r' : Record}
    {d N : ℕ} (hflen : r.faces.length = 1) (hW0 : Section14Record.faceOf r (r.graph.L d) = 0)
    (htr : Cat.TransColour) (hext : (r.slRf₃ ops scale d N).1.Extends (SB))
    (hWL : Cat.WordsListed (SB).program) (hOW : Cat.OldWords (SB).program) (hwt : (SB).WellTyped K)
    (hcov : (SB).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (SB).program)
    (hn₂ : (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length) (hnD : (BOX).2.node < (BOX).1.exprs.length)
    (hnVp : ∀ x ∈ PS, x.2 < (NV).2.length)
    (hZn : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.node < (r.slRf₂ ops d).1.program.length)
    (hZk : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.key ∉ (PS).map Prod.fst)
    (hi₀ : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d))
    {tB tD : List Item}
    (htB : Record.FaceTrack K (SB) 0 (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) tB)
    (htD : Record.FaceTrack K (SB) 1 (r.slBoxCr d ++ (slNearIts (PS)).reverse) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (SB) → (κ, p') ∈ Record.crossingItems (SB) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (SB) → p < (SB).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (SB) → (κ, p', d') ∈ Record.readoutItems (SB) → False)
    (hkeys : ((PS).map Prod.fst).Nodup)
    (hnd : (((slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) ++ (r.slBoxCr d ++ (slNearIts (PS)).reverse)).map
      RItem.vacPair).Nodup)
    (hfc : FaceCover Cat K (SB))
    (hfresh : ∀ κ ∈ (PS).map Prod.fst, κ ∉ (((r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys))
    (hroots : ∀ x ∈ PS, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ x.2)
    (hr : PlusRunInvW Cat K (SB)) {n : ℕ} (hn : n ≤ (SB).program.length) :
    Record.OldOccs Cat K n (SB) (R1) := by
  have hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length := by rw [hW0, hflen]; decide
  have hlenS : (SB).faces.length = 2 := by rw [Record.slBoxRec_faces_length, hflen]
  have hRp : (R1).program = (SB).program := rfl
  have hRe : (R1).exprs = (SB).exprs := rfl
  have hmemS := slBoxRec_cross_iff ops scale r r' d N
  have hrd := slBoxRec_read_fin ops scale r r' d N
  -- the fresh keys lie in no other tree
  have hTk : ∀ κ p, (κ, p) ∈ Record.crossingItems (R1) → κ ∉ (PS).map Prod.fst := by
    intro κ p h hκ
    apply hfresh κ hκ
    unfold Record.crossingItems at h
    rw [slFin₁_trees] at h
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t, ht, crossingsKN_key hm⟩
  have hTr : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems (R1) → κ ∉ (PS).map Prod.fst := by
    intro κ p d' h hκ
    apply hfresh κ hκ
    unfold Record.readoutItems at h
    rw [slFin₁_trees] at h
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t, ht, readoutsKND_key hm⟩
  have hA0 : ∀ κ ∈ (PS).map Prod.fst,
      (((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI).lookup κ = none := by
    intro κ hκ
    refine lookup_none_of_keys fun v hv => hfresh κ hκ ?_
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hv
    exact List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, crossingsKI_key_sl hm⟩
  have hcr : ∀ x ∈ PS, (x.1, x.2) ∈ Record.crossingItems (SB) := fun x hx => (hmemS _).mpr (.inr hx)
  have hinvC : ∀ x ∈ PS, (Record.crossingInvs (SB)).lookup x.1 = some true := by
    intro x hx
    rw [slBoxRec_invs, lookup_append_sl, hA0 x.1 (List.mem_map_of_mem hx)]
    simp only
    rw [lookup_append_sl, lookup_all_true_sl (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; rfl)
      (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) hx)]
  have hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (SB) → ∃ v, (Record.crossingInvs (SB)).lookup κ = some v :=
    fun κ p hc => Record.lookup_of_crossing _ hc
  have keyed : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (SB) fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots, htB.reading]; exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [readingSlots_eq_itemSlots, htD.reading]; exact itemSlots_keyed_nd _ _ htD.keyed κ c
  have tgtCov : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ q < (SB).program.length,
      TgtCover Cat (SB).program (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) fx))
        (if fx = 0 then Cat.ports (SB).program tB else Cat.ports (SB).program tD)
        (Cat.flatAddr (SB).program q) := by
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htB.legs
    · rw [if_neg (by decide)]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htD.legs
  have hcodes : ∀ fx fx', (fx = 0 ∨ fx = 1) → (fx' = 0 ∨ fx' = 1) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) fx')), e.2.1 = e'.2.1 →
        fx = fx' ∧ e = e' := by
    intro fx fx' hfx hfx' e he e' he' hc
    have lt : ∀ g, (g = 0 ∨ g = 1) → g < (SB).faces.length := by
      rintro g (rfl | rfl) <;> rw [hlenS] <;> decide
    exact hr.codes fx fx' e e' he he' (lt fx hfx) (lt fx' hfx') hc
  have hcB : Record.faceContent (SB) 0 = (r.slRf₂ ops d).2.node := by
    rw [← hW0]; exact Record.slBoxRec_content_W ops scale r r' d N hWlt
  have hcD : Record.faceContent (SB) 1 = (BOX).2.node := by
    have := Record.slBoxRec_content_box ops scale r r' d N
    rw [hflen] at this; exact this
  -- the items of the record after the box
  have hfacesS : (SB).faces = [(SB).faces.getD 0 ([], [], 0), (SB).faces.getD 1 ([], [], 0)] :=
    eq_pair_of_length_two hlenS _
  have hallS : ∀ it ∈ (SB).allItems, it ∈ slFarIts (PS) ∨ it ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d ∨
      it ∈ slNearIts (PS) := by
    intro it hit
    unfold Record.allItems at hit
    rw [hfacesS] at hit
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hit
    rcases hit with h | h
    · have := (faceReading_mem_iff _ it).mpr h
      rw [htB.reading] at this
      simp only [List.mem_append] at this ⊢
      tauto
    · have := (faceReading_mem_iff _ it).mpr h
      rw [htD.reading] at this
      simp only [List.mem_append, List.mem_reverse] at this ⊢
      tauto
  have hall1 : (R1).allItems = (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d := by
    show ([_] : List (List ℕ × List (List RItem) × ℕ)).flatMap _ = _
    simp [List.append_assoc]
  have hZS : ∀ it ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, it ∈ (SB).allItems := by
    intro it hit
    unfold Record.allItems
    rw [hfacesS]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    rcases List.mem_append.mp hit with h | h
    · left; rw [← faceReading_mem_iff, htB.reading]; exact List.mem_append_right _ h
    · right; rw [← faceReading_mem_iff, htD.reading]; exact List.mem_append_left _ h
  have hpsN : ∀ it ∈ slFarIts (PS) ++ slNearIts (PS), ∃ x ∈ PS, it.node = x.2 := by
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · unfold slFarIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨x, hx, rfl⟩
    · unfold slNearIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨x, hx, rfl⟩
  refine Record.slRetire_oldOccs (fB := 0) (fD := 1) (mF := 0) (φ := id) (R := R1)
    (ZW := r.slBoxSg d ++ r.slBoxM d) (ZD := r.slBoxCr d) ops scale (r.graph.slSide d)
    (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d) htr
    hext hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD (Record.slBoxPs_snd ops scale r r' d N) hnVp hcr hZn hZk hi₀
    htB htD Nat.zero_ne_one hcu hinv hcrl hdisj hkeys hinvC hnd hfc keyed tgtCov hRp hRe Nat.zero_lt_one rfl
    (faceReading_single _ _ _) ?kept
    (fun f hf₁ => by change f < 1 at hf₁; show f < (SB).faces.length; rw [hlenS]; omega) rfl (fun f _ f' _ h => h)
    (fun f hf₁ => by change f < 1 at hf₁; show f ≠ 1; omega)
    (fun g hg hg1 => ⟨0, Nat.zero_lt_one, by rw [hlenS] at hg; show 0 = g; omega⟩)
    (fun f hf₁ hf0 => by change f < 1 at hf₁; omega) (fun f hf₁ hf0 => by change f < 1 at hf₁; omega)
    (fun κ hκ => ⟨fun p h => hTk κ p h hκ, fun p d' h => hTr κ p d' h hκ⟩)
    (fun κ hκ p d' h => by rw [hrd] at h; exact hTr κ p d' h hκ)
    (fun f hf₁ j κ c k _ _ => by rw [hlenS] at hf₁; omega) hcodes
    (fun f _ e _ => ⟨congrFun (markerLeaf_congr_sw (Cat := Cat) hRp hRe) e,
      congrFun (markerAux_congr_sw (Cat := Cat) (K := K) hRp hRe) e,
      by rw [runStarts_congr_sw (Cat := Cat) (K := K) hRp hRe]⟩)
    ?shared (Record.slFinal_firstMerge ops scale hflen hW0 htr hext hWL hOW hwt hcov hF hB hn₂ hnD hnVp hZn hZk hi₀ htB
      htD hcu hcrl hdisj hkeys hnd hfc hfresh hroots hr) hn
  case kept =>
    intro κ hκ
    refine ⟨hRp, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
    · rw [hmemS]
      constructor
      · exact fun h => .inl h
      · rintro (h | h)
        · exact h
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hκ
    · rw [hrd]
    · have e : (Record.crossingInvs (R1)).lookup κ = (Record.crossingInvs (SB)).lookup κ := by
        rw [slBoxRec_invs, slFin₁_invs, lookup_append_sl, lookup_append_sl]
        cases (((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI).lookup κ with
        | some v => rfl
        | none =>
          simp only
          rw [lookup_append_sl ((PS).map fun x => (x.1, true)), lookup_none_of_keys (l := (PS).map fun x => (x.1, true)) (fun v hv => by
            obtain ⟨x, hx, ex⟩ := List.mem_map.mp hv
            simp only [Prod.mk.injEq] at ex
            exact hκ (by rw [← ex.1]; exact List.mem_map_of_mem hx))]
      unfold Record.sideDual; rw [e]
  case shared =>
    intro q _ _
    refine sharedLeaf_congr_roots (by rw [hRp]) fun _ => ?_
    rw [hRp]
    constructor
    · rintro ⟨p, hp₀, hr₀⟩
      refine ⟨p, ?_, hr₀⟩
      unfold Record.roots at hp₀ ⊢
      rcases List.mem_append.mp hp₀ with hi | hi
      · refine List.mem_append_left _ ?_
        rcases mem_itemNodes.mp hi with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
        · rw [hall1] at h₁
          obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
          exact mem_itemNodes.mpr (.inl (List.mem_map_of_mem (hZS it hit)))
        · exact mem_itemNodes.mpr (.inr (.inl ⟨κ, (hmemS _).mpr (.inl h₁)⟩))
        · exact mem_itemNodes.mpr (.inr (.inr ⟨κ, d', by rw [hrd]; exact h₁⟩))
      · exact List.mem_append_right _ hi
    · rintro ⟨p, hp₀, hr₀⟩
      unfold Record.roots at hp₀
      have hroot : ∀ x ∈ PS, ∃ p' ∈ Record.roots (R1), ProgReach (SB).program p' x.2 := by
        intro x hx
        obtain ⟨p₀, hp₀', hr₁⟩ := hroots x hx
        exact ⟨p₀, List.mem_append_right _ hp₀', hr₁⟩
      rcases List.mem_append.mp hp₀ with hi | hi
      · rcases mem_itemNodes.mp hi with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
        · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
          rcases hallS it hit with h | h | h
          · obtain ⟨x, hx, ex⟩ := hpsN it (List.mem_append_left _ h)
            obtain ⟨p', hp', hr'⟩ := hroot x hx
            exact ⟨p', hp', ProgReach.trans (by rw [ex]; exact hr') hr₀⟩
          · refine ⟨it.node, ?_, hr₀⟩
            unfold Record.roots
            exact List.mem_append_left _ (mem_itemNodes.mpr (.inl (List.mem_map_of_mem (by rw [hall1]; exact h))))
          · obtain ⟨x, hx, ex⟩ := hpsN it (List.mem_append_right _ h)
            obtain ⟨p', hp', hr'⟩ := hroot x hx
            exact ⟨p', hp', ProgReach.trans (by rw [ex]; exact hr') hr₀⟩
        · rcases (hmemS _).mp h₁ with h | h
          · exact ⟨p, List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨κ, h⟩))), hr₀⟩
          · obtain ⟨p', hp', hr'⟩ := hroot _ h
            exact ⟨p', hp', ProgReach.trans hr' hr₀⟩
        · exact ⟨p, List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inr ⟨κ, d', by rw [← hrd]; exact h₁⟩))), hr₀⟩
      · exact ⟨p, List.mem_append_right _ hi, hr₀⟩


end First

section Last

set_option hygiene false in
local notation "BOX" => slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
  (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)
set_option hygiene false in
local notation "NV" => slRetNV ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
  (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)

set_option maxHeartbeats 800000 in
/-- **The last retirement of the final digon: the old nodes occur only where they occurred**, from the record before
it to the record after the move, the nodes below `n` taken as old, `n` at most the length of the program. -/
theorem Record.slFinal_lastMerge_oldOccs (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d N N' : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = true) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    {s : Record} (htr : Cat.TransColour) (hp : s.program = r'.program) (he : s.exprs = r'.exprs)
    (hflen : s.faces.length = 2)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K)
    (hcov : s.Covered Cat K) (hF : Cat.FlatCat) (hB : Backward s.program)
    (hcB : Record.faceContent s 0 = (r.slRf₃ ops scale d N).2.node) (hcD : Record.faceContent s 1 = (BOX).2.node)
    (hn₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    (hnD : (BOX).2.node < (BOX).1.exprs.length)
    {ps : List (ℕ × ℕ)} (hps : ps.map Prod.snd = (NV).1)
    (hnVp : ∀ x ∈ ps, x.2 < (NV).2.length) (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s)
    {tB tD : List Item} (htB : Record.FaceTrack K s 0 (slFarIts ps) tB)
    (htD : Record.FaceTrack K s 1 (slNearIts ps).reverse tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s → (κ, p') ∈ Record.crossingItems s → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s → ∃ v, (Record.crossingInvs s).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems s → p < s.program.length)
    (hkeys : (ps.map Prod.fst).Nodup)
    (hinvC : ∀ x ∈ ps, (Record.crossingInvs s).lookup x.1 = some true)
    (hnd : ((slFarIts ps ++ (slNearIts ps).reverse).map RItem.vacPair).Nodup)
    (hfc : FaceCover Cat K s)
    (keyed : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ q < s.program.length,
      TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fx))
        (if fx = 0 then Cat.ports s.program tB else Cat.ports s.program tD) (Cat.flatAddr s.program q))
    (hcrK : ∀ κ p, (κ, p) ∈ Record.crossingItems s → κ ∈ ps.map Prod.fst)
    (hinvK : ∀ κ v, (κ, v) ∈ Record.crossingInvs s → κ ∈ ps.map Prod.fst)
    (hrd : Record.readoutItems s = [])
    (hcodes : ∀ fx fx', (fx = 0 ∨ fx = 1) → (fx' = 0 ∨ fx' = 1) →
      ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (hroots : ∀ p ∈ Record.itemNodes s, ∃ p₀ ∈ s.exprs.flatMap ENode.portRoots, ProgReach s.program p₀ p)
    (hr : PlusRunInvW Cat K s) {n : ℕ} (hn : n ≤ s.program.length) :
    Record.OldOccs Cat K n s r' := by
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, hfa⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hf
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨-, -, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  obtain ⟨hvt, hst⟩ : r'.vertexTrees = [] ∧ r'.stretches = [] := by
    rcases hcase with ⟨-, -, hv, hs, -⟩ | ⟨hf', -⟩
    · exact ⟨hv, hs⟩
    · rw [hf] at hf'; cases hf'
  have htrees : r'.trees = [] := by
    show r'.vertexTrees.map Prod.snd ++ r'.stretches.flatMap (fun s => s.2.map Prod.snd) = []
    rw [hvt, hst]; rfl
  have hcr' : Record.crossingItems r' = [] := by unfold Record.crossingItems; rw [htrees]; rfl
  have hrd' : Record.readoutItems r' = [] := by unfold Record.readoutItems; rw [htrees]; rfl
  have hinv' : Record.crossingInvs r' = [] := by unfold Record.crossingInvs; rw [htrees]; rfl
  have hall' : r'.allItems = [] := by unfold Record.allItems; rw [hfa]; rfl
  have hRp : r'.program = s.program := hp.symm
  have hRe : r'.exprs = s.exprs := he.symm
  have hext : (r.slRf₄F ops scale d N N').1.Extends s :=
    ⟨⟨[], by rw [hp, hp', List.append_nil]⟩, ⟨[], by rw [he, he', List.append_nil]⟩⟩
  have hi₀ : sbItemsLen (r.slRf₃ ops scale d N).1.program ([] ++ []) =
      slRetI₀ (r.slTh₀ d) (r.slTh₀ d).contour 0 (r.slRf₃ ops scale d N) := by
    simp [sbItemsLen, slRetI₀]
  refine Record.slRetire_oldOccs (fB := 0) (fD := 1) (ZW := []) (ZD := []) (mF := 0) (φ := id) ops scale
    (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none
    (r.slRf₃ ops scale d N) htr hext hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD hps hnVp hcr
    (fun x hx => by simp at hx) (fun x hx => by simp at hx) hi₀
    (by simpa using htB) (by simpa using htD) (by decide) hcu hinv hcrl
    (fun κ p p' d' _ h => by rw [hrd] at h; simp at h) hkeys hinvC (by simpa using hnd) hfc keyed
    (fun fx hfx q hq => by simpa using tgtCov fx hfx q hq) hRp hRe
    (by rw [hfa]; simp) (by unfold Record.faceContent; rw [hfa]; rfl) (by rw [hfa]; rfl) ?kept
    (fun f hf₁ => by rw [hfa] at hf₁; simp at hf₁; subst hf₁; rw [hflen]; decide) rfl
    (fun f _ f' _ h => h) (fun f hf₁ => by rw [hfa] at hf₁; simp at hf₁; subst hf₁; decide)
    (fun g hg hg1 => ⟨0, by rw [hfa]; simp, by rw [hflen] at hg; show 0 = g; omega⟩)
    (fun f hf₁ hf0 => by rw [hfa] at hf₁; simp at hf₁; exact absurd hf₁ hf0)
    (fun f hf₁ hf0 => by rw [hfa] at hf₁; simp at hf₁; exact absurd hf₁ hf0)
    (fun κ _ => ⟨fun p => by rw [hcr']; simp, fun p d' => by rw [hrd']; simp⟩)
    (fun κ _ p d' => by rw [hrd]; simp)
    (fun f hf₁ j κ c k _ _ => by rw [hflen] at hf₁; omega) hcodes
    (fun f _ e _ => ⟨congrFun (markerLeaf_congr_sw (Cat := Cat) hRp hRe) e,
      congrFun (markerAux_congr_sw (Cat := Cat) (K := K) hRp hRe) e,
      by rw [runStarts_congr_sw (Cat := Cat) (K := K) hRp hRe]⟩)
    ?shared (Record.slFinal_lastMerge ops test scale hop hf hN hN' htr hp he hflen hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD
      hps hnVp hcr htB htD hcu hinv hcrl hkeys hinvC hnd hfc keyed tgtCov hcrK hinvK hrd hcodes hroots hr) hn
  case kept =>
    intro κ hκ
    have hn : ∀ v, (κ, v) ∉ Record.crossingInvs s := fun v h => hκ (hinvK κ v h)
    refine ⟨hRp, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
    · rw [hcr']; simp only [List.not_mem_nil, false_iff]; exact fun h => hκ (hcrK κ p h)
    · rw [hrd', hrd]
    · rw [sideDual_of_none (lookup_none_of_keys hn) c]
      exact sideDual_of_none (by rw [hinv']; rfl) c
  case shared =>
    intro q _ _
    refine sharedLeaf_congr_roots (by rw [hRp]) fun _ => ?_
    have hroots' : Record.roots r' = r'.exprs.flatMap ENode.portRoots := by
      unfold Record.roots Record.itemNodes; rw [hall', hcr', hrd']; rfl
    rw [hroots', hRp, hRe]
    constructor
    · rintro ⟨p, hp₀, hr₀⟩
      exact ⟨p, List.mem_append_right _ hp₀, hr₀⟩
    · rintro ⟨p, hp₀, hr₀⟩
      rcases List.mem_append.mp hp₀ with hi | hi
      · obtain ⟨p₀, hp₀', hr₁⟩ := hroots p hi
        exact ⟨p₀, hp₀', ProgReach.trans hr₁ hr₀⟩
      · exact ⟨p, hi, hr₀⟩


end Last

end SymPlGH.Paper.Section14Record
