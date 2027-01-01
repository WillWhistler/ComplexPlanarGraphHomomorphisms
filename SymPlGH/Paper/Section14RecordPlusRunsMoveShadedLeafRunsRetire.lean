module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetireRow

/-!
# The runs of the shaded doubled leaf: the merge of a content with the box of a retired tree (Lemma 14.9(b), proof of
Lemma 14.23)

From a record `s` whose face `fB` holds a content and whose face `fD` holds the regrouped box of a closed tree, to a
record `R` whose merged face holds the retirement of the tree into the content (`slRetire`), reading `ZW ZD`, the
other faces kept and the keys of the crossings of the block closed: the two faces merge into one through the row of
the retirement (`Record.slRetire_row`), the closings closing the crossings of the block against their nodes, and `R`
keeps the runs of the diagram (`Record.slRetire_plusRunInvW`). This is the form of the two merges of the final digon.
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
local notation "BOX" => slRetBox ops scale σ t t₀ N stubs V cf rf
set_option hygiene false in
local notation "NV" => slRetNV ops scale σ t t₀ N stubs V cf rf
set_option hygiene false in
local notation "RES" => slRetire ops scale σ t t₀ N stubs V nX cf rf

/-- **The merge of a content with the box of a retired tree keeps the runs of the diagram** (see the head of the
file). -/
theorem Record.slRetire_plusRunInvW (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (σ : Bool)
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
    (hr : PlusRunInvW Cat K s) : PlusRunInvW Cat K R := by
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
  exact h.plusRunInvW ho hf (fun q hq0 hqR => absurd hqR (by rw [hRp]; omega)) hr

end SymPlGH.Paper.Section14Record
