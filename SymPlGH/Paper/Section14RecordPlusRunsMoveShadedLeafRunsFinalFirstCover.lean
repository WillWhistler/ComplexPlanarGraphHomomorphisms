module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverEnds
public import SymPlGH.Paper.Section14RecordPlusRunsSlotOccTensor
public import SymPlGH.Paper.Section14RecordPlusRunsClosedPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeItems
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredFaces

/-!
# The final digon: the cover of the face after the first retirement (Lemma 14.9(b), proof of Lemma 14.23)

After the first retirement of the final digon the record (`Record.slFin₁`) has one face, holding the content left by
the leaf and reading `S_h M' C_r`. Its content is covered (`SLBoxedFacts.cover_fin₁`). When the block `V` of the
closed tree of the leaf is not empty, the content ends in the closing of `V` against its dual and reads the ports of
its target items by identity leaves (`SLPortsEnd.retire`); the row of the retirement (`Record.slRetire_row`) has the
target items read `S_h M' C_r`, so the reading has as many letters as the ports. When `V` is empty there are no fresh
crossings, the content is the juxtaposition of the content of `W` and the box, the record keeps the crossings, the
readout leaves and the passages of the record after the box, and the cover of the two faces of the record after the
box goes over to the two factors (`Record.SlotOcc.tensorLeft`, `Record.SlotOcc.tensorRight`).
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

/-- With no fresh crossings, the record after the first retirement has the crossings, the readout leaves and the
passages of the record after the box. -/
theorem slFin₁_sideAgree (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record) (d N : ℕ)
    (hps : PS = []) (κ : ℕ) : Record.SideAgree (SB) (R1) κ := by
  have hinv : Record.crossingInvs (R1) = Record.crossingInvs (SB) := by
    rw [slBoxRec_invs, slFin₁_invs, hps]; rfl
  refine ⟨rfl, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
  · rw [slBoxRec_cross_iff, hps]; simp
  · rw [slBoxRec_read_fin]
  · unfold Record.sideDual; rw [hinv]

theorem slFin₁_readingSlots (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record) (d N : ℕ) :
    Record.readingSlots Cat (R1) 0 =
      Record.itemSlots Cat (SB) ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) := by
  rw [readingSlots_eq_itemSlots]
  show Record.itemSlots Cat (R1) (Record.faceReading (_, [r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d], _)) = _
  rw [faceReading_single, List.append_assoc]
  exact itemSlots_congr Cat fun it _ => by rw [itemLen_of_program Cat (show (R1).program = (SB).program from rfl)]

set_option maxHeartbeats 1000000 in
/-- **The face after the first retirement of the final digon is covered** (see the head of the file). -/
theorem SLBoxedFacts.cover_fin₁ {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} {r r' : Record}
    {d N : ℕ} (H : SLBoxedFacts Cat K ops scale r r' d N) (hflen : r.faces.length = 1)
    (hW0 : Section14Record.faceOf r (r.graph.L d) = 0) (hF : Cat.FlatCat) : FaceCover Cat K (R1) := by
  obtain ⟨tB, htB⟩ := H.trackW
  obtain ⟨tD, htD⟩ := H.trackD
  have hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length := by rw [hW0, hflen]; decide
  have hlenS : (SB).faces.length = 2 := by rw [Record.slBoxRec_faces_length, hflen]
  have hRp : (R1).program = (SB).program := rfl
  have hRe : (R1).exprs = (SB).exprs := rfl
  have hcB : Record.faceContent (SB) 0 = (r.slRf₂ ops d).2.node := by
    rw [← hW0]; exact Record.slBoxRec_content_W ops scale r r' d N hWlt
  have hcD : Record.faceContent (SB) 1 = (BOX).2.node := by
    have := Record.slBoxRec_content_box ops scale r r' d N
    rw [hflen] at this; exact this
  have hc1 : Record.faceContent (R1) 0 = (r.slRf₃ ops scale d N).2.node := rfl
  intro f hf t ht
  have hf0 : f = 0 := by change f < 1 at hf; omega
  subst hf0
  rw [hc1, exprLegs_congr_fc (K := K) hRp hRe] at ht
  obtain ⟨xB, hxB⟩ := Record.plusAt_some H.wordsListed H.oldWords H.typed H.covered htB.legs
  obtain ⟨xD, hxD⟩ := Record.plusAt_some H.wordsListed H.oldWords H.typed H.covered htD.legs
  have eB := nodeTagged_of_plusAt Cat K hxB
  have eD := nodeTagged_of_plusAt Cat K hxD
  by_cases hV : r.slV d = []
  · -- no fresh crossings: the content is the juxtaposition of the content of `W` and the box
    have hNV : (NV).1 = [] := by unfold slRetNV; rw [hV]; rfl
    have hps : PS = [] := by
      have := Record.slBoxPs_snd ops scale r r' d N
      exact List.map_eq_nil_iff.mp (this.trans hNV)
    have hRES : r.slRf₃ ops scale d N = slRetJ ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
        (r.slStubs d) (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d) := by
      show slRetire ops scale _ _ _ _ _ _ _ _ _ = _
      rw [slRetire_eq, hNV]; rfl
    have E₂B := slRetBox_ext ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
      (some (r.slCfine d)) (r.slRf₂ ops d)
    obtain ⟨-, -, J₃⟩ := slJuxtStep_expAt (Cat := Cat) (K := K) ops (BOX).2
      (rf := (({ (BOX).1 with program := (NV).2 } : Record), (r.slRf₂ ops d).2))
      (show (r.slRf₂ ops d).2.node < (BOX).1.exprs.length from lt_of_lt_of_le H.n₂ E₂B.length_le) H.nD
    have hext : (slRetJ ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
        (some (r.slCfine d)) (r.slRf₂ ops d)).1.Extends (SB) := by rw [← hRES]; exact H.ext
    have XB : Record.ExpAt Cat K (SB) (r.slRf₂ ops d).2.node xB tB := by rw [← hcB]; exact ⟨hxB, htB.legs⟩
    have XD : Record.ExpAt Cat K (SB) (BOX).2.node xD tD := by rw [← hcD]; exact ⟨hxD, htD.legs⟩
    have hJ : Record.ExpAt Cat K (SB) (r.slRf₃ ops scale d N).2.node (.tensor xB xD) (tB ++ tD) := by
      rw [hRES]; exact J₃ (SB) hext H.typed xB tB xD tD XB XD
    rw [hJ.2] at ht
    obtain rfl : tB ++ tD = t := by
      have := Option.some.inj ht; simp only [Prod.mk.injEq] at this; exact this.2
    have htag : Record.nodeTagged Cat K (R1) (Record.faceContent (R1) 0) = .tensor xB xD := by
      rw [hc1, nodeTagged_congr_fc hRp hRe, nodeTagged_of_plusAt Cat K hJ.1]
    have hside : ∀ q κ c sd, Record.SideOcc Cat (SB) q κ c sd →
        Record.SideOcc Cat (R1) q (id (κ, c, 0)).1 (id (κ, c, 0)).2.1 sd ∧
          ∀ k : ℕ, id (κ, c, k) = ((id (κ, c, 0)).1, (id (κ, c, 0)).2.1, k) :=
      fun q κ c sd hs => ⟨((slFin₁_sideAgree ops scale r r' d N hps κ).sideOcc q c sd).mpr hs, fun _ => rfl⟩
    have h1lt : (1 : ℕ) < (SB).faces.length := by rw [hlenS]; decide
    have c0 := H.cover 0 (by rw [hlenS]; decide) tB htB.legs
    have c1 := H.cover 1 h1lt tD htD.legs
    have L := Record.SlotOcc.tensorLeft (s₀ := SB) (s := R1) (f₀ := 0) (m := 0) id hRp hf hside
      (B := xD) (by rw [htag, eB]) c0
    have Rr := Record.SlotOcc.tensorRight (s₀ := SB) (s := R1) (f₀ := 1) (m := 0) id hRp hf hside
      (A := xB) (by rw [htag, eD]) c1
    have hA := L.append Rr
    rw [List.map_id, List.map_id, eB, eD] at hA
    have hS : Record.readingSlots Cat (R1) 0 = Record.readingSlots Cat (SB) 0 ++ Record.readingSlots Cat (SB) 1 := by
      rw [slFin₁_readingSlots, readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, htB.reading, htD.reading, hps]
      simp only [slFarIts, slNearIts, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]
      rw [itemSlots_append]
    rw [htag, hS, ports_append_sl, tgtL_tensor, tgtL_offset (c := xD), Nat.zero_add, List.map_append, List.map_map]
    rw [List.map_map] at hA
    exact hA
  · -- the content ends in the closing of `V` against its dual
    have hcr : ∀ x ∈ PS, (x.1, x.2) ∈ Record.crossingItems (SB) :=
      fun x hx => (slBoxRec_cross_iff ops scale r r' d N _).mpr (.inr hx)
    obtain ⟨ssV, ssC, v, hrun, hv, -⟩ := Record.slRetire_row (Cat := Cat) ops scale (r.graph.slSide d)
      (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)
      H.ext H.wordsListed H.oldWords H.typed H.covered hF H.backward hcB hcD H.n₂ H.nD htB.legs htD.legs
      (Record.slBoxPs_snd ops scale r r' d N) H.nVp H.keys hcr H.zn H.zk H.i₀
    have hv' : (SB).exprLegs K (r.slRf₃ ops scale d N).2.node = some ([], v) := hv
    rw [hv'] at ht
    obtain rfl : v = t := by
      have := Option.some.inj ht; simp only [Prod.mk.injEq] at this; exact this.2
    have wB : SlotTrack (SB) tB (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) :=
      ⟨htB.words, fun it hit => Record.exprLegs_inProgram K _ H.typed _ _ htB.legs it (List.mem_append_right _ hit)⟩
    have wD : SlotTrack (SB) tD (r.slBoxCr d ++ (slNearIts (PS)).reverse) :=
      ⟨htD.words, fun it hit => Record.exprLegs_inProgram K _ H.typed _ _ htD.legs it (List.mem_append_right _ hit)⟩
    obtain ⟨-, -, -, -, -, hsv⟩ := hrun.spec (wB.append wD)
    obtain ⟨x, hx⟩ := Record.plusAt_some H.wordsListed H.oldWords H.typed H.covered hv'
    have hE : SLPortsEnd Cat K (r.slRf₃ ops scale d N) := SLPortsEnd.retire ops scale _ _ _ _ _ _ _ _ _ hV
    have hPO := hE (SB) H.ext H.typed x v ⟨hx, hv'⟩
    have hlen : (Record.readingSlots Cat (R1) 0).length = Cat.pLen (R1).program (Cat.ports (R1).program v) := by
      rw [slFin₁_readingSlots, ← hsv.pLen_ports]; rfl
    refine slotOcc_of_portsOut (Cat := Cat) (K := K) hf hlen ?_
    rw [hc1, nodeTagged_congr_fc hRp hRe, nodeTagged_of_plusAt Cat K hx]
    exact hPO

end SymPlGH.Paper.Section14Record
