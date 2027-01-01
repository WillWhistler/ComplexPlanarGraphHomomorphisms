module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAssembly

/-!
# The runs of the shaded doubled leaf: the box and the merge away from the final digon (Lemma 14.9(b), proof of
Lemma 14.23, Lemma 14.40)

Away from the final digon, the box of the closed tree of the leaf leads from the record before the box to the record
after the box (`SLBoxStage`), and the merge of `W` with the box leads from there to the record after the merge
(`Record.slPostMerge`): the face `W` after the box reads the far sides of the fresh crossings and then `S_h M'`, the box
face reads `C_r` and the near sides of the fresh crossings backwards (the facts `SLBoxedMergeFacts` of the record after
the box), the merged reading is `M' C_r S_h` (`Record.slBox_reading`), and the record after the merge has the faces of
the record after the box other than the two, the crossings, readout leaves and passages of the keys it keeps, and the
nodes of the record after the box (`Record.slBoxMerge_kept`, `Record.slBoxMerge_shared`). So the box and the merge keep
the runs of the diagram (`slBoxMergeStage_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Facts

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale r' d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale r' d N
set_option hygiene false in
local notation "WF" => Section14Record.faceOf r (r.graph.L d)

/-- **The facts of the two faces of the record after the box** that the merge of `W` with the box reads away from the
final digon: the record is typed and covered, `W` reads the far sides of the fresh crossings and then `S_h M'`, the box
face reads `C_r` and the near sides backwards, the fresh crossings are fresh and reached from the expressions, the
removed crossings of the hub close at their sides in `M' C_r S_h` and are reached from the expressions, the items of
the record before the box are keyed, and the nodes past the content before the closings occur in no content and at
no port of the two faces. -/
structure SLBoxedMergeFacts (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record) (d N : ℕ) :
    Prop where
  wordsListed : Cat.WordsListed (SB).program
  oldWords : Cat.OldWords (SB).program
  typed : (SB).WellTyped K
  covered : (SB).Covered Cat K
  backward : Backward (SB).program
  n₂ : (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length
  nD : (r.slBoxR ops scale d N).2.node < (r.slBoxR ops scale d N).1.exprs.length
  nVp : ∀ x ∈ PS, x.2 < (r.slNV ops scale d N).2.length
  zn : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.node < (r.slRf₂ ops d).1.program.length
  zk : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.key ∉ (PS).map Prod.fst
  i₀ : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) = r.slI₀ ops d
  trackW : ∃ tB, Record.FaceTrack K (SB) WF (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) tB
  trackD : ∃ tD, Record.FaceTrack K (SB) r.faces.length (r.slBoxCr d ++ (slNearIts (PS)).reverse) tD
  cu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (SB) → (κ, p') ∈ Record.crossingItems (SB) → p = p'
  crl : ∀ κ p, (κ, p) ∈ Record.crossingItems (SB) → p < (SB).program.length
  disj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (SB) → (κ, p', d') ∈ Record.readoutItems (SB) → False
  preKeyed : ((r.slPreBox ops r' d).allItems.map RItem.vacPair).Nodup
  cover : FaceCover Cat K (SB)
  fresh : ∀ κ ∈ (PS).map Prod.fst, κ ∉ (((r.slBoxTrees₀ d).map Prod.snd ++
    (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys)
  roots : ∀ x ∈ PS, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ x.2
  closes : SbMergeCloses (SB) (r.slStubsH d) (r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d)
  stubRoots : ∀ e ∈ r.slStubsH d, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ e.2.1
  absent : ∀ q, (r.slRf₄ ops scale d N).1.program.length ≤ q → q < (SB).program.length →
    ∀ f < (SB).faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram (SB).program) (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) f))
        (Cat.flatAddr (SB).program q) X
  portsFree : ∀ tB tD, Record.FaceTrack K (SB) WF (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) tB →
    Record.FaceTrack K (SB) r.faces.length (r.slBoxCr d ++ (slNearIts (PS)).reverse) tD →
    ∀ q, (r.slRf₄ ops scale d N).1.program.length ≤ q → q < (SB).program.length →
      ∀ w ∈ Cat.ports (SB).program tB ++ Cat.ports (SB).program tD,
        portOccs (Cat.plusProgram (SB).program) (Cat.flatAddr (SB).program q) w = []

end Facts

section Stage

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the record after the box away from the final digon**, at the records of the run where the move
applies. -/
def SLBoxedMergeFactsNonfinal : Prop :=
  Cat.FlatRename → Cat.FlatNew → K.DetachedLocal → Cat.TransColour → Cat.FlatCat → (∀ ws, Cat.WordsListed ws) →
  (∀ ws, Cat.OldWords ws) → ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r →
    Applies r .shadedLeaf d → PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = false → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      SLBoxedMergeFacts Cat K ops scale r r' d N

variable {D Cat K Kt letters decs PM ops test scale}

set_option maxHeartbeats 4000000 in
/-- **The box and the merge keep the runs of the diagram away from the final digon** (see the head of the file). -/
theorem slBoxMergeStage_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedMergeFactsNonfinal D Cat K Kt letters decs PM ops test scale) :
    SLBoxMergeStage D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N hH ha hPG hRS hNS hFCG hop hH' hcov' hfin hN hpre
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
  refine Record.slMerge_plusRunInvW (fB := Section14Record.faceOf r (r.graph.L d)) (fD := r.faces.length)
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
    Fa.absent (Fa.portsFree tB tD htB htD)
    (Record.slBoxMerge_nodes ops scale N hI h) hbox

end Stage

end SymPlGH.Paper.Section14Record
