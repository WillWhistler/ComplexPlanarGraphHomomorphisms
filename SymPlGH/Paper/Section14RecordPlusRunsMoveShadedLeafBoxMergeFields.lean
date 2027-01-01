module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedGood
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeReading
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordMoveShadedLeafAt

/-!
# The runs of the shaded doubled leaf: the facts of the merge at the record after the box (proof of Lemma 14.23)

Away from the final digon, at the record after the box (`Record.slBoxRec`) with the program and the expressions of
the move:

* the nodes of the fresh crossings are ports of the closings of the block (`Record.slBoxMerge_roots`), and the nodes
  of the removed crossings of the hub are ports of their closings, or reached from the duals written for them
  (`slStubCloses_roots`, `Record.slBoxMerge_stubRoots`);
* the removed crossings of the hub close at their sides in the merged reading `M' C_r S_h`, since they stand in
  blocks there (`sl_close_blocks`) and are crossings after the box (`Record.slBoxMerge_closes`);
* a node written after the content before the closings occurs in no content of a face and at no port of `W` or of
  the box face: every content is a node of the expressions of the rotated content of `W` or of the regrouped box,
  both on a program below the node (`Record.slBoxMerge_absent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The closings of the removed crossings use their nodes as ports**, or the duals written for them. -/
theorem slStubCloses_roots : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm) (R : Record),
    (slStubCloses l its rf).1.Extends R →
    ∀ e ∈ l, ∃ p₀ ∈ R.exprs.flatMap ENode.portRoots, ProgReach R.program p₀ e.2.1
  | [], _, _, _, _, e, he => by simp at he
  | (key, p, inv) :: rest, its, rf, R, hR, e, he => by
    set i := slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
      ({ rf.1 with program := rf.1.program } : Record).slItemFlag it) with hi
    set qn := slNearNode rf.1.program p inv with hqn
    set rf' := closeStep i qn.1 ({ rf.1 with program := qn.2 }, rf.2) with hrf'
    have hrw : slStubCloses ((key, p, inv) :: rest) its rf =
        slStubCloses rest (its.filter fun it => decide (it.key ≠ key)) rf' := rfl
    rw [hrw] at hR
    rcases List.mem_cons.mp he with rfl | he
    · have hR' : rf'.1.Extends R := slExt_trans (slStubCloses_ext rest _ rf') hR
      have hmem : ENode.close rf.2.node i qn.1 ∈ rf'.1.exprs := by
        rw [hrf']
        simp [closeStep, Record.pushExprs_eq_with']
      obtain ⟨⟨more, hm⟩, ⟨new, hn⟩⟩ := hR'
      refine ⟨qn.1, List.mem_flatMap.mpr ⟨_, by rw [hn]; exact List.mem_append_left _ hmem, by
        simp [ENode.portRoots]⟩, ?_⟩
      have hp' : rf'.1.program = qn.2 := by rw [hrf']; simp [closeStep, Record.pushExprs_eq_with']
      cases inv
      · show ProgReach R.program rf.1.program.length p
        refine ProgReach.dual (a := p) ?_ (ProgReach.refl p)
        rw [hm, hp', hqn]
        simp [slNearNode, List.getD_eq_getElem?_getD]
      · show ProgReach R.program p p
        exact ProgReach.refl p
    · exact slStubCloses_roots rest _ rf' R hR e he

namespace Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (test : Bool × RTree × WordProgram → Option ℕ)

set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale r' d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale r' d N
set_option hygiene false in
local notation "WF" => Section14Record.faceOf r (r.graph.L d)

/-- The merged content of the move extends to the record after the box. -/
theorem slCl_ext_box {r r' : Record} {d N : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = false) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slCl ops scale d N).1.Extends (SB) := by
  obtain ⟨N', hN', hp, he, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hfin
  rw [hN] at hN'; cases hN'
  exact ⟨⟨[], by rw [List.append_nil]; exact hp⟩, ⟨[], by rw [List.append_nil]; exact he⟩⟩

/-- **The nodes of the fresh crossings are ports of the expressions after the box**, away from the final digon. -/
theorem slBoxMerge_roots {r r' : Record} {d N : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = false) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∀ x ∈ PS, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ x.2 := by
  intro x hx
  have hq := slBoxPs_snd_mem ops scale hx
  have h3 : (r.slRf₃ ops scale d N) = slCloseItems (slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d))
      ((r.slNV ops scale d N).1.map fun q => (q, true))
      (slRotItems ops ((r.slNV ops scale d N).1.map fun q => (q, true))
        (slRetJ ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
          (some (r.slCfine d)) (r.slRf₂ ops d))) := slRetire_eq ops scale _ _ _ _ _ _ _ _ _
  obtain ⟨e, he, hr⟩ := slCloseItems_ports_ex _ _ (slRotItems ops ((r.slNV ops scale d N).1.map fun q => (q, true))
    (slRetJ ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
      (some (r.slCfine d)) (r.slRf₂ ops d))) (x.2, true) (List.mem_map_of_mem (f := fun q => (q, true)) hq) rfl
  rw [← h3] at he
  have hext : (r.slRf₃ ops scale d N).1.Extends (SB) :=
    slExt_trans (slRotItems_extends ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N))
      (slExt_trans (slStubCloses_ext (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N))
        (slCl_ext_box ops scale test hop hfin hN))
  obtain ⟨-, ⟨n, hn⟩⟩ := hext
  exact ⟨x.2, List.mem_flatMap.mpr ⟨e, by rw [hn]; exact List.mem_append_left _ he, hr⟩, ProgReach.refl _⟩

/-- **The nodes of the removed crossings of the hub are reached from the expressions after the box.** -/
theorem slBoxMerge_stubRoots {r r' : Record} {d N : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = false) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∀ e ∈ r.slStubsH d, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ e.2.1 :=
  slStubCloses_roots (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N) (SB)
    (slCl_ext_box ops scale test hop hfin hN)

/-- **A node written after the content before the closings occurs in no content after the box and at no port of
`W` or of the box face.** -/
theorem slBoxMerge_absent {r r' : Record} {d N : ℕ}
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hI : RunInv K r) (hWE : SLWEnds r d)
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hEB : r'.ExprsBackward) (hcov : (SB).Covered Cat K) :
    (∀ q, (r.slRf₄ ops scale d N).1.program.length ≤ q → q < (SB).program.length →
      ∀ f < (SB).faces.length, ∀ X,
        ¬ OccAt (Cat.plusProgram (SB).program) (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) f))
          (Cat.flatAddr (SB).program q) X) ∧
    (∀ tB tD, Record.FaceTrack K (SB) WF (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) tB →
      Record.FaceTrack K (SB) r.faces.length (r.slBoxCr d ++ (slNearIts (PS)).reverse) tD →
      ∀ q, (r.slRf₄ ops scale d N).1.program.length ≤ q → q < (SB).program.length →
        ∀ w ∈ Cat.ports (SB).program tB ++ Cat.ports (SB).program tD,
          portOccs (Cat.plusProgram (SB).program) (Cat.flatAddr (SB).program q) w = []) := by
  have hW := hWE.W_lt
  have hback : (SB).ExprsBackward := hEB
  -- the two programs before the closings
  have X₂ : (r.slRf₂ ops d).1.Extends (r.slBoxR ops scale d N).1 := slBoxR_ext_rf₂ ops scale r d N
  have XB : (r.slBoxR ops scale d N).1.Extends (SB) := by
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := slBoxR_ext_out ops scale test hop hN
    exact ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have X₂B : (r.slRf₂ ops d).1.Extends (SB) := slExt_trans X₂ XB
  have hB3 := (slRetBox_ext_retire ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
    (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)).1
  have h34 := slRotItems_extends ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)
  have hlB : (r.slBoxR ops scale d N).1.program.length ≤ (r.slRf₄ ops scale d N).1.program.length :=
    le_trans hB3.programLength_le h34.programLength_le
  have hl2 : (r.slRf₂ ops d).1.program.length ≤ (r.slRf₄ ops scale d N).1.program.length :=
    le_trans X₂.programLength_le hlB
  have g₂ := slRf₂_good ops hI d
  have gB := slBoxR_good ops scale hI d N
  -- the contents of the faces after the box
  have hcont : ∀ f < (SB).faces.length,
      (Record.faceContent (SB) f < (r.slRf₂ ops d).1.exprs.length) ∨
      Record.faceContent (SB) f = (r.slBoxR ops scale d N).2.node := by
    intro f hf
    rw [slBoxRec_faces_length] at hf
    by_cases hfW : f = WF
    · left; rw [hfW, slBoxRec_content_W ops scale r r' d N hW]; exact slRf₂_node_lt ops hI hWE
    by_cases hfD : f = r.faces.length
    · right; rw [hfD, slBoxRec_content_box]
    · left
      have hfr : f < r.faces.length := by omega
      have e : Record.faceContent (SB) f = Record.faceContent r f := by
        unfold Record.faceContent
        rw [slBoxRec_getD_O ops scale r r' d N hfW hfr]
        show ((r.slPreBox ops r' d).faces.getD f ([], [], 0)).2.2 = _
        rw [slPreBox_getD_O ops r r' d hfW]
        exact Record.slRrE_faceContent f
      rw [e]; exact faceContent_r_lt ops hI d hfr
  have hnD : (r.slBoxR ops scale d N).2.node < (r.slBoxR ops scale d N).1.exprs.length :=
    slRetBox_node_lt ops scale _ _ _ _ _ _ _ _
  refine ⟨fun q hq hq' f hf X => ?_, fun tB tD htB htD q hq hq' w hw => ?_⟩
  · rcases hcont f hf with h | h
    · exact (Record.absent_of_prefix hCat hNew hK g₂ X₂B hback hcov h (by omega) hq').1 X
    · rw [h]; exact (Record.absent_of_prefix hCat hNew hK gB XB hback hcov hnD (by omega) hq').1 X
  · rcases List.mem_append.mp hw with hw | hw
    · have hc : Record.faceContent (SB) WF < (r.slRf₂ ops d).1.exprs.length := by
        rw [slBoxRec_content_W ops scale r r' d N hW]; exact slRf₂_node_lt ops hI hWE
      exact (Record.absent_of_prefix hCat hNew hK g₂ X₂B hback hcov hc (by omega) hq').2 _ htB.legs w
        (by simpa using hw)
    · have hc : Record.faceContent (SB) r.faces.length = (r.slBoxR ops scale d N).2.node :=
        slBoxRec_content_box ops scale r r' d N
      have hl := htD.legs
      rw [hc] at hl
      exact (Record.absent_of_prefix hCat hNew hK gB XB hback hcov hnD (by omega) hq').2 _ hl w
        (by simpa using hw)

end Record

section Closes

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale r' d N

/-- **The removed crossings of the hub close at their sides in the merged reading after the box.** -/
theorem Record.slBoxMerge_closes (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {x : Input D} {r r' : Record} {d N : ℕ}
    (hH : Holds D K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (hop : shadedLeafOpAt ops test scale r d = some r') :
    SbMergeCloses (SB) (r.slStubsH d) (r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d) := by
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, hAt, -⟩ := slAt_of_holds D hH ha (.inl hfin)
  have hI := hAt.run
  have h := slShape_of_denotes hAt.den hAt.uinv hI ha
  have hcnt := sl_hub_counts hAt.den hAt.uinv ha
  have hFS := slFaceShape_of_denotes hAt.den hAt.uinv hI ha hfin
  have hU := sl_sbE_gone hAt.den hAt.uinv ha
  have hfresh := Record.slBoxTrees₀_fresh ops scale r r' d N
  have hblk := sl_close_blocks ops test scale hAt.den hAt.uinv hI hAt.stageInv ha hfin hop
  have hkeys := Record.slBoxMerge_keys ops scale r' N hI h hU hfin hcnt hfresh
  have hnd : ((r.slStubsH d).map Prod.fst).Nodup := (List.nodup_append.mp hkeys).2.1
  have hcr : ∀ e ∈ r.slStubsH d, (e.1, e.2.1) ∈ Record.crossingItems (SB) := by
    intro e he
    have hp := Record.slStubsH_post hI h he
    have hnf := Record.slPost_cross_notFresh ops scale r' N hI h hU hfin hcnt hfresh hp
    exact (Record.mem_crossingItems_iff_sb _ _ _).mpr
      ⟨e.2.2, (Record.slBox_cross_post ops scale r' N hI h hU hfin hcnt _ hnf).mpr hp⟩
  rw [Record.slBox_reading hI h hFS]
  exact sbMergeCloses_of_blocks _ _ _ hnd hcr hblk

end Closes

end SymPlGH.Paper.Section14Record
