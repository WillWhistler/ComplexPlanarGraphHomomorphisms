module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodesPre

/-!
# The codes after the emission on the left side of the hub (Lemma 14.40)

On the left side of the hub with another wire, the markers of the faces of `Record.wlpTrackEmit` carry distinct
codes (`Record.wlpTrackEmit_codes_someL`): those of the faces before were distinct, the emitted vector carries the
codes of the base vector, of the gathering map and of the aligned map, distinct among themselves, and none of them is
the code of a marker of another face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section CodesL

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The codes after the emission on the left side of the hub with another wire** (see the head of the file). -/
theorem Record.wlpTrackEmit_codes_someL (htr : Cat.TransColour) {r F : Record} {d m a : ℕ}
    {U : Option (ℕ × ℕ × Bool)} {letters' : List ℕ} {kH kG : Fin P.R.signature.coupons}
    (hside : r.hubSide d = false)
    (hm : (r.leafAligned ops d).2.sideWire false = some m) (ha : (r.leafAligned ops d).2.sideWire true = some a)
    (hF : LeafFaces r d U) (hS : StageInv K letters' r)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F)) (hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward)
    (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F))
    (hrex : r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length)
    (hkH : Cat.fixed (ops.holdTag true a) (legWord F.program [(r.leafAligned ops d).1.program.length + 2])
      (legWord F.program [(r.leafAligned ops d).1.program.length + 2]) = some kH)
    (hkG : Cat.fixed (ops.baseTag a) (legWord F.program [])
      (legWord F.program [(r.leafAligned ops d).1.program.length + 2]) = some kG)
    (hJ1 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      e.2.1 = e'.2.1 → e = e')
    (hJ2 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)),
      e.2.1 ≠ e'.2.1)
    (hJ4 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      (legOfCode e.2.1).1 < (r.leafAligned ops d).1.exprs.length)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node)
    (hpre : r.wlpPre d ≠ [] → ∃ k, (r.wlpTrackPre ops cT dT d F).exprs[r.wlpPreNode ops cT dT d]? =
      some (.rotate (Record.faceContent r (r.wlpBeyondIdx d)) k) ∧
        (r.leafAligned ops d).1.exprs.length + 7 < r.wlpPreNode ops cT dT d) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F)
        (Record.faceContent (r.wlpTrackEmit ops cT dT d F) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F)
        (Record.faceContent (r.wlpTrackEmit ops cT dT d F) f')) →
      f < (r.wlpTrackEmit ops cT dT d F).faces.length → f' < (r.wlpTrackEmit ops cT dT d F).faces.length →
      e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  obtain ⟨hp, he, -, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, -, -, -, -⟩ := emitL_nodes ops cT hm ha hEF
  rw [← he] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [← hp] at hkH hkG
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  obtain ⟨kH', kG', hkH', hkG', hET⟩ := emitSomeL_tagged (K := K) hE e0 e1 e2 e3 e4 (by omega) e5 e6 e7 e8
  rw [hkH] at hkH'; rw [hkG] at hkG'
  cases hkH'; cases hkG'
  rw [Record.wlpTrackEmit_eq]
  refine Record.swapRec_codes hfi hr.codes ?_ ?_
  · rw [Record.wlpEmitNode_someL ops cT hside hm ha, hET]
    exact emitL_codes_inj hJ1 hJ4
  · rw [Record.wlpEmitNode_someL ops cT hside hm ha, hET]
    exact emitL_codes_other
      (Record.wlpTrackPre_codes_aligned ops cT dT hbb hbl hJ2 hJ3 hfree)
      (Record.wlpTrackPre_codes_low ops cT dT htr hS hbb hbl hE.cov hB (by omega)
        (by have := lt_of_getElem?_eq_some e8; omega) hpre)

/-- **The other faces of the move have contents other than the bigon's**, as no two faces share a content node. -/
theorem Record.wlp_contents_free {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hC : r.ContentsFree)
    (hF : LeafFaces r d U) :
    ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node := by
  intro f hf hne heq
  have hbl : r.wlpBigonIdx d < r.faces.length := faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hfw : r.faceWith d = r.faces.getD (r.wlpBigonIdx d) ([], [], 0) := faceWith_eq_getD r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hnode : (r.bigonForm d).node = (r.faceWith d).2.2 := by
    unfold Record.bigonForm
    cases h : r.forms.find? (fun h => decide (h.node = (r.faceWith d).2.2)) with
    | none => rfl
    | some fm => simpa using List.find?_some h
  rw [hnode, hfw] at heq
  unfold Record.faceContent at heq
  rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hbl] at heq
  have hnd := hC.1
  have h1 : (r.faces.map fun f => f.2.2)[f]'(by simpa using hf) =
      (r.faces.map fun f => f.2.2)[r.wlpBigonIdx d]'(by simpa using hbl) := by simpa using heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp h1)

/-- **The rotated content of the face beyond**: a rotation of the old content, after the emitted vector. -/
theorem Record.wlpPreNode_facts {r F : Record} {d : ℕ} {side : Bool}
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hne : r.wlpPre d ≠ []) {c : ℕ} (hbe : (r.wlpFormBeyond d).node = c)
    (hA : WlpExt (emitStep ops cT side (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 (r.leafRun ops cT d).1)
    (hlr : r.exprs.length ≤ (r.leafRun ops cT d).1.exprs.length) :
    ∃ k, F.exprs[r.wlpPreNode ops cT dT d]? = some (.rotate c k) ∧
      (emitStep ops cT side (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.exprs.length + 4 ≤
        r.wlpPreNode ops cT dT d := by
  obtain ⟨x, l, hxl⟩ : ∃ x l, (r.wlpPre d).map r.wlpItemPair = x :: l := by
    cases h : (r.wlpPre d).map r.wlpItemPair with
    | nil => exact absurd (List.map_eq_nil_iff.mp h) hne
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) x l
  have hpn : r.wlpPreNode ops cT dT d = (r.wlpTrackS₀ ops cT dT d).exprs.length + 4 := by
    unfold Record.wlpPreNode; rw [hxl]; exact hnode
  obtain ⟨-, ⟨me, hme⟩⟩ := hx
  rw [hxl] at hme
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨(itemsString (r.wlpTrackS₀ ops cT dT d).program (x :: l)).length, ?_, ?_⟩
  · rw [hpn, getElem?_of_append hme hlt, hget, hbe]
  · obtain ⟨-, ⟨me', hme'⟩⟩ := hA
    have h1 : (r.wlpTrackS₀ ops cT dT d).exprs.length = (r.leafRun ops cT d).1.exprs.length := by
      show (r.exprs ++ (leafEmission ops cT dT).exprs r d).length = _
      simp only [leafEmission, List.length_append, List.length_drop]
      omega
    rw [hpn, h1, hme', List.length_append]
    omega

end CodesL

end SymPlGH.Paper.Section14Record
