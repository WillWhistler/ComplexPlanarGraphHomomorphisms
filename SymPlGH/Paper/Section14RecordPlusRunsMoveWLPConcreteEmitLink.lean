module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkSomeL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkSomeR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkNone
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNone
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteWrap

/-!
# The emission keeps the runs of the diagram (Lemma 14.11, Lemma 14.40)

Along the move for one term at an unshaded doubled leaf, the record `Record.wlpTrackEmit` with the emitted vector
transfers the runs of the record `Record.wlpTrackPre` with the rotated face beyond, and has the facts of the row
(`Record.wlpTrackEmit_link`). Without an exposed wire on the side of the hub the two records have the same diagram
(`Record.wlpTrackEmit_same_none`). With an exposed wire `m` the emitted vector has one of four shapes, after the
side of the hub and the presence of the other wire: `Record.wlpTrackEmit_runLink_someL`,
`Record.wlpTrackEmit_runLink_someR`, `Record.wlpTrackEmit_link_noneL` and `Record.wlpTrackEmit_link_noneR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem WlpExt.exprs_length_le {s s' : Record} (h : WlpExt s s') : s.exprs.length ≤ s'.exprs.length := by
  obtain ⟨-, me, hme⟩ := h
  rw [hme, List.length_append]; omega

section Shapes

variable {Kt' : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ)

/-- The emission with another wire writes nine nodes. -/
theorem emitStep_exprs_length_some {side : Bool} {s : Record} {f : BVForm} {m a : ℕ}
    (hm : f.sideWire side = some m) (ha : f.sideWire (!side) = some a) :
    (emitStep ops cT side s f).1.exprs.length = s.exprs.length + 9 := by
  unfold emitStep; rw [hm, ha]
  simp only [Record.pushExprs_exprs', List.length_append]
  cases side <;> simp [emitNodes]

end Shapes

/-- **The emission keeps the runs of the diagram and has the facts of the row** (see the head of the file). -/
theorem Record.wlpTrackEmit_link
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFl : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) (hFR : Cat.FlatReach)
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r') :
    Record.RunLink Cat K (r.wlpTrackPre ops cT dT d r') (r.wlpTrackEmit ops cT dT d r') ∧
      Record.WrapFacts Cat K (r.wlpTrackEmit ops cT dT d r') := by
  obtain ⟨-, WP, -, hPr, hPc, -, hmA, hhub, -, hFA, hxR, -, -, WE⟩ :=
    Record.wlpTrackEmit_facts ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ H hP hFC hcov'
  refine ⟨?_, WE⟩
  obtain ⟨hp, he, -, -, -⟩ := Record.wlpTrackPre_basics ops cT dT r r' d
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  have hx2 : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' :=
    (leafRun_wlpExt ops cT r d).trans hxR
  have hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 r' :=
    wlpStepDead_wlpExt_pre ops (leafEmission ops cT dT) H.step
  have hFA' : ∃ R, R.program = r'.program ∧ R.exprs = r'.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map := by
    obtain ⟨R, h1, h2, h3, h4, h5⟩ := hFA
    exact ⟨R, h1.trans hp, h2.trans he, h3, h4, h5⟩
  obtain ⟨hJ1, hJ2, hJ3, hJ4⟩ := Record.leafAligned_codes ops cT dT htr hCat hNew hK hinj hWL hOW hSp hrot hnil happ
    H hP hcov' hp he
  have hfree := Record.wlp_contents_free H.stage.contentsFree hF
  have hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d := hF.bigon_ne_beyond.symm
  have hbl' : r.wlpBeyondIdx d < r.faces.length := hF.beyond_lt
  have hrex : r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length := (leafAligned_wlpExt ops r d).exprs_length_le
  have hbe : (r.wlpFormBeyond d).node = Record.faceContent r (r.wlpBeyondIdx d) := by
    rw [Record.wlpFormBeyond_node]; unfold Record.faceContent; rw [hF.beyond_eq]
  have hlr := (leafRun_wlpExt_r ops cT r d).exprs_length_le
  have hpre : ∀ side, r.hubSide d = side → ∀ k, (emitStep ops cT side (r.leafAligned ops d).1
      (r.leafAligned ops d).2).1.exprs.length = (r.leafAligned ops d).1.exprs.length + k →
      r.wlpPre d ≠ [] → ∃ c, (r.wlpTrackPre ops cT dT d r').exprs[r.wlpPreNode ops cT dT d]? =
        some (.rotate (Record.faceContent r (r.wlpBeyondIdx d)) c) ∧
        (r.leafAligned ops d).1.exprs.length + k + 3 < r.wlpPreNode ops cT dT d := by
    intro side hsd k hk hne
    have hA := leafRun_wlpExt ops cT r d
    rw [hsd] at hA
    obtain ⟨c, hc, hle⟩ := Record.wlpPreNode_facts ops cT dT hx hne hbe hA hlr
    rw [hk] at hle
    exact ⟨c, by rw [he]; exact hc, by omega⟩
  cases hsd : r.hubSide d with
  | false =>
    have hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' := by
      rw [hsd] at hx2; exact hx2
    cases hmw : (r.leafAligned ops d).2.sideWire false with
    | none => exact .same (Record.wlpTrackEmit_same_none ops cT dT (by rw [hsd]; exact hmw) hF hPr hPc)
    | some m =>
      cases haw : (r.leafAligned ops d).2.sideWire true with
      | some a =>
        have hpre' := hpre false hsd 9 (emitStep_exprs_length_some ops cT hmw haw)
        exact Record.wlpTrackEmit_runLink_someL ops cT dT htr hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hrex hJ1 hJ2 hJ3 hJ4 hfree
          (fun hne => let ⟨c, h1, h2⟩ := hpre' hne; ⟨c, h1, by omega⟩)
      | none =>
        exact Record.wlpTrackEmit_link_noneL ops cT dT hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hJ1 hJ2 hJ3 hfree
  | true =>
    have hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' := by
      rw [hsd] at hx2; exact hx2
    cases hmw : (r.leafAligned ops d).2.sideWire true with
    | none => exact .same (Record.wlpTrackEmit_same_none ops cT dT (by rw [hsd]; exact hmw) hF hPr hPc)
    | some m =>
      cases haw : (r.leafAligned ops d).2.sideWire false with
      | some a =>
        have hpre' := hpre true hsd 9 (emitStep_exprs_length_some ops cT hmw haw)
        exact Record.wlpTrackEmit_runLink_someR ops cT dT htr hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hrex hJ1 hJ2 hJ3 hJ4 hfree
          (fun hne => let ⟨c, h1, h2⟩ := hpre' hne; ⟨c, h1, by omega⟩)
      | none =>
        exact Record.wlpTrackEmit_link_noneR ops cT dT hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hJ1 hJ2 hJ3 hfree

end SymPlGH.Paper.Section14Record
