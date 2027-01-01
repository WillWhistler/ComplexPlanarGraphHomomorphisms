module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodesR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodesL

/-!
# The codes after the emission on the right side of the hub (Lemma 14.40)

On the right side of the hub with another wire, the markers of the faces of `Record.wlpTrackEmit` carry distinct
codes (`Record.wlpTrackEmit_codes_someR`), as on the left side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section CodesR

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The codes after the emission on the right side of the hub with another wire** (see the head of the file). -/
theorem Record.wlpTrackEmit_codes_someR (htr : Cat.TransColour) {r F : Record} {d m a : ℕ}
    {U : Option (ℕ × ℕ × Bool)} {letters' : List ℕ} {kH kG : Fin P.R.signature.coupons}
    (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = some a)
    (hF : LeafFaces r d U) (hS : StageInv K letters' r)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F)) (hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward)
    (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F))
    (hrex : r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length)
    (hkH : Cat.fixed (ops.holdTag false a) (legWord F.program [(r.leafAligned ops d).1.program.length + 2])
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
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, -, -, -, -⟩ := emitR_nodes ops cT hm ha hEF
  rw [← he] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [← hp] at hkH hkG
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  obtain ⟨kH', kG', hkH', hkG', hET⟩ := emitSomeR_tagged (K := K) hE e0 e1 e2 e3 e4 (by omega) e5 e6 e7 e8
  rw [hkH] at hkH'; rw [hkG] at hkG'
  cases hkH'; cases hkG'
  rw [Record.wlpTrackEmit_eq]
  refine Record.swapRec_codes hfi hr.codes ?_ ?_
  · rw [Record.wlpEmitNode_someR ops cT hside hm ha, hET]
    exact emitR_codes_inj hJ1 hJ4
  · rw [Record.wlpEmitNode_someR ops cT hside hm ha, hET]
    exact emitR_codes_other
      (Record.wlpTrackPre_codes_aligned ops cT dT hbb hbl hJ2 hJ3 hfree)
      (Record.wlpTrackPre_codes_low ops cT dT htr hS hbb hbl hE.cov hB (by omega)
        (by have := lt_of_getElem?_eq_some e8; omega) hpre)

end CodesR

end SymPlGH.Paper.Section14Record
