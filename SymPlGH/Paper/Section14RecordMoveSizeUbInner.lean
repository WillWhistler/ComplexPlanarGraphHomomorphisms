module

public import SymPlGH.Paper.Section14RecordMoveWBClearCore
public import SymPlGH.Paper.Section14RecordMoveSizeUbClear

/-!
# The records between the steps of the clearing of a white bigon (proof of Lemma 14.23)

Under the hypotheses of the clearing of a white bigon on records (`wbClearRec_core`), the records after the first
and the second clearing of a vertex and after the two passes keep the invariants between the stages, and before each
pass the face of the dart has its stored form (`wbClear_inner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem face_form_of_sound {r : Record} (hF : r.FormsSound K Kt) {fi : ℕ} (hfi : fi < r.faces.length) :
    ∃ g ∈ r.forms, g.node = (r.faceGet fi).2.2 := by
  obtain ⟨g, hg, hgn⟩ := hF.2 _ (faceGet_mem hfi)
  exact ⟨g, hg, hgn⟩

/-- **The records between the steps of the clearing of a white bigon.** -/
theorem wbClear_inner
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (laws : KitLaws Kt letters decs) (hrot : ops.rotInv = true) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    {st : OState Dt} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {ds : List Dt} {c d : Dt}
    (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hS : StageInv K letters r)
    (hN : r.TreesNormal) (hF : r.FormsSound K Kt) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d) :
    StageInv K letters (r.clearVertex (e d).val) ∧
      StageInv K letters ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) ∧
      StageInv K letters (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
        (r.graph.Linv (r.graph.R (e d).val)) (e d).val) ∧
      StageInv K letters ((((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
        (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast ops (r.graph.Linv (r.graph.Linv (e d).val))
          (e d).val) ∧
      (∃ g ∈ ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).forms,
        g.node = (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).faceGet
          (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).diskIdx (e d).val)).2.2) ∧
      (∃ g ∈ (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
          (r.graph.Linv (r.graph.R (e d).val)) (e d).val).forms,
        g.node = ((((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
          (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faceGet
          ((((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
            (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val)).2.2) := by
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hdim : K.A.dim = Kt.dim := hD.1
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, -⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hP₂⟩ := wbClears_canon hK PL M laws hu hcl hp spot hoi h hD₀ hS hF hN
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi h hcl
  obtain ⟨_, _, H⟩ :=
    wbPasses_next ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hP₂
  obtain ⟨_, _, hS₄, _, _, _, _, _, hS₃, _, _, hF₃, hi₂, hi₃⟩ := H
  have hgr₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  have hi₂' : (e₂ d).val = (e d).val := he₂ d
  simp only [hi₂', hgr₂] at hS₃ hS₄ hF₃ hi₂ hi₃
  exact ⟨hS₁, hS₂, hS₃, hS₄, face_form_of_sound hF₂ hi₂, face_form_of_sound hF₃ hi₃⟩

end SymPlGH.Paper.Section14Record
