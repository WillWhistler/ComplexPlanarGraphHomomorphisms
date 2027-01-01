module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeSpec

/-!
# The shapes of the merge of a term (Theorem 14.10, `The diagram`)

`wbMerge_shapes`: under the hypotheses of the merge of a term (`WBMergeSpec`), for the cleaning after a move and the
shapes after the visit (`wbVisitOutShape`), the record after the visit has the shape of the two faces of the merge
(`MergeContentShape`) and the shape of its trees (`MergeTreeShape`), as in `wbMergeSpec_mergeCloseRoot`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The shapes of the merge**: the record after the visit, describing the cleaned state after the visit with the
shapes `wbVisitOutShape`, has the shape of the two faces of the merge and of its trees at the dart of the bigon. -/
theorem wbMerge_shapes (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm)
    (hp : st.pieces = [.face ds]) (hoi : OpenInv Kt letters decs PM (st.liftAt c))
    (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ])
    (hD : DenotesE Kt K r nm e ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt)) (hS : StageInv K letters r)
    (vis : Bool) (hvo : wbVisitOutShape Kt vac st c d τ r nm (e d).val vis) :
    MergeContentShape r (e d).val vis ∧ MergeTreeShape r (e d).val vis := by
  set L := st.liftAt c with hL
  obtain ⟨hc, -, basec, -, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hoi
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  have hS' : (L.wbClear Kt d).S = L.S := OState.S_of_base basec
  rw [← hS', ← cnamec] at hxc hyc
  rw [← hS'] at hwc fr₁ fr₂
  obtain ⟨-, hterms⟩ := hexp
  obtain ⟨hB, hA, hgen, -⟩ := hterms τ (List.mem_singleton.mpr rfl)
  obtain ⟨hout, hV, baseV, hdesc, frV₁, frV₂, hwV, -, segB, -⟩ :=
    h.wbMerge_inputs laws wl hc basec hwc hxc hyc fr₁ fr₂ hB hA hgen
  obtain ⟨hx, hy, hF₁, hF₂, heF₂⟩ := hdesc
  have hpL : L.pieces = [.face ds] := hp
  obtain ⟨dsc, hdsc⟩ := wbClear_pieces Kt (st := L) d hpL
  have hpV := wbVisitState_pieces Kt vac (c := L.wbClear Kt d) d (L.wbRecY d).1 (L.wbPsX Kt d) (L.wbPsY Kt d)
    (L.wbPartsY d).2.2 τ hdsc
  have hD' := denotesE_mgPre_wrapped h baseV hV hx hy hF₁ hF₂ heF₂ frV₁ frV₂ hwV segB hpV hD
  obtain ⟨inv₄, dat, -, -, -, -, -⟩ := h.mgPre_spec baseV hV hx hy hF₁ hF₂ heF₂ frV₁ frV₂ hwV segB
  replace hvo : MergeShape r nm (e d).val (r.mgRoot (e d).val vis)
      (SymPlGH.Decision.Even.Open.stackWord (wbVacOut Kt vac st c d τ).2.1)
      (stackFirst (wbVacOut Kt vac st c d τ).2.1)
      ((st.liftAt c).wbVisitDesc Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1
        ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ
        ((st.liftAt c).wbRecX d).1).1 := by
    have h := hvo
    unfold wbVisitOutShape at h
    rw [stackWord_eq_open_mg] at h
    exact h
  have hsup := hV.supply
  have inv' := StateInv.wrapIf deadStrip inv₄
  have dat' := dat.wrapIf deadStrip (deadStrip_mgX_false inv₄ dat) (deadStrip_copy _)
  obtain ⟨hsh, -, -⟩ := merge_shapes_of_state inv' dat' hsup hpV hD' hS vis hvo
  exact ⟨hsh, mergeTreeShape_of_state inv' dat' hsup hpV hD' hS vis hvo⟩

end SymPlGH.Paper.Section14Record
