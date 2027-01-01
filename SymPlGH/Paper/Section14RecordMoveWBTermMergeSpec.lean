module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeClean
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOut
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInputs
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootCloseInv
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageInv

/-!
# The unshaded bigon on records: the merge of a term (Theorem 14.10, `The diagram`)

`wbMergeSpec_mergeCloseRoot`: the merge with the dead root closed (`Record.mergeCloseRoot`) is the record step of the
merge of a term (`WBMergeSpec`), for the cleaning after a move and the shapes after the visit
(`wbVisitOutShape`): the state after the visit is listed for the merge with the roots of the other vertices that
become ghost strips wrapped (`denotesE_mgPre_wrapped`), the merged record describes the cleaning after the merge
(`merge_clean_denotesE`), and the invariants, the forms and the counts are those of the record steps.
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

theorem stackWord_eq_open_mg : ∀ ps : StripStack, stackWord ps = SymPlGH.Decision.Even.Open.stackWord ps
  | [] => rfl
  | (W, a, b) :: ps => by
      rw [stackWord, stackWord_eq_open_mg ps]
      simp [SymPlGH.Decision.Even.Open.stackWord]

/-- **The merge of a term on records** (proof of Theorem 14.10, `The diagram`). -/
theorem wbMergeSpec_mergeCloseRoot
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) :
    WBMergeSpec Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbVisitOutShape Kt vac)
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro laws wl ops _ hmc hK hbl Dt _ _ st r nm e ds c d τ hu _ hp spot hoi h hexp hD hS hF vis hvo hq
  set L := st.liftAt c with hL
  obtain ⟨hc, -, basec, -, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hoi
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  have hS' : (L.wbClear Kt d).S = L.S := OState.S_of_base basec
  rw [← hS', ← cnamec] at hxc hyc
  rw [← hS'] at hwc fr₁ fr₂
  obtain ⟨-, hterms⟩ := hexp
  obtain ⟨hB, hA, hgen, -⟩ := hterms τ (List.mem_singleton.mpr rfl)
  obtain ⟨hout, hV, baseV, hdesc, frV₁, frV₂, hwV, -, segB, hnext⟩ :=
    h.wbMerge_inputs laws wl hc basec hwc hxc hyc fr₁ fr₂ hB hA hgen
  obtain ⟨hx, hy, hF₁, hF₂, heF₂⟩ := hdesc
  have hpL : L.pieces = [.face ds] := hp
  obtain ⟨dsc, hdsc⟩ := wbClear_pieces Kt (st := L) d hpL
  have hpV := wbVisitState_pieces Kt vac (c := L.wbClear Kt d) d (L.wbRecY d).1 (L.wbPsX Kt d) (L.wbPsY Kt d)
    (L.wbPartsY d).2.2 τ hdsc
  -- the record after the visit describes the wrapped state listed for the merge
  have hD' := denotesE_mgPre_wrapped h baseV hV hx hy hF₁ hF₂ heF₂ frV₁ frV₂ hwV segB hpV hD
  obtain ⟨inv₄, dat, -, -, -, -, -⟩ := h.mgPre_spec baseV hV hx hy hF₁ hF₂ heF₂ frV₁ frV₂ hwV segB
  have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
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
  have hdim : K.A.dim = Kt.dim := hD.1
  have hsup := hV.supply
  obtain ⟨e', he', hDX⟩ := merge_clean_denotesE inv₄ dat ⟨h.move.1, hout, h.move.2.2⟩ hsup hpV hD' hS hF hK hdim PL ops₀
    hmc hbl vis hvo
  -- the shapes of the merge, for the invariants of the record
  have inv' := StateInv.wrapIf deadStrip inv₄
  have dat' := dat.wrapIf deadStrip (deadStrip_mgX_false inv₄ dat) (deadStrip_copy _)
  obtain ⟨hsh, -, -⟩ := merge_shapes_of_state inv' dat' hsup hpV hD' hS vis hvo
  have ht := mergeTreeShape_of_state inv' dat' hsup hpV hD' hS vis hvo
  obtain ⟨hg, hq', hco, hro, hvl, -, hpn, -, hxn⟩ := Record.mergeCloseRoot_counts hK hdim PL ops₀ hmc hbl hS hF hsh ht hq
  refine ⟨nm, e', ?_, ?_, Record.mergeCloseRoot_formsSound hK hdim PL ops₀ hmc hbl hS hF hsh ht, hg, hq', hco, hro,
    hvl, hpn, hxn⟩
  · show DenotesE Kt K _ nm e' ((L.wbUNext Kt vac d h τ).strip.clean₃ Kt)
    have hU : L.wbUNext Kt vac d h τ = L.wbTermMerge Kt vac (L.wbClear Kt d) d (L.wbRecY d).1 (L.wbPsX Kt d)
        (L.wbPsY Kt d) (L.wbPartsY d).2.2 τ (L.wbRecX d).1 h _ hout := hnext
    rw [hU]
    exact hDX
  · -- the invariant of the stage
    have hi : (e d).val < r.graph.count := (e d).isLt
    have hFi : r.graph.F (e d).val < r.graph.count := by
      rw [DartCode.F_enum e hD.2.1.1 hD.2.1.2.1 d]; exact (e _).isLt
    have hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x := by
      intro x hx
      set y := e.symm ⟨x, hx⟩ with hydef
      have hy : (e y).val = x := by simp [hydef]
      have h1 : r.graph.R x = (e ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt |>.S.right y)).val := by
        rw [hD.2.1.2.1 y, hy]; rfl
      refine ⟨by rw [h1]; exact (e _).isLt, ?_⟩
      rw [h1]
      show r.graph.right.getD _ 0 = x
      rw [← hD.2.1.2.1, ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt).C.pairInvolutive y, hy]
    exact Record.mergeCloseRoot_stageInv hK hdim PL ops₀ hrot₀ hmc hbl hS hF hsh ht hi hFi hRR

end SymPlGH.Paper.Section14Record
