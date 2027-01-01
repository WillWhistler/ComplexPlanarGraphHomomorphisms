module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareBox

/-!
# The merged face in the bare case with `W` rotated (proof of Lemma 14.23)

The box of a tree without items in its normal form has no target (`slBoxOf_tgt_nil`); with an empty output list and
an empty block the box of the leaf is that box (`Record.slBoxR_bare`). So in the bare case, when the content of `W` is
rotated past its items after `L d` or past `A`, both factors of the merged content read the ports of their target
items by identity leaves, and the merged face is covered (`shadedLeafOpAt_bare_rotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A node without target items reads the ports of its target by identity leaves**, in a covered record. -/
theorem portsOut_nil_of_legs {R : Record} (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program)
    (hwt : R.WellTyped K) (hcov : R.Covered Cat K) {c : ℕ} {s : List Item} (h : R.exprLegs K c = some (s, [])) :
    PortsOut Cat R.program (Record.nodeTagged Cat K R c) (Cat.ports R.program []) := by
  intro o
  refine ⟨?_, fun L w R' hW => absurd hW.symm (by simp [PlusCatalogue.ports])⟩
  show ((runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R c) o).map Prod.fst).length = _
  rw [List.length_map, (Record.nodeTagged_lengths hl hold hwt hcov h o).2]

section Box

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The box of a tree whose items have no duals has no target.** -/
theorem slBoxOf_tgt_nil (s : Bool) (t : RTree) (N : ℕ) (r : Record)
    (hdual : ∀ l, t.items = some l → dualItems l = []) {R : Record}
    (hext : (slBoxOf ops scale s t N r).1.Extends R) {src tgt : List Item}
    (hl : R.exprLegs K (slBoxOf ops scale s t N r).2.node = some (src, tgt)) : tgt = [] := by
  set n := r.exprs.length with hn
  unfold slBoxOf at hext hl
  rcases Bool.eq_false_or_eq_true t.isEmptyEquality with ht | ht <;>
    simp only [ht, ↓reduceIte, Bool.false_eq_true] at hext hl
  · -- the box of a tree with no legs
    have e3 : (slUnitBox ops r).1.exprs[n + 3]? = some (.scalar ops.qConst (n + 2)) :=
      pushExprs_getElem? r [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
        .scalar ops.qConst (n + 2)] 3 _ rfl
    have e2 : (slUnitBox ops r).1.exprs[n + 2]? = some (.fixed ops.unitTag [] []) :=
      pushExprs_getElem? r [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
        .scalar ops.qConst (n + 2)] 2 _ rfl
    have e3' := hext.getElem?_mg e3
    have e2' := hext.getElem?_mg e2
    have hnode : (slUnitBox ops r).2.node = n + 3 := rfl
    rw [hnode] at hl
    obtain ⟨hj3, hje3⟩ := List.getElem?_eq_some_iff.mp e3'
    obtain ⟨hj2, hje2⟩ := List.getElem?_eq_some_iff.mp e2'
    rw [exprLegs_eq K R _ hj3, hje3] at hl
    simp only [ENode.legs, show n + 2 < n + 3 by omega, ↓reduceIte] at hl
    rw [exprLegs_eq K R _ hj2, hje2] at hl
    simp only [ENode.legs, List.map_nil, Option.some.injEq, Prod.mk.injEq] at hl
    exact hl.2.symm
  · -- the box of a tree with legs
    have e3 : (slBoxStep ops scale s t N r).1.exprs[n + 3]? = some (.apply (n + 2) n) := by
      unfold slBoxStep; exact pushExprs_getElem? _ _ 3 _ rfl
    have e2 : (slBoxStep ops scale s t N r).1.exprs[n + 2]? = some (.scalar (scale N) (n + 1)) := by
      unfold slBoxStep; exact pushExprs_getElem? _ _ 2 _ rfl
    have e1 : (slBoxStep ops scale s t N r).1.exprs[n + 1]? = some (.detached t N) := by
      unfold slBoxStep; exact pushExprs_getElem? _ _ 1 _ rfl
    have e3' := hext.getElem?_mg e3
    have e2' := hext.getElem?_mg e2
    have e1' := hext.getElem?_mg e1
    have hnode : (slBoxStep ops scale s t N r).2.node = n + 3 := rfl
    rw [hnode] at hl
    obtain ⟨hj3, hje3⟩ := List.getElem?_eq_some_iff.mp e3'
    obtain ⟨hj2, hje2⟩ := List.getElem?_eq_some_iff.mp e2'
    obtain ⟨hj1, hje1⟩ := List.getElem?_eq_some_iff.mp e1'
    rw [exprLegs_eq K R _ hj3, hje3] at hl
    simp only [ENode.legs, show n < n + 3 by omega, show n + 2 < n + 3 by omega, ↓reduceIte] at hl
    obtain ⟨x, -, hl₁⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨y, hy, hl₂⟩ := Option.bind_eq_some_iff.mp hl₁
    rw [exprLegs_eq K R _ hj2, hje2] at hy
    simp only [ENode.legs, show n + 1 < n + 2 by omega, ↓reduceIte] at hy
    rw [exprLegs_eq K R _ hj1, hje1] at hy
    simp only [ENode.legs] at hy
    obtain ⟨l, hlt, hly⟩ := Option.map_eq_some_iff.mp hy
    split at hl₂
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl₂
      rw [← hl₂.2, ← hly]
      exact hdual l hlt
    · cases hl₂

/-- **With an empty output list, an empty block and a tree without keys, the box of the leaf is its bare box.** -/
theorem Record.slBoxR_bare (r : Record) (d N : ℕ) (hV : r.slV d = []) (hC : r.slCfine d = [])
    (hk : (r.slTu₀ d).keys = []) (hcs : (r.slTu₀ d).clearStubs.contour = []) :
    r.slBoxR ops scale d N = slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 := by
  have hcups : slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d) = [] := by
    unfold slStubCups; simp [hk]
  unfold Record.slBoxR
  rw [hV, hC, hcs, hcups]
  simp [slRegroupOut, slRegroup, slCupChain]

end Box

section Rotated

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The merged face in the bare case with `W` rotated is covered**: both factors of the merged content read their
ports by identity leaves, the box being regrouped along a nonempty output list or bare without target. -/
theorem shadedLeafOpAt_bare_rotated {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = false) (hS' : StageInv K letters r') (hWL : Cat.WordsListed r'.program)
    (hOW : Cat.OldWords r'.program) (hcov' : r'.Covered Cat K)
    (hst : r.slStubsH d = []) (hseg : r.slSegR d = []) (hV : r.slV d = [])
    (hYA : r.slY₀ d ≠ [] ∨ r.slA d ≠ [])
    (hbox : r.slCfine d ≠ [] ∨ (r.slCfine d = [] ∧ (r.slTu₀ d).keys = [] ∧ (r.slTu₀ d).clearStubs.contour = [] ∧
      ∀ l, (r.slLeafTree d).items = some l → dualItems l = []))
    (hlt : faceOf r (r.graph.L d) < r.faces.length) :
    FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d)) := by
  obtain ⟨N, -, hp, he, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
  obtain ⟨hj, hext₂, hextB⟩ := Record.slCl_bare_entry ops scale r d N hst hseg hV
  have hclr : (r.slCl ops scale d N).1.Extends r' := ⟨⟨[], by rw [hp]; simp⟩, ⟨[], by rw [he]; simp⟩⟩
  have hlt' : faceOf r (r.graph.L d) < r'.faces.length := by rw [hfa, List.length_mapIdx]; exact hlt
  have hc : Record.faceContent r' (faceOf r (r.graph.L d)) = (r.slCl ops scale d N).2.1.node := by
    unfold Record.faceContent
    rw [hfa, List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx, if_pos rfl]
    rfl
  set a := (r.slRf₂ ops d).2.node with ha_def
  set b := (r.slBoxR ops scale d N).2.node with hb_def
  set j := (r.slCl ops scale d N).2.1.node with hj_def
  have hj' : r'.exprs[j]? = some (.juxt a b) := hclr.getElem?_mg hj
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj'
  refine faceCoverAt_of_portsOut hS' hlt' fun t ht => ?_
  rw [hc] at ht ⊢
  have hl₀ := ht
  rw [exprLegs_eq K r' j hjl, hje] at hl₀
  simp only [ENode.legs] at hl₀
  by_cases haj : a < j
  · by_cases hbj : b < j
    · rw [if_pos haj, if_pos hbj] at hl₀
      obtain ⟨la, hla, hl₁⟩ := Option.bind_eq_some_iff.mp hl₀
      obtain ⟨lb, hlb, hl₂⟩ := Option.map_eq_some_iff.mp hl₁
      simp only [Prod.mk.injEq, List.append_eq_nil_iff] at hl₂
      obtain ⟨⟨hsa, hsb⟩, ht'⟩ := hl₂
      have hla' : r'.exprLegs K a = some ([], la.2) := by rw [hla, ← hsa]
      have hlb' : r'.exprLegs K b = some ([], lb.2) := by rw [hlb, ← hsb]
      obtain ⟨x, hx⟩ := Record.plusAt_some hWL hOW hS'.typed hcov' hla'
      obtain ⟨y, hy⟩ := Record.plusAt_some hWL hOW hS'.typed hcov' hlb'
      obtain ⟨-, hpj⟩ := plusAt_juxt Cat K hj' haj hbj hx hy hla' hlb'
      rw [nodeTagged_of_plusAt Cat K hpj, ← ht', ports_append_sl]
      refine PortsOut.tensor ?_ ?_
      · -- the rotated content of `W`
        have hE : SLPortsEnd Cat K (r.slRf₂ ops d) := by
          unfold Record.slRf₂
          rcases hYA with hY | hA
          · by_cases hA : r.slA d = []
            · rw [hA]
              simp only [List.map_nil, slRotItems]
              exact SLPortsEnd.rotItems ops _ _ fun h => hY (List.map_eq_nil_iff.mp h)
            · exact SLPortsEnd.rotItems ops _ _ fun h => hA (List.map_eq_nil_iff.mp h)
          · exact SLPortsEnd.rotItems ops _ _ fun h => hA (List.map_eq_nil_iff.mp h)
        exact hE r' (slExt_trans hext₂ hclr) hS'.typed x la.2 ⟨hx, hla'⟩
      · -- the box of the leaf
        rcases hbox with hC | ⟨hC, hk, hcs, hdual⟩
        · have hcs' : (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse ≠ [] :=
            fun h => hC (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1)
          have eB : r.slBoxR ops scale d N = slRegroup ((r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse)
              (slCupChain (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
                (slRegroup (r.slTu₀ d).clearStubs.contour.reverse
                  (slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1))) := rfl
          have hblt : b < r'.exprs.length := by omega
          have hbx := hextB
          rw [hb_def, eB] at hblt hlb'
          rw [eB] at hbx
          have hpo := portsOut_of_regroup (Cat := Cat) hS' hWL hOW hcov' hcs' (slExt_trans hbx hclr) hblt hlb'
          rw [hb_def, eB] at hy
          rw [nodeTagged_of_plusAt Cat K hy] at hpo
          exact hpo
        · have eB := Record.slBoxR_bare ops scale r d N hV hC hk hcs
          have hbx := hextB
          rw [hb_def, eB] at hlb' hy
          rw [eB] at hbx
          have htb := slBoxOf_tgt_nil (K := K) ops scale _ _ N _ hdual (slExt_trans hbx hclr) hlb'
          rw [htb] at hlb' ⊢
          have hpo := portsOut_nil_of_legs (Cat := Cat) hWL hOW hS'.typed hcov' hlb'
          rw [nodeTagged_of_plusAt Cat K hy] at hpo
          exact hpo
    · rw [if_pos haj, if_neg hbj] at hl₀
      simp at hl₀
  · rw [if_neg haj] at hl₀; cases hl₀

end Rotated

end SymPlGH.Paper.Section14Record
