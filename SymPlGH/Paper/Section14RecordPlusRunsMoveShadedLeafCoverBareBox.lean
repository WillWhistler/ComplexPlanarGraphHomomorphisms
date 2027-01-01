module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareUnrot
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipe

/-!
# The box of the leaf in the bare case of the shaded doubled leaf (proof of Lemma 14.23)

In the bare case the merged content juxtaposes the content of `W`, rotated past its items after `L d` and past `A`,
with the box of the leaf (`Record.slCl_bare_eq`). A regrouped box ends on the identity of its entries, so it reads the
ports of its target items by identity leaves (`portsOut_of_regroup`); a box with an empty output list and an empty
block is the bare box of a tree without items, with no target (`slBoxOf_tgt_nil`). So, when the content of `W` is
rotated, the merged content reads the ports of its target items by identity leaves, and the merged face is covered
(`shadedLeafOpAt_bare_rotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The records of the pipeline extend -/

section Ext

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem extends_program_sl (r : Record) {ws : WordProgram} (h : ∃ more, ws = r.program ++ more) :
    r.Extends { r with program := ws } := by
  obtain ⟨more, rfl⟩ := h; exact program_extends r more

theorem slBoxOf_ext (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    r.Extends (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact pushExprs_extends_sl r _
  · exact slExt_trans (program_extends r _) (pushExprs_extends_sl _ _)

theorem slRegroup_ext (cs : List (ℕ × Bool)) (rf : Record × BVForm) : rf.1.Extends (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact Record.Extends.refl' _
  · exact slExt_trans (extends_program_sl rf.1 (slRegroupNodes_grow _ _)) (pushExprs_extends_sl _ _)

theorem slCupChain_ext (ws : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm), rf.1.Extends (slCupChain ws cs rf).1
  | [], rf => Record.Extends.refl' _
  | (_, k, p, inv) :: rest, rf => by
    simp only [slCupChain]
    have h₁ : rf.1.Extends (cupAtStep k (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)).1 :=
      slExt_trans (extends_program_sl rf.1 (slNearNode_grow _ _ _)) (pushExprs_extends_sl _ _)
    exact slExt_trans h₁ (slCupChain_ext ws rest _)

theorem slRegroupOut_ext (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), rf.1.Extends (slRegroupOut V cf rf).1
  | none, _ => Record.Extends.refl' _
  | some _, rf => slRegroup_ext _ rf

theorem slJuxtStep_ext (f₂ : BVForm) (rf : Record × BVForm) : rf.1.Extends (slJuxtStep ops f₂ rf).1 := by
  unfold slJuxtStep; exact slExt_trans (program_extends rf.1 _) (pushExprs_extends_sl _ _)

end Ext

/-! ## The merged content in the bare case -/

section Bare

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The box of the leaf with its cups, regrouped along its output list.** -/
def Record.slBoxR (r : Record) (d N : ℕ) : Record × BVForm :=
  slRegroupOut (r.slV d) (some (r.slCfine d))
    (slCupChain (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
      (slRegroup (r.slTu₀ d).clearStubs.contour.reverse
        (slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1)))

/-- **In the bare case the merged content is the juxtaposition of the rotated content of `W` with the box.** -/
theorem Record.slCl_bare_eq (r : Record) (d N : ℕ) (hst : r.slStubsH d = []) (hseg : r.slSegR d = [])
    (hV : r.slV d = []) :
    ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1) =
      slJuxtStep ops (r.slBoxR ops scale d N).2
        ({ (r.slBoxR ops scale d N).1 with program := (r.slBoxR ops scale d N).1.program }, (r.slRf₂ ops d).2) := by
  unfold Record.slCl
  rw [hst]
  simp only [slStubCloses]
  unfold Record.slRf₄
  rw [hseg]
  simp only [List.map_nil, slRotItems]
  unfold Record.slRf₃ slRetire Record.slBoxR
  rw [hV]
  rfl

theorem Record.slCl_bare_entry (r : Record) (d N : ℕ) (hst : r.slStubsH d = []) (hseg : r.slSegR d = [])
    (hV : r.slV d = []) :
    (r.slCl ops scale d N).1.exprs[(r.slCl ops scale d N).2.1.node]? =
      some (.juxt (r.slRf₂ ops d).2.node (r.slBoxR ops scale d N).2.node) ∧
    (r.slRf₂ ops d).1.Extends (r.slCl ops scale d N).1 ∧ (r.slBoxR ops scale d N).1.Extends (r.slCl ops scale d N).1 := by
  have e := Record.slCl_bare_eq ops scale r d N hst hseg hV
  have hFB : (r.slRf₂ ops d).1.Extends (r.slBoxR ops scale d N).1 := by
    unfold Record.slBoxR
    exact slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _)
      (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ _ _)))
  generalize r.slBoxR ops scale d N = B at e hFB ⊢
  generalize r.slCl ops scale d N = Cl at e ⊢
  generalize r.slRf₂ ops d = F at e hFB ⊢
  have e₁ : Cl.1 = (slJuxtStep ops B.2 ({ B.1 with program := B.1.program }, F.2)).1 := congrArg Prod.fst e
  have e₂ : Cl.2.1 = (slJuxtStep ops B.2 ({ B.1 with program := B.1.program }, F.2)).2 := congrArg Prod.snd e
  have hbx : B.1.Extends Cl.1 := by
    rw [e₁]
    exact slExt_trans (extends_program_sl B.1 (ws := B.1.program) ⟨[], (List.append_nil _).symm⟩)
      (slJuxtStep_ext ops B.2 ({ B.1 with program := B.1.program }, F.2))
  exact ⟨by rw [e₁, e₂]; exact slJuxtStep_getElem ops _ _, slExt_trans hFB hbx, hbx⟩

end Bare

/-! ## A regrouped box -/

section Regroup

/-- **A regrouped box ends on the identity of its entries**: its node composes the old node with the identities. -/
theorem slRegroup_entry {cs : List (ℕ × Bool)} (hcs : cs ≠ []) (rf : Record × BVForm) :
    ∃ m, (slRegroup cs rf).1.exprs[(slRegroup cs rf).2.node]? = some (.mcomp rf.2.node m) ∧
      m < (slRegroup cs rf).2.node ∧
      ∀ R : Record, (slRegroup cs rf).1.Extends R →
        R.exprLegs K m = some (((slRegroupNodes rf.1.program cs).1.map (Item.node · false)),
          ((slRegroupNodes rf.1.program cs).1.map (Item.node · false))) ∧
        Record.plusAt Cat (Cat.legTag R.program) K R m =
          some (Cat.identChainE R.program (slRegroupNodes rf.1.program cs).1) := by
  set qs := (slRegroupNodes rf.1.program cs).1 with hqs
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length rf.1.program cs; rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
  set r₁ : Record := { rf.1 with program := (slRegroupNodes rf.1.program cs).2 } with hr₁
  set g := r₁.exprs.length with hg
  set n₁ := (slIdents g qs).length with hn₁
  set n₂ := (slIdents (g + n₁) qs).length with hn₂
  have hn₂p : 0 < n₂ := by rw [hn₂, hq₀]; exact slIdents_length_pos (g + n₁) q₀ qs₀
  set N : List ENode := slIdents g qs ++ slIdents (g + n₁) qs ++ [.mcomp rf.2.map (g + n₁ - 1),
    .mcomp rf.2.node (g + n₁ + n₂ - 1)] with hN
  have e : slRegroup cs rf = (r₁.pushExprs N, ⟨g + n₁ + n₂ + 1, rf.2.right, rf.2.left, g + n₁ + n₂⟩) := by
    unfold slRegroup; rw [if_neg hcs]
  rw [e]
  have he : (r₁.pushExprs N).exprs[g + (n₁ + n₂ + 1)]? = some (.mcomp rf.2.node (g + n₁ + n₂ - 1)) := by
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hB : ∀ i (e : ENode), (slIdents (g + n₁) qs)[i]? = some e → (r₁.pushExprs N).exprs[g + n₁ + i]? = some e := by
    intro i e hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [show g + n₁ + i = g + (n₁ + i) by omega]
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_left (by simp [← hn₁]; omega), List.getElem?_append_right (by omega)]
    have h' : n₁ + i - (slIdents g qs).length = i := by rw [← hn₁]; omega
    rw [h']; exact hi
  refine ⟨g + n₁ + n₂ - 1, by rw [show g + n₁ + n₂ + 1 = g + (n₁ + n₂ + 1) by omega]; exact he,
    by show g + n₁ + n₂ - 1 < g + n₁ + n₂ + 1; omega, fun R hR => ?_⟩
  obtain ⟨hl₂, hp₂⟩ := plusAt_slIdents Cat K qs (g + n₁) hqne fun i e hi => hR.getElem?_mg (hB i e hi)
  rw [← hn₂] at hl₂ hp₂
  exact ⟨hl₂, hp₂⟩

theorem ports_nodes_sl (ws : WordProgram) (qs : List ℕ) :
    Cat.ports ws (qs.map (Item.node · false)) = qs.map fun q => (Cat.flatAddr ws q, false) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, PlusCatalogue.ports, List.flatMap_cons, PlusCatalogue.itemPorts, List.singleton_append]
    exact congrArg _ ih

/-- **A regrouped box reads the ports of its target items by identity leaves**, in a covered well-typed record. -/
theorem portsOut_of_regroup {letters : List ℕ} {R : Record} (hS : StageInv K letters R) (hl : Cat.WordsListed R.program)
    (hold : Cat.OldWords R.program) (hcov : R.Covered Cat K) {cs : List (ℕ × Bool)} (hcs : cs ≠ [])
    {rf : Record × BVForm} (hext : (slRegroup cs rf).1.Extends R) {s t : List Item}
    (hlt : (slRegroup cs rf).2.node < R.exprs.length)
    (ht : R.exprLegs K (slRegroup cs rf).2.node = some (s, t)) :
    PortsOut Cat R.program (Record.nodeTagged Cat K R (slRegroup cs rf).2.node) (Cat.ports R.program t) := by
  obtain ⟨m, hj, hm, hidm⟩ := slRegroup_entry (Cat := Cat) (K := K) hcs rf
  obtain ⟨hlm, hpm⟩ := hidm R hext
  have hj' := hext.getElem?_mg hj
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj'
  have hl₀ := ht
  rw [exprLegs_eq K R _ hjl, hje] at hl₀
  simp only [ENode.legs] at hl₀
  by_cases ha : rf.2.node < (slRegroup cs rf).2.node
  · rw [if_pos ha, if_pos hm] at hl₀
    obtain ⟨la, hla, hl₁⟩ := Option.bind_eq_some_iff.mp hl₀
    obtain ⟨x, hx⟩ := Record.plusAt_some hl hold hS.typed hcov hla
    obtain ⟨hlj, hpj⟩ := plusAt_mcomp_sl Cat K hS.typed hj' ha hm hx hpm hla hlm
    rw [hlj] at ht
    have et : t = (slRegroupNodes rf.1.program cs).1.map (Item.node · false) := by
      have := Option.some.inj ht; simp only [Prod.mk.injEq] at this; exact this.2.symm
    rw [nodeTagged_of_plusAt Cat K hpj, et, ports_nodes_sl]
    have hqne : (slRegroupNodes rf.1.program cs).1 ≠ [] := by
      intro h; have := slRegroupNodes_fst_length rf.1.program cs; rw [h] at this
      exact hcs (List.length_eq_zero_iff.mp this.symm)
    obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
    rw [hq₀, identChainE_eq_idPorts]
    exact (portsOut_idPorts _).comp x
  · rw [if_neg ha] at hl₀; cases hl₀

end Regroup

end SymPlGH.Paper.Section14Record
