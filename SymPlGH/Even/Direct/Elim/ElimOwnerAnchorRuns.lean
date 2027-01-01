module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerVals
public import SymPlGH.Even.Direct.TerminalThread

/-!
# The entering target ends of an owner are the target ends of its entering runs

See Section 12.

At an owner of a terminal state the target segments of the recipe are the segments of its ports, letter by letter, so an
end at the target where a strand enters is the target end of the run at the same place of the ports, and that run
enters the node (`runEnt_of_tgtEnd`). Every end of the owner off the rails is then anchored at the target end of an
entering run or at an inner start (`ownerAnchors_terminal`), when every free end at which a strand off the rails enters
its letter, off the target, is a start.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {NT : NodeTables R.signature} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {p : MacroState}

set_option quotPrecheck false in
local notation "Dd" => derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p

/-- **An entering target end of an owner is the target end of an entering run** (Section 12): at a terminal
state, an end at the target of an owner recipe where its strand enters lies at the place of the target of a run of a
port of the owner that enters it. -/
theorem runEnt_of_tgtEnd (hF : SegFacts listOne tsrc p) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {e : (ℕ × ℕ) × Bool} (he : e ∈ Expr.tgtEnds p.1.1 r)
    (hout : Expr.endOut (ownerLab listOne tsrc p v) e = false) :
    ∃ k i, ∃ hk : k < v.2.length, i < (portSegsAt ((Dd).segsAt p) ((Dd).addrOf p) v.2[k]).length ∧
      RunEnt ((Dd).entOf p) v.2 k i ∧ e = runEnd ((Dd).addrOf p) ((Dd).segsAt p) p.1.1 r v.2 k i := by
  have hkeys : (r.segTgt ((Dd).segsAt p) ((Dd).raOf p)).map segKey =
      (v.2.flatMap ((Dd).portSegs p)).map segKey :=
    (ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) X NT carries hC (fun _ hc => lt_of_mem_circleCuts _ _ _ hc) v hv r hr).2.2
  rw [segTgt_eq_map p.1.1 ((Dd).segsAt p) ((Dd).raOf p) _ r
    fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha] at hkeys
  obtain ⟨K, hK, hKe⟩ := List.getElem_of_mem he
  have hKt : K < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hK
  have he' : e = ((r.tgtPos p.1.1)[K].1, !(r.tgtPos p.1.1)[K].2) := by
    rw [← hKe]
    simp [Expr.tgtEnds]
  have hlen := congrArg List.length hkeys
  simp only [List.length_map] at hlen
  have hP : K < (v.2.flatMap ((Dd).portSegs p)).length := by rw [← hlen]; exact hKt
  obtain ⟨k', i, q, hq, hi, hKk⟩ := exists_runIndex _ v.2 K hP
  have hk' : k' < v.2.length := (List.getElem?_eq_some_iff.mp hq).1
  have hqk : v.2[k'] = q := (List.getElem?_eq_some_iff.mp hq).2
  obtain ⟨s, hs⟩ : ∃ s, ((Dd).portSegs p q)[i]? = some s := ⟨_, List.getElem?_eq_getElem hi⟩
  have hPs : (v.2.flatMap ((Dd).portSegs p))[K]? = some s := by
    rw [hKk]
    exact getElem?_flatMap_runIndex _ v.2 k' i q hq hs
  -- the direction of the segment of the run
  have hkey := congrArg (fun l => l[K]?) hkeys
  simp only [List.getElem?_map, List.getElem?_eq_getElem hKt, hPs, Option.map_some, Option.some.injEq] at hkey
  have hlab : (Expr.labOf (ownerLab listOne tsrc p v) (r.tgtPos p.1.1)[K].1).2.2 = (r.tgtPos p.1.1)[K].2 := by
    rw [he'] at hout
    simp only [Expr.endOut] at hout
    revert hout
    cases (Expr.labOf (ownerLab listOne tsrc p v) (r.tgtPos p.1.1)[K].1).2.2 <;>
      cases (r.tgtPos p.1.1)[K].2 <;> simp
  have hdir : s.2.2.1 = false := by
    have h3 := congrArg (fun t => t.2.2) hkey
    rw [← letterKey_dir (listOne := listOne) (tsrc := tsrc) p v r] at hlab
    revert h3 hlab
    cases (r.tgtPos p.1.1)[K].2 <;> simp [segKey, dualSeg] <;> intro h1 h2 <;> simp_all
  refine ⟨k', i, hk', by rw [hqk]; exact hi, ?_, ?_⟩
  · unfold RunEnt
    rw [List.getD_eq_getElem _ _ hk', hqk]
    simp only [ReplayDeco.entOf, List.getD_eq_getElem?_getD, List.getElem?_map, hs, Option.map_some,
      Option.getD_some, hdir, Bool.not_false]
  · unfold runEnd
    have hsum : ((v.2.take k').flatMap (portSegsAt ((Dd).segsAt p) ((Dd).addrOf p))).length =
        ((v.2.take k').map fun a => ((Dd).portSegs p a).length).sum := by
      simp [List.length_flatMap]
    rw [hsum, ← hKk, List.getD_eq_getElem _ _ hK, hKe]

/-- **Every end of an owner of a terminal state off the rails is anchored at the target end of an entering run or at
an inner start** (Lemmas 14.23, 14.34, 14.35 and 14.36), when every free end at which a strand off the rails enters
its letter, off the target, is a start. -/
theorem ownerAnchors_terminal (hF : SegFacts listOne tsrc p) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc)
    (hrailD : ∀ a, rail (dualLetter a) = rail a) (tl : ℕ)
    (hfree : ∀ s, Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r s →
      rail (Expr.letterOf p.1.1 s.1) = false → Expr.AnchorEnd p.1.1 listOne tl r s) :
    ∀ e, e.1 ∈ Expr.positions p.1.1 r →
      rail ((((Dd).words p).word ((Dd).raOf p e.1.1)).getD e.1.2 (0, false)) = false →
      Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
          (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e) ∧
        Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
          (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e) e ∧
        (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e).1 ∈ Expr.positions p.1.1 r ∧
        ((∃ k i, ∃ hk : k < v.2.length, i < (portSegsAt ((Dd).segsAt p) ((Dd).addrOf p) v.2[k]).length ∧
          RunEnt ((Dd).entOf p) v.2 k i ∧ ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e =
            runEnd ((Dd).addrOf p) ((Dd).segsAt p) p.1.1 r v.2 k i) ∨
          OwnerInner p.1.1 listOne tsrc rail tl (ownerLab listOne tsrc p v) r
            (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e)) := by
  intro e hpos hoff
  have hnd := owner_nodup hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
  have hTC := hF.tables v hv r hr
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hpos
  have hea : e.1.1 = a := ((Expr.mem_posWord p.1.1).mp hxa).1
  have hword : ((Dd).words p).word ((Dd).raOf p e.1.1) = p.1.1.word e.1.1 :=
    (copyRel_derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p
      (recipeAddrs_of_owner hv hr (hea ▸ ha))).word
  have hoff' : rail (Expr.letterOf p.1.1 e.1) = false := by
    rw [hword] at hoff
    exact hoff
  obtain ⟨hcf, hcl, hapos, hcase⟩ := ownerAnchor_cases (p := p) (lab := ownerLab listOne tsrc p v) hnd hOnce hTy hLT
    hTC hrailD hpos hoff'
  refine ⟨hcf, hcl, hapos, ?_⟩
  rcases hcase with ⟨hmem, hout⟩ | hfe | ⟨x, hx, hxe⟩
  · exact Or.inl (runEnt_of_tgtEnd hF X carries hC hv hr hmem hout)
  · have hrailA : rail (Expr.letterOf p.1.1
        (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e).1) = false := by
      rw [← Expr.rail_eq_of_linked hLT hTy hTC hrailD
        (Expr.linked_of_endLinked (Expr.endLinked_of_cutLinked (Relation.EqvGen.symm _ _ hcl)))]
      exact hoff'
    exact Or.inr ⟨⟨e, rfl, hcl⟩, fun h => hfe.2.2.1 h.1, Or.inl ⟨hfree _ hfe hrailA, hfe.2.2.2, hrailA⟩⟩
  · refine Or.inr ⟨⟨e, rfl, hcl⟩, fun h => ?_, Or.inr ⟨x, hx, hxe⟩⟩
    have hcap : x.1 ∈ Expr.capAddrs r :=
      ((Expr.mem_capLetters p.1.1 rail).mp ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hx).1).1
    rw [hxe] at h
    obtain ⟨xb, hxb, hxbe⟩ := List.mem_map.mp h.1
    have hx1 : xb.1 = x := congrArg Prod.fst hxbe
    exact Expr.tgtPos_not_capAddrs p.1.1 r hnd xb hxb (hx1 ▸ hcap)

end SymPlGH.Record.Direct
