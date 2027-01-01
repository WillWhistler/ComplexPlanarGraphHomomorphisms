module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentRetire
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCoarse

/-!
# The box of a closed tree avoids its own letter (Lemma 14.40)

The box of a closed tree other than the empty equality writes one letter, the string of its bank wire, and reads it at
the leg of its fixed tensor only, which reads leaves of letters: so the box avoids its own letter when the closed tree
does (`slFree_boxStep_own`), with its regrouping along the contour and its cups (`coarseBox_free_own`), and so does the
retirement of the closed tree into a content that avoids that letter (`slFree_retire_own`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section Own

variable {R : Record} (hB : Backward R.program) (hFR : Cat.FlatReach)
include hB hFR

/-- **The box of a closed tree avoids its own letter**, in a well-typed record that extends it whose nodes have
expansions, when the closed tree avoids it. -/
theorem slFree_boxStep_own {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r₀ : Record)
    (hext : (slBoxStep ops scale s t N r₀).1.Extends R) (hT : R.WellTyped K)
    (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (ht : t.NodesOK (VacGood R.program r₀.program.length)) :
    SlFree Cat K R r₀.program.length (slBoxStep ops scale s t N r₀) := by
  set pw := r₀.program.length with hpwd
  set n := r₀.exprs.length with hn
  have hpwR : pw < R.program.length := by
    have := hext.programLength_le
    have e : (slBoxStep ops scale s t N r₀).1.program.length = pw + 1 := by
      simp [slBoxStep, Record.pushExprs_program, hpwd]
    omega
  set r₁ : Record := { r₀ with program := r₀.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set L : List ENode := [.fixed (ops.baseTag N) [] [pw], .detached t N, .scalar (scale N) (n + 1), .apply (n + 2) n]
    with hL
  have hl₁ : r₁.exprs.length = n := rfl
  have g : ∀ i (e : ENode), L[i]? = some e → R.exprs[n + i]? = some e := fun i e h => by
    have := pushExprs_getElem? r₁ L i e h
    rw [hl₁] at this
    exact hext.getElem?_mg this
  have hR0 : R.exprs[n]? = some (.fixed (ops.baseTag N) [] [pw]) := g 0 _ rfl
  have hR1 : R.exprs[n + 1]? = some (.detached t N) := g 1 _ rfl
  have hR2 : R.exprs[n + 2]? = some (.scalar (scale N) (n + 1)) := g 2 _ rfl
  have hR3 : R.exprs[n + 3]? = some (.apply (n + 2) n) := g 3 _ rfl
  obtain ⟨hn0, he0⟩ := exprs_get_of_getElem? hR0
  obtain ⟨hn1, -⟩ := exprs_get_of_getElem? hR1
  obtain ⟨X0, hX0⟩ := hsome n hn0
  obtain ⟨X1, hX1⟩ := hsome (n + 1) hn1
  have f₁ := Record.vacFree_detached (K := K) hB hFR hpwR hR1 ht
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    rw [exprLegs_eq K R n hn0, he0]; rfl
  obtain ⟨src1, tgt1, hlg1, -⟩ := hT (n + 1) hn1
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K hR2 (by omega)
  have hX2 : Record.plusAt Cat (Cat.legTag R.program) K R (n + 2) = some X1 := by rw [hp2]; exact hX1
  have hlg2 : R.exprLegs K (n + 2) = some (src1, tgt1) := by rw [hl2]; exact hlg1
  obtain ⟨hl3, hp3⟩ := plusAt_apply_sl Cat K hT hR3 (by omega) (by omega) hX0 hX2 hl0 hlg2
  refine ⟨by simp [slBoxStep, Record.pushExprs_program, hpwd], by
    simp [slBoxStep, Record.pushExprs_exprs, hn], ?_, ?_⟩
  · show R.VacNodeFree Cat K pw (n + 3)
    intro x hx
    rw [hp3] at hx
    cases hx
    obtain ⟨k, -, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR0 hX0
    exact (vf_wrapOcc (Cat := Cat) hpwR n 0 k _ _ (boxApply_flatW_listed _) (boxApply_flatW_listed _)).comp
      (f₁.1 X1 hX1)
  · show R.VacLegsFree K pw (n + 3)
    intro x hx i b hi
    rw [hl3] at hx
    cases hx
    exact f₁.2 _ hlg1 i b (List.mem_append_right _ (by simpa using hi))

/-- **The box of a closed tree with its cups, regrouped along the contour, avoids its own letter**, when the closed
tree, the contour and the removed crossings avoid it. -/
theorem coarseBox_free_own {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (r₀ : Record)
    (hext : (coarseBox ops scale s t t₀ N stubs r₀).1.Extends R) (hT : R.WellTyped K)
    (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (ht : t.NodesOK (VacGood R.program r₀.program.length))
    (hcl : ∀ x ∈ t₀.clearStubs.contour, VacGood R.program r₀.program.length x.1)
    (hcups : ∀ c ∈ slStubCups r₀.program t₀ stubs, VacGood R.program r₀.program.length c.2.2.1) :
    SlFree Cat K R r₀.program.length (coarseBox ops scale s t t₀ N stubs r₀) := by
  set rb := slBoxStep ops scale s t N r₀ with hrb
  set cs := t₀.clearStubs.contour.reverse with hcs
  have hextG : (slRegroup cs rb).1.Extends R := slExt_trans (slCupChain_ext _ _ _) hext
  have hextB : rb.1.Extends R := slExt_trans (slRegroup_ext _ _) hextG
  have hpwR : r₀.program.length < R.program.length := by
    have := hextB.programLength_le
    have e : rb.1.program.length = r₀.program.length + 1 := by simp [hrb, slBoxStep, Record.pushExprs_program]
    omega
  have hbox := slFree_boxStep_own hB hFR ops scale s t N r₀ hextB hT hsome ht
  have hG := slFree_regroup (Cat := Cat) (K := K) hB hFR hpwR cs rb hextG hbox
    (fun x hx => hcl x (List.mem_reverse.mp hx))
  exact slFree_cupChain (Cat := Cat) (K := K) hB hFR hpwR _ _ _ hext hG hcups

/-- **The retirement of a closed tree into a content that avoids the letter of its box avoids it**, when the closed
tree, the contour of the tree before its normal form, its removed crossings, its block and its output list avoid it. -/
theorem slFree_retire_own {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hext : (slRetire ops scale s t t₀ N stubs V nX cf rf).1.Extends R)
    (he : t.isEmptyEquality = false) (hT : R.WellTyped K)
    (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hrf : rf.2.node < rf.1.exprs.length ∧ R.VacNodeFree Cat K rf.1.program.length rf.2.node ∧
      R.VacLegsFree K rf.1.program.length rf.2.node)
    (ht : t.NodesOK (VacGood R.program rf.1.program.length))
    (hc : ∀ x ∈ t₀.clearStubs.contour, VacGood R.program rf.1.program.length x.1)
    (hcups : ∀ c ∈ slStubCups rf.1.program t₀ stubs, VacGood R.program rf.1.program.length c.2.2.1)
    (hV : ∀ x ∈ V, VacGood R.program rf.1.program.length x.1)
    (hC : ∀ C, cf = some C → ∀ x ∈ C, VacGood R.program rf.1.program.length x.1) :
    SlFree Cat K R rf.1.program.length (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  set q := rf.1.program.length with hqd
  unfold slRetire at hext ⊢
  simp only at hext ⊢
  set rb := slBoxOf ops scale s t N rf.1 with hrb
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb with hrbg
  set rbc := slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) rbg with hrbc
  set rbo := slRegroupOut V cf rbc with hrbo
  set nV := slRegroupNodes rbo.1.program V with hnV
  set V' := nV.1.map fun q => (q, true) with hV'
  set rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2) with hrj
  set rr := slRotItems ops V' rj with hrr
  set i₀ := nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V) with hi₀
  have e₆ : rr.1.Extends R := slExt_trans (slCloseItems_ext i₀ V' rr) hext
  have e₅ : rj.1.Extends R := slExt_trans (slRotItems_extends ops V' rj) e₆
  have e₄ : ({ rbo.1 with program := nV.2 } : Record).Extends R :=
    slExt_trans (slJuxtStep_ext ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)) e₅
  have e₃₀ : rbo.1.Extends ({ rbo.1 with program := nV.2 } : Record) :=
    extends_program_sl rbo.1 (slRegroupNodes_grow _ _)
  have e₃ : rbo.1.Extends R := slExt_trans e₃₀ e₄
  have e₂ : rbc.1.Extends R := slExt_trans (slRegroupOut_ext V cf rbc) e₃
  have e₁ : rbg.1.Extends R := slExt_trans (slCupChain_ext _ _ rbg) e₂
  have e₀ : rb.1.Extends R := slExt_trans (slRegroup_ext _ rb) e₁
  have eR : rf.1.Extends rbo.1 := slExt_trans (slBoxOf_ext ops scale s t N rf.1) (slExt_trans (slRegroup_ext _ rb)
    (slExt_trans (slCupChain_ext _ _ rbg) (slRegroupOut_ext V cf rbc)))
  have hrbS : rb = slBoxStep ops scale s t N rf.1 := by
    rw [hrb]; unfold slBoxOf; simp [he]
  have hq : q < R.program.length := by
    have := e₀.programLength_le
    have e : rb.1.program.length = q + 1 := by rw [hrbS]; simp [slBoxStep, Record.pushExprs_program, hqd]
    omega
  have F₀ : SlFree Cat K R q rb := by
    rw [hrbS]; rw [hrbS] at e₀
    exact slFree_boxStep_own hB hFR ops scale s t N rf.1 e₀ hT hsome ht
  have F₁ := slFree_regroup hB hFR hq _ rb e₁ F₀ fun x hx => hc x (List.mem_reverse.mp hx)
  have F₂ := slFree_cupChain hB hFR hq rf.1.program _ rbg e₂ F₁ hcups
  have F₃ := slFree_regroupOut hB hFR hq V cf rbc e₃ F₂ hV hC
  have hRp : ∃ more, R.program = nV.2 ++ more := e₄.program.imp fun m hm => hm
  have hgood := slRegroupNodes_good rbo.1.program V hRp F₃.1 hV
  obtain ⟨m, hm⟩ := slRegroupNodes_grow rbo.1.program V
  have hlt : rf.2.node < rbo.1.exprs.length := by
    obtain ⟨n', hn'⟩ := eR.exprs; rw [hn', List.length_append]; have := hrf.1; omega
  have hJ : SlFree Cat K R q ({ rbo.1 with program := nV.2 }, rf.2) :=
    ⟨by
      show q < nV.2.length
      have h3 : q < rbo.1.program.length := F₃.1
      have hl : nV.2.length = rbo.1.program.length + m.length := by rw [hnV, hm, List.length_append]
      omega, hlt, hrf.2⟩
  have F₄ := slFree_juxt hB hFR hq ops rbo.2 _ e₅ hJ ⟨F₃.2.1, F₃.2.2⟩
  have F₅ := slFree_rotItems hB hFR hq ops V' rj e₆ F₄
  exact slFree_closeItems hB hFR hq i₀ V' rr hext F₅ fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hgood p hp

end Own

end SymPlGH.Paper.Section14Record
