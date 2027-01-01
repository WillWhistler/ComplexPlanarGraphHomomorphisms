module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentSteps

/-!
# The retirement of a closed tree keeps a node away from the content (Lemma 14.40)

The regroupings of a node along entries that do not reach `q` (`slFree_regroup`, `slFree_regroupOut`), the
juxtaposition of two nodes that avoid `q` (`slFree_juxt`) and the box of a closed tree whose nodes do not reach `q`
(`slFree_boxOf`) keep the node of the form away from `q`. So does the retirement of a closed tree into a content that
avoids `q`, when the nodes of the contour of the tree before its normal form, of its removed crossings, of its block
and of its output list do not reach `q` (`slFree_retire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

theorem slRegroupNodes_len_vac : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)), (slRegroupNodes ws cs).1.length = cs.length
  | _, [] => rfl
  | ws, x :: xs => by simp [slRegroupNodes, slRegroupNodes_len_vac _ xs]

section Steps

variable {R : Record} {q : ℕ} (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length)
include hB hFR hq

/-- **A regrouping along entries that do not reach `q`** keeps the node of the form away from `q`. -/
theorem slFree_regroup (cs : List (ℕ × Bool)) (rf : Record × BVForm) (hext : (slRegroup cs rf).1.Extends R)
    (h : SlFree Cat K R q rf) (hg : ∀ x ∈ cs, VacGood R.program q x.1) : SlFree Cat K R q (slRegroup cs rf) := by
  unfold slRegroup at hext ⊢
  split
  · exact h
  rename_i hcs
  simp only [hcs, ↓reduceIte] at hext
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  set nq := slRegroupNodes rf.1.program cs with hnq
  set r₁ : Record := { rf.1 with program := nq.2 } with hr₁
  set g := r₁.exprs.length with hg'
  set I₁ := slIdents g nq.1 with hI₁
  set I₂ := slIdents (g + I₁.length) nq.1 with hI₂
  set L : List ENode := I₁ ++ I₂ ++ [.mcomp rf.2.map (g + I₁.length - 1), .mcomp rf.2.node (g + I₁.length + I₂.length - 1)]
    with hL
  have hgl : g = rf.1.exprs.length := rfl
  have hne : nq.1 ≠ [] := by
    intro h0; have := slRegroupNodes_len_vac rf.1.program cs; rw [← hnq, h0] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  obtain ⟨m, hm⟩ := slRegroupNodes_grow rf.1.program cs
  have hR : ∃ more, R.program = nq.2 ++ more := by
    obtain ⟨m', hm'⟩ := hext.program
    exact ⟨m', by rw [hm']; simp [r₁, Record.pushExprs_program]⟩
  have hgood := slRegroupNodes_good rf.1.program cs hR h₁ hg
  have hI₂R : ∀ k (hk : k < I₂.length), R.exprs[g + I₁.length + k]? = some I₂[k] := by
    intro k hk
    have := pushExprs_getElem_sl r₁ L (I₁.length + k) (by simp [hL]; omega)
    rw [show r₁.exprs.length + (I₁.length + k) = g + I₁.length + k by omega] at this
    rw [exprs_of_ext_sl hext this]
    congr 1
    simp only [hL, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
    congr 1; omega
  obtain ⟨hpos, hf₂, hl₂⟩ := slIdents_vacFree (Cat := Cat) (K := K) hB hFR hq (g + I₁.length) nq.1 hne hI₂R hgood
  have hlast := pushExprs_getElem_sl r₁ L (I₁.length + I₂.length + 1) (by simp [hL]; omega)
  have e : L[I₁.length + I₂.length + 1]'(by simp [hL]; omega) = .mcomp rf.2.node (g + I₁.length + I₂.length - 1) := by
    simp only [hL, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [show I₁.length + I₂.length + 1 - I₁.length - I₂.length = 1 by omega, List.getElem_cons_succ,
      List.getElem_cons_zero]
  rw [e] at hlast
  refine ⟨?_, ?_, ?_⟩
  · show q < (r₁.pushExprs L).program.length
    rw [Record.pushExprs_program]; show q < nq.2.length; rw [hm, List.length_append]; omega
  · show g + I₁.length + I₂.length + 1 < (r₁.pushExprs L).exprs.length
    rw [Record.pushExprs_exprs, List.length_append]; simp [hL]; omega
  · show R.VacNodeFree Cat K q (g + I₁.length + I₂.length + 1) ∧ R.VacLegsFree K q (g + I₁.length + I₂.length + 1)
    rw [show r₁.exprs.length + (I₁.length + I₂.length + 1) = g + I₁.length + I₂.length + 1 by omega] at hlast
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext hlast) ⟨by omega, by omega, ⟨h₃, h₄⟩, hf₂, hl₂⟩

theorem slFree_regroupOut (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm)
    (hext : (slRegroupOut V cf rf).1.Extends R) (h : SlFree Cat K R q rf) (hV : ∀ x ∈ V, VacGood R.program q x.1)
    (hC : ∀ C, cf = some C → ∀ x ∈ C, VacGood R.program q x.1) : SlFree Cat K R q (slRegroupOut V cf rf) := by
  cases cf with
  | none => exact h
  | some C =>
    refine slFree_regroup hB hFR hq _ rf hext h fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hC C rfl y hy
    · exact hV x (List.mem_reverse.mp hx)

/-- **The juxtaposition of two nodes that avoid `q`** avoids `q`. -/
theorem slFree_juxt {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) (rf : Record × BVForm)
    (hext : (slJuxtStep ops f₂ rf).1.Extends R) (h : SlFree Cat K R q rf)
    (h₂ : f₂.node < rf.1.exprs.length ∧ R.VacNodeFree Cat K q f₂.node ∧ R.VacLegsFree K q f₂.node) :
    SlFree Cat K R q (slJuxtStep ops f₂ rf) := by
  obtain ⟨h₁, hn, h₃, h₄⟩ := h
  unfold slJuxtStep at hext ⊢
  simp only at hext ⊢
  set r₁ : Record := { rf.1 with program := rf.1.program ++ slWireNodes K (slOptWires (ops.gatherR rf.2.right
    rf.2.left f₂.right f₂.left) (ops.gatherL rf.2.right rf.2.left f₂.right f₂.left) ++ (slOptWires rf.2.right
    rf.2.left ++ slOptWires f₂.right f₂.left)) } with hr₁
  have hj := pushExprs_getElem_sl r₁ ([ENode.fixedMap (ops.gatherTag rf.2.right rf.2.left f₂.right f₂.left)
      ((List.range (slOptWires (ops.gatherR rf.2.right rf.2.left f₂.right f₂.left)
        (ops.gatherL rf.2.right rf.2.left f₂.right f₂.left)).length).map (rf.1.program.length + ·))
      ((List.range (slOptWires rf.2.right rf.2.left ++ slOptWires f₂.right f₂.left).length).map
        (rf.1.program.length + (slOptWires (ops.gatherR rf.2.right rf.2.left f₂.right f₂.left)
          (ops.gatherL rf.2.right rf.2.left f₂.right f₂.left)).length + ·))] ++
      juxtNodes (rf.1.exprs.length + 1) rf.2 f₂ rf.1.exprs.length
        (ops.gatherConst rf.2.right rf.2.left f₂.right f₂.left)) 4 (by simp [juxtNodes])
  have hl₁ : r₁.exprs.length = rf.1.exprs.length := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Record.pushExprs_program]; simp [r₁]; omega
  · rw [Record.pushExprs_exprs, List.length_append]; simp [juxtNodes, r₁]
  · simp only [juxtNodes] at hj
    show R.VacNodeFree Cat K q (r₁.exprs.length + 4) ∧ R.VacLegsFree K q (r₁.exprs.length + 4)
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext hj) ⟨by omega, by omega, ⟨h₃, h₄⟩, h₂.2⟩

/-- **The box of a closed tree whose nodes do not reach `q`** avoids `q`. -/
theorem slFree_boxOf {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record)
    (hext : (slBoxOf ops scale s t N r).1.Extends R) (hr : q < r.program.length)
    (ht : t.NodesOK (VacGood R.program q)) : SlFree Cat K R q (slBoxOf ops scale s t N r) := by
  unfold slBoxOf at hext ⊢
  split
  · rename_i he
    simp only [he, ↓reduceIte] at hext
    unfold slUnitBox at hext ⊢
    simp only at hext ⊢
    have h₀ := pushExprs_getElem_sl r [.fixed ops.unitTag [] [], .scalar ops.qConst r.exprs.length,
      .fixed ops.unitTag [] [], .scalar ops.qConst (r.exprs.length + 2)] 2 (by simp)
    have h₃ := pushExprs_getElem_sl r [.fixed ops.unitTag [] [], .scalar ops.qConst r.exprs.length,
      .fixed ops.unitTag [] [], .scalar ops.qConst (r.exprs.length + 2)] 3 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h₀ h₃
    have f₀ := Record.slVacFree_plain' (K := K) hB hFR hq (exprs_of_ext_sl hext h₀) (by simp [VacPlain])
    refine ⟨by rw [Record.pushExprs_program]; exact hr, by rw [Record.pushExprs_exprs]; simp, ?_⟩
    show R.VacNodeFree Cat K q (r.exprs.length + 3) ∧ R.VacLegsFree K q (r.exprs.length + 3)
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext h₃) ⟨by omega, f₀⟩
  · rename_i he
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hext
    unfold slBoxStep at hext ⊢
    simp only at hext ⊢
    set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
    set L : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N,
      .scalar (scale N) (r.exprs.length + 1), .apply (r.exprs.length + 2) r.exprs.length] with hL
    have hl₁ : r₁.exprs.length = r.exprs.length := rfl
    have g₀ := pushExprs_getElem_sl r₁ L 0 (by simp [hL])
    have g₁ := pushExprs_getElem_sl r₁ L 1 (by simp [hL])
    have g₂ := pushExprs_getElem_sl r₁ L 2 (by simp [hL])
    have g₃ := pushExprs_getElem_sl r₁ L 3 (by simp [hL])
    simp only [hL, List.getElem_cons_succ, List.getElem_cons_zero, hl₁, Nat.add_zero] at g₀ g₁ g₂ g₃
    have hRp : ∃ more, R.program = (r.program ++ [.letter (K.wire N).1 (K.wire N).2]) ++ more := by
      obtain ⟨m', hm'⟩ := hext.program
      exact ⟨m', by rw [hm', Record.pushExprs_program]⟩
    obtain ⟨more, hRp⟩ := hRp
    have hpw : VacGood R.program q r.program.length :=
      slGood_letter (c := (K.wire N).1) (o := (K.wire N).2) (by rw [hRp]; simp) (by omega) (by rw [getD_of_prefix hRp (by simp)]; simp)
    have f₀ := Record.slVacFree_plain' (K := K) hB hFR hq (exprs_of_ext_sl hext g₀) (by
      intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha; exact hpw)
    have f₁ := Record.vacFree_detached (K := K) hB hFR hq (exprs_of_ext_sl hext g₁) ht
    have f₂ := Record.slVacFree_plain' (K := K) hB hFR hq (exprs_of_ext_sl hext g₂) ⟨by omega, f₁⟩
    refine ⟨by rw [Record.pushExprs_program]; simp [r₁]; omega, by rw [Record.pushExprs_exprs]; simp [hL, r₁], ?_⟩
    show R.VacNodeFree Cat K q (r.exprs.length + 3) ∧ R.VacLegsFree K q (r.exprs.length + 3)
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext g₃) ⟨by omega, by omega, f₂, f₀⟩

/-- **The retirement of a closed tree into a content that avoids `q`** avoids `q`, when the nodes of the normal form
of the tree, of the contour of the tree before it, of its removed crossings, of its block and of its output list do
not reach `q`. -/
theorem slFree_retire {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hext : (slRetire ops scale s t t₀ N stubs V nX cf rf).1.Extends R)
    (h : SlFree Cat K R q rf) (ht : t.NodesOK (VacGood R.program q))
    (hc : ∀ x ∈ t₀.clearStubs.contour, VacGood R.program q x.1)
    (hcups : ∀ c ∈ slStubCups rf.1.program t₀ stubs, VacGood R.program q c.2.2.1)
    (hV : ∀ x ∈ V, VacGood R.program q x.1) (hC : ∀ C, cf = some C → ∀ x ∈ C, VacGood R.program q x.1) :
    SlFree Cat K R q (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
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
  have e₄ : ({ rbo.1 with program := nV.2 } : Record).Extends R := slExt_trans (slJuxtStep_ext ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)) e₅
  have e₃₀ : rbo.1.Extends ({ rbo.1 with program := nV.2 } : Record) :=
    extends_program_sl rbo.1 (slRegroupNodes_grow _ _)
  have e₃ : rbo.1.Extends R := slExt_trans e₃₀ e₄
  have e₂ : rbc.1.Extends R := slExt_trans (slRegroupOut_ext V cf rbc) e₃
  have e₁ : rbg.1.Extends R := slExt_trans (slCupChain_ext _ _ rbg) e₂
  have e₀ : rb.1.Extends R := slExt_trans (slRegroup_ext _ rb) e₁
  have eR : rf.1.Extends rbo.1 := slExt_trans (slBoxOf_ext ops scale s t N rf.1) (slExt_trans (slRegroup_ext _ rb)
    (slExt_trans (slCupChain_ext _ _ rbg) (slRegroupOut_ext V cf rbc)))
  have F₀ := slFree_boxOf hB hFR hq ops scale s t N rf.1 e₀ h.1 ht
  have F₁ := slFree_regroup hB hFR hq _ rb e₁ F₀ fun x hx => hc x (List.mem_reverse.mp hx)
  have F₂ := slFree_cupChain hB hFR hq rf.1.program _ rbg e₂ F₁ hcups
  have F₃ := slFree_regroupOut hB hFR hq V cf rbc e₃ F₂ hV hC
  have hRp : ∃ more, R.program = nV.2 ++ more := e₄.program.imp fun m hm => hm
  have hgood := slRegroupNodes_good rbo.1.program V hRp F₃.1 hV
  obtain ⟨m, hm⟩ := slRegroupNodes_grow rbo.1.program V
  have hlt : rf.2.node < rbo.1.exprs.length := by
    obtain ⟨n', hn'⟩ := eR.exprs; rw [hn', List.length_append]; have := h.2.1; omega
  have hJ : SlFree Cat K R q ({ rbo.1 with program := nV.2 }, rf.2) :=
    ⟨by
      show q < nV.2.length
      have h3 : q < rbo.1.program.length := F₃.1
      have hl : nV.2.length = rbo.1.program.length + m.length := by rw [hnV, hm, List.length_append]
      omega, hlt, h.2.2⟩
  have F₄ := slFree_juxt hB hFR hq ops rbo.2 _ e₅ hJ ⟨F₃.2.1, F₃.2.2⟩
  have F₅ := slFree_rotItems hB hFR hq ops V' rj e₆ F₄
  exact slFree_closeItems hB hFR hq i₀ V' rr hext F₅ fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hgood p hp

end Steps

end SymPlGH.Paper.Section14Record
