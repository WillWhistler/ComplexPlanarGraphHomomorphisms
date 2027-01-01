module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRot
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The steps of the shaded doubled leaf keep a node away from the contents (Lemma 14.40)

Along the operations of the move on a node with its form, the node of the form keeps avoiding a node `q` of a record
`R` that extends the records of the steps (`SlFree`), when the nodes of the program that the steps refer to do not
reach `q`: rotations (`slFree_rotItems`), closings (`slFree_closeItems`, `slFree_stubCloses`), cups
(`slFree_cupChain`), regroupings (`slFree_regroup`), the juxtaposition (`slFree_juxt`) and the box of a closed tree
whose nodes do not reach `q` (`slFree_boxOf`). The nodes that the move appends to the program for the duals of the
strings of the items do not reach `q` when the items do not (`slNearNode_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

variable (Cat K) in
/-- **The node of a form avoids `q` in the record `R`**, the program of the step lying past `q`. -/
def SlFree (R : Record) (q : ℕ) (rf : Record × BVForm) : Prop :=
  q < rf.1.program.length ∧ rf.2.node < rf.1.exprs.length ∧ R.VacNodeFree Cat K q rf.2.node ∧
    R.VacLegsFree K q rf.2.node

section Ext

theorem exprs_of_ext_sl {s R : Record} (h : s.Extends R) {j : ℕ} {e : ENode} (hj : s.exprs[j]? = some e) :
    R.exprs[j]? = some e := by
  obtain ⟨new, hn⟩ := h.exprs
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
  rw [hn, List.getElem?_append_left hlt]; exact hj

theorem exprs_of_ext_sl' {s R : Record} (h : s.Extends R) {j : ℕ} {e : ENode} (hj : s.exprs[j]? = some e) :
    R.exprs[j]? = some e := exprs_of_ext_sl h hj

/-- The node at a place of the pushed nodes. -/
theorem pushExprs_getElem_sl (s : Record) (es : List ENode) (k : ℕ) (hk : k < es.length) :
    (s.pushExprs es).exprs[s.exprs.length + k]? = some es[k] := by
  rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hk]

end Ext

theorem Record.slVacFree_plain' {R : Record} {q : ℕ} (hB : Backward R.program) (hFR : Cat.FlatReach)
    (hq : q < R.program.length) {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e)
    (hp : VacPlain (VacGood R.program q) (fun a => R.VacNodeFree Cat K q a ∧ R.VacLegsFree K q a) j e) :
    R.VacNodeFree Cat K q j ∧ R.VacLegsFree K q j := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  exact R.vacFree_plain hB hFR hq hj (hej ▸ hp)

section Steps

variable {R : Record} {q : ℕ} (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length)
include hB hFR hq

omit hB hFR hq in
/-- **A node appended for the dual of the string of a node that does not reach `q`** does not reach `q`. -/
theorem slNearNode_good {ws : WordProgram} (p : ℕ) (inv : Bool) (hR : ∃ more, R.program = (slNearNode ws p inv).2 ++ more)
    (hlen : q < ws.length) (hp : VacGood R.program q p) : VacGood R.program q (slNearNode ws p inv).1 := by
  obtain ⟨more, hR⟩ := hR
  unfold slNearNode at hR ⊢
  split
  · exact hp
  · rename_i hi
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at hR
    have hL : ws.length < R.program.length := by rw [hR]; simp
    exact slGood_dual hL (by omega) (by rw [getD_of_prefix hR (by simp)]; simp) hp

theorem slFree_rotItem {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm)
    (hext : (slRotItem ops x rf).1.Extends R) (h : SlFree Cat K R q rf) : SlFree Cat K R q (slRotItem ops x rf) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  set r₁ : Record := { rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 } with hr₁
  have hout : slRotItem ops x rf = (r₁.pushExprs (rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length),
      rotateForm ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1) := rfl
  rw [hout] at hext ⊢
  have hrot := pushExprs_getElem_sl r₁ (rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length) 4 (by simp [rotateNodes])
  have hnode : (rotateForm ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1).node = r₁.exprs.length + 4 := rfl
  have hl₁ : r₁.exprs.length = rf.1.exprs.length := rfl
  obtain ⟨m, hm⟩ := slNearNode_grow rf.1.program x.1 x.2
  refine ⟨?_, ?_, ?_⟩
  · rw [Record.pushExprs_program]; show q < (slNearNode rf.1.program x.1 x.2).2.length
    rw [hm, List.length_append]; omega
  · rw [hnode, Record.pushExprs_exprs, List.length_append]; simp [rotateNodes]
  · rw [hnode]
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext hrot) ⟨by show rf.2.node < rf.1.exprs.length + 4; omega, h₃, h₄⟩

theorem slFree_rotItems {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    (slRotItems ops xs rf).1.Extends R → SlFree Cat K R q rf → SlFree Cat K R q (slRotItems ops xs rf)
  | [], _, _, h => h
  | x :: xs, rf, hext, h => by
    simp only [slRotItems] at hext ⊢
    have h₁ : (slRotItem ops x rf).1.Extends R := slExt_trans (slRotItems_extends ops xs _) hext
    exact slFree_rotItems ops xs _ hext (slFree_rotItem hB hFR hq ops x rf h₁ h)

theorem slFree_closeStep (i p : ℕ) (rf : Record × BVForm) (hext : (closeStep i p rf).1.Extends R)
    (h : SlFree Cat K R q rf) (hp : VacGood R.program q p) : SlFree Cat K R q (closeStep i p rf) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hc := pushExprs_getElem_sl rf.1 [.close rf.2.map i p, .close rf.2.node i p] 1 (by simp)
  refine ⟨by simpa [closeStep, Record.pushExprs_program] using h₁, ?_, ?_⟩
  · show rf.1.exprs.length + 1 < (rf.1.pushExprs _).exprs.length
    rw [Record.pushExprs_exprs, List.length_append]; simp
  · show R.VacNodeFree Cat K q (rf.1.exprs.length + 1) ∧ R.VacLegsFree K q (rf.1.exprs.length + 1)
    exact Record.vacFree_close hB hFR hq (exprs_of_ext_sl hext hc) (by omega) hp h₃ h₄

theorem slFree_cupAtStep (k p : ℕ) (rf : Record × BVForm) (hext : (cupAtStep k p rf).1.Extends R)
    (h : SlFree Cat K R q rf) (hp : VacGood R.program q p) : SlFree Cat K R q (cupAtStep k p rf) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hc := pushExprs_getElem_sl rf.1 [.placeCup p rf.2.map k, .placeCup p rf.2.node k] 1 (by simp)
  refine ⟨by simpa [cupAtStep, Record.pushExprs_program] using h₁, ?_, ?_⟩
  · show rf.1.exprs.length + 1 < (rf.1.pushExprs (cupNodes rf.2 k p)).exprs.length
    rw [Record.pushExprs_exprs, List.length_append]; simp [cupNodes]
  · show R.VacNodeFree Cat K q (rf.1.exprs.length + 1) ∧ R.VacLegsFree K q (rf.1.exprs.length + 1)
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext hc) ⟨hp, by omega, h₃, h₄⟩

omit hB hFR hq in
theorem slCloseItems_ext (i₀ : ℕ) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    rf.1.Extends (slCloseItems i₀ xs rf).1
  | [], rf => Record.Extends.refl' _
  | x :: xs, rf => by
    simp only [slCloseItems, closeStep]
    exact slExt_trans (slExt_trans (extends_program_sl rf.1 (slNearNode_grow _ _ _))
      (pushExprs_extends_sl _ _)) (slCloseItems_ext i₀ xs (_, _))

theorem slFree_closeItems (i₀ : ℕ) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    (slCloseItems i₀ xs rf).1.Extends R → SlFree Cat K R q rf → (∀ x ∈ xs, VacGood R.program q x.1) →
    SlFree Cat K R q (slCloseItems i₀ xs rf)
  | [], _, _, h, _ => h
  | x :: xs, rf, hext, h, hg => by
    simp only [slCloseItems] at hext ⊢
    set nq := slNearNode rf.1.program x.1 x.2 with hnq
    set rf' := closeStep (i₀ + slLetters rf.1.program xs) nq.1 ({ rf.1 with program := nq.2 }, rf.2) with hrf'
    have he' : rf'.1.Extends R := slExt_trans (slCloseItems_ext i₀ xs _) hext
    have hR : ∃ more, R.program = nq.2 ++ more := by
      obtain ⟨m, hm⟩ := he'.program
      exact ⟨m, by rw [hm, hrf']; simp [closeStep, Record.pushExprs_program]⟩
    have hgood := slNearNode_good x.1 x.2 hR h.1 (hg x List.mem_cons_self)
    obtain ⟨m, hm⟩ := slNearNode_grow rf.1.program x.1 x.2
    have h' : SlFree Cat K R q ({ rf.1 with program := nq.2 }, rf.2) :=
      ⟨by show q < nq.2.length; rw [hnq, hm, List.length_append]; have := h.1; omega, h.2.1, h.2.2⟩
    exact slFree_closeItems i₀ xs _ hext (slFree_closeStep hB hFR hq _ _ _ he' h' hgood)
      fun y hy => hg y (List.mem_cons_of_mem _ hy)

theorem slFree_cupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    (slCupChain ws cs rf).1.Extends R → SlFree Cat K R q rf → (∀ c ∈ cs, VacGood R.program q c.2.2.1) →
    SlFree Cat K R q (slCupChain ws cs rf)
  | [], _, _, h, _ => h
  | (a, k, p, inv) :: rest, rf, hext, h, hg => by
    simp only [slCupChain] at hext ⊢
    set nq := slNearNode rf.1.program p inv with hnq
    set rf' := cupAtStep k nq.1 ({ rf.1 with program := nq.2 }, rf.2) with hrf'
    have he' : rf'.1.Extends R := slExt_trans (slCupChain_ext ws rest _) hext
    have hR : ∃ more, R.program = nq.2 ++ more := by
      obtain ⟨m, hm⟩ := he'.program
      exact ⟨m, by rw [hm, hrf']; simp [cupAtStep, Record.pushExprs_program]⟩
    have hgood := slNearNode_good p inv hR h.1 (hg _ List.mem_cons_self)
    obtain ⟨m, hm⟩ := slNearNode_grow rf.1.program p inv
    have h' : SlFree Cat K R q ({ rf.1 with program := nq.2 }, rf.2) :=
      ⟨by show q < nq.2.length; rw [hnq, hm, List.length_append]; have := h.1; omega, h.2.1, h.2.2⟩
    exact slFree_cupChain ws rest _ hext (slFree_cupAtStep hB hFR hq _ _ _ he' h' hgood)
      fun c hc => hg c (List.mem_cons_of_mem _ hc)

omit hB hFR hq in
theorem slStubCloses_ext : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    rf.1.Extends (slStubCloses l its rf).1
  | [], _, rf => Record.Extends.refl' _
  | (key, p, inv) :: rest, its, rf => by
    simp only [slStubCloses, closeStep]
    exact slExt_trans (slExt_trans (extends_program_sl rf.1 (slNearNode_grow _ _ _))
      (pushExprs_extends_sl _ _)) (slStubCloses_ext rest _ (_, _))

theorem slFree_stubCloses : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    (slStubCloses l its rf).1.Extends R → SlFree Cat K R q rf → (∀ x ∈ l, VacGood R.program q x.2.1) →
    SlFree Cat K R q ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1)
  | [], _, _, _, h, _ => h
  | (key, p, inv) :: rest, its, rf, hext, h, hg => by
    simp only [slStubCloses] at hext ⊢
    set nq := slNearNode rf.1.program p inv with hnq
    set rf' := closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
      ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) nq.1 ({ rf.1 with program := nq.2 }, rf.2)
      with hrf'
    have he' : rf'.1.Extends R := slExt_trans (slStubCloses_ext rest _ _) hext
    have hR : ∃ more, R.program = nq.2 ++ more := by
      obtain ⟨m, hm⟩ := he'.program
      exact ⟨m, by rw [hm, hrf']; simp [closeStep, Record.pushExprs_program]⟩
    have hgood := slNearNode_good p inv hR h.1 (hg _ List.mem_cons_self)
    obtain ⟨m, hm⟩ := slNearNode_grow rf.1.program p inv
    have h' : SlFree Cat K R q ({ rf.1 with program := nq.2 }, rf.2) :=
      ⟨by show q < nq.2.length; rw [hnq, hm, List.length_append]; have := h.1; omega, h.2.1, h.2.2⟩
    exact slFree_stubCloses rest _ _ hext (slFree_closeStep hB hFR hq _ _ _ he' h' hgood)
      fun c hc => hg c (List.mem_cons_of_mem _ hc)

omit hB hFR hq in
/-- **The nodes appended for the duals of the strings of a list of nodes that do not reach `q`** do not reach
`q`. -/
theorem slRegroupNodes_good : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (∃ more, R.program = (slRegroupNodes ws cs).2 ++ more) → q < ws.length →
    (∀ x ∈ cs, VacGood R.program q x.1) → ∀ p ∈ (slRegroupNodes ws cs).1, VacGood R.program q p
  | _, [], _, _, _, p, hp => by simp [slRegroupNodes] at hp
  | ws, x :: xs, hR, hlen, hg, p, hp => by
    simp only [slRegroupNodes, List.mem_cons] at hR hp
    obtain ⟨m₂, h₂⟩ := slRegroupNodes_grow (slNearNode ws x.1 x.2).2 xs
    obtain ⟨m₁, h₁⟩ := slNearNode_grow ws x.1 x.2
    obtain ⟨more, hR⟩ := hR
    rcases hp with rfl | hp
    · exact slNearNode_good x.1 x.2 ⟨m₂ ++ more, by rw [hR, h₂, List.append_assoc]⟩ hlen
        (hg x List.mem_cons_self)
    · exact slRegroupNodes_good _ xs ⟨more, hR⟩ (by rw [h₁, List.length_append]; omega)
        (fun y hy => hg y (List.mem_cons_of_mem _ hy)) p hp

/-- **The identities on nodes that do not reach `q`**, written from the address `b`: the root avoids `q`. -/
theorem slIdents_vacFree : ∀ (b : ℕ) (qs : List ℕ), qs ≠ [] →
    (∀ k (hk : k < (slIdents b qs).length), R.exprs[b + k]? = some (slIdents b qs)[k]) →
    (∀ p ∈ qs, VacGood R.program q p) →
    0 < (slIdents b qs).length ∧ R.VacNodeFree Cat K q (b + (slIdents b qs).length - 1) ∧
      R.VacLegsFree K q (b + (slIdents b qs).length - 1)
  | _, [], hne, _, _ => absurd rfl hne
  | b, [p], _, hR, hg => by
    have h0 := hR 0 (by simp [slIdents])
    simp only [slIdents, List.length_singleton, Nat.add_zero, List.getElem_singleton] at h0 ⊢
    refine ⟨by omega, ?_⟩
    rw [show b + 1 - 1 = b by omega]
    exact Record.slVacFree_plain' hB hFR hq h0 (hg p List.mem_cons_self)
  | b, p :: p' :: ps, _, hR, hg => by
    set I := slIdents (b + 1) (p' :: ps) with hI
    have hlen : (slIdents b (p :: p' :: ps)).length = I.length + 2 := by simp [slIdents, hI]
    have hR' : ∀ k (hk : k < I.length), R.exprs[b + 1 + k]? = some I[k] := by
      intro k hk
      have := hR (k + 1) (by omega)
      simp only [slIdents] at this
      rw [show b + (k + 1) = b + 1 + k by omega] at this
      rw [this]; congr 1
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_left hk]
    obtain ⟨hpos, hf, hl⟩ := slIdents_vacFree (b + 1) (p' :: ps) (by simp) hR'
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    have hb0 : R.exprs[b]? = some (.ident p) := by
      have := hR 0 (by omega); simpa [slIdents] using this
    have fb := Record.slVacFree_plain' (K := K) hB hFR hq hb0 (hg p List.mem_cons_self)
    have hlast := hR (I.length + 1) (by omega)
    have e₁ : (slIdents b (p :: p' :: ps))[I.length + 1]'(by omega) = .mtensor b (b + I.length) := by
      simp [slIdents, hI]
    rw [e₁] at hlast
    rw [hlen, show b + (I.length + 2) - 1 = b + (I.length + 1) by omega]
    refine ⟨by omega, Record.slVacFree_plain' hB hFR hq hlast ⟨by omega, by omega, fb, ?_⟩⟩
    rw [show b + I.length = b + 1 + I.length - 1 by omega]; exact ⟨hf, hl⟩

end Steps

end SymPlGH.Paper.Section14Record
