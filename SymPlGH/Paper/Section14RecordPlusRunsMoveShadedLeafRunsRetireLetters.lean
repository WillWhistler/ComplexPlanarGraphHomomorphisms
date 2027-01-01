module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLowNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentRetire
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetireRow

/-!
# The letters written by the retirement of a closed tree (Lemma 14.40)

The closings of a content by items write duals only (`slCloseItems_noLetters`). So the letters that the retirement of
a closed tree writes are the letter of its box, the string of its bank wire, written first (`slRetBox_letter_eq`), and
the letters of the bank wires of the juxtaposition, written after the nodes of its block (`slRetire_letter_cases`).
At such a letter of the juxtaposition the content of the retirement avoids the letter when the content and the box
before the juxtaposition do (`slFree_retire_juxt`): the juxtaposition reads only the nodes of the two forms
(`slFree_juxt_of`), and the rotations and closings that follow read the nodes of the block, which precede it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The closings of a content by items write no letter.** -/
theorem slCloseItems_noLetters (i₀ : ℕ) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    ∃ m, (slCloseItems i₀ xs rf).1.program = rf.1.program ++ m ∧ NoLetters m
  | [], rf => ⟨[], by simp [slCloseItems], noLetters_nil⟩
  | x :: xs, rf => by
      obtain ⟨m₁, h₁, n₁⟩ := slNearNode_noLetters rf.1.program x.1 x.2
      obtain ⟨m₂, h₂, n₂⟩ := slCloseItems_noLetters i₀ xs
        (closeStep (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program x.1 x.2).1
          ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))
      refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
      simp only [slCloseItems]
      rw [h₂]
      simp only [closeStep, Record.pushExprs_program]
      rw [h₁, List.append_assoc]

/-- **The regroupings of a box along an optional output list write no letter.** -/
theorem slRegroupOut_noLetters (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    ∃ m, (slRegroupOut V cf rf).1.program = rf.1.program ++ m ∧ NoLetters m := by
  cases cf with
  | none => exact ⟨[], by simp [slRegroupOut], noLetters_nil⟩
  | some C => exact slRegroup_noLetters _ rf

/-- The nodes of the duals of the strings of a list of nodes lie on the program that holds them. -/
theorem slRegroupNodes_lt_len : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)), (∀ x ∈ cs, x.1 < ws.length) →
    ∀ p ∈ (slRegroupNodes ws cs).1, p < (slRegroupNodes ws cs).2.length
  | _, [], _, p, hp => by simp [slRegroupNodes] at hp
  | ws, x :: xs, h, p, hp => by
    obtain ⟨m₁, h₁⟩ := slRegroupNodes_grow (slNearNode ws x.1 x.2).2 xs
    have hx : x.1 < ws.length := h x List.mem_cons_self
    have hn : (slNearNode ws x.1 x.2).1 < (slNearNode ws x.1 x.2).2.length ∧
        ws.length ≤ (slNearNode ws x.1 x.2).2.length := by
      unfold slNearNode; split <;> simp <;> omega
    simp only [slRegroupNodes, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · rw [h₁, List.length_append]; omega
    · exact slRegroupNodes_lt_len _ xs (fun y hy => by
        have := h y (List.mem_cons_of_mem _ hy); omega) p hp

/-- A letter of a program at a node of a prefix is a letter of the prefix. -/
theorem letter_of_prefix {ws W : WordProgram} (h : ∃ more, ws = W ++ more) {q : ℕ} (hq : q < W.length)
    (hl : ∃ c o, ws.getD q .empty = .letter c o) : ∃ c o, W.getD q .empty = .letter c o := by
  obtain ⟨more, rfl⟩ := h
  obtain ⟨c, o, h⟩ := hl
  refine ⟨c, o, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq] at h
  rw [List.getD_eq_getElem?_getD]; exact h

/-- A letter of a program lies on it. -/
theorem letter_lt_length {ws : WordProgram} {q : ℕ} (hl : ∃ c o, ws.getD q .empty = .letter c o) :
    q < ws.length := by
  obtain ⟨c, o, h⟩ := hl
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  cases h

section Letters

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
  (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
  (rf : Record × BVForm)

/-- **The only letter of the regrouped box of a retirement after the program of the content is the letter of the
box**, the first node it writes, for a closed tree other than the empty equality. -/
theorem slRetBox_letter_eq {q : ℕ} (hq : rf.1.program.length ≤ q)
    (hl : ∃ c o, (slRetBox ops scale s t t₀ N stubs V cf rf).1.program.getD q .empty = .letter c o) :
    q = rf.1.program.length ∧ t.isEmptyEquality = false := by
  set B := slBoxOf ops scale s t N rf.1 with hB
  obtain ⟨mG, hG, nG⟩ := slRegroup_noLetters t₀.clearStubs.contour.reverse B
  obtain ⟨mC, hC, nC⟩ := slCupChain_noLetters rf.1.program (slStubCups rf.1.program t₀ stubs)
    (slRegroup t₀.clearStubs.contour.reverse B)
  obtain ⟨mO, hO, nO⟩ := slRegroupOut_noLetters V cf (slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs)
    (slRegroup t₀.clearStubs.contour.reverse B))
  have hc : (slRetBox ops scale s t t₀ N stubs V cf rf).1.program = (slRegroupOut V cf (slCupChain rf.1.program
      (slStubCups rf.1.program t₀ stubs) (slRegroup t₀.clearStubs.contour.reverse B))).1.program := rfl
  rw [hc, hO, hC, hG] at hl
  obtain ⟨-, hl⟩ := letter_lt_of_noLetters nO hl
  obtain ⟨-, hl⟩ := letter_lt_of_noLetters nC hl
  obtain ⟨hlt, hl⟩ := letter_lt_of_noLetters nG hl
  cases he : t.isEmptyEquality
  · have hBp : B.1.program = rf.1.program ++ [.letter (K.wire N).1 (K.wire N).2] := by
      rw [hB]; unfold slBoxOf; rw [if_neg (by simp [he])]
      simp [slBoxStep, Record.pushExprs_program]
    rw [hBp] at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    exact ⟨by omega, rfl⟩
  · exfalso
    have hBp : B.1.program = rf.1.program := by
      rw [hB]; unfold slBoxOf; rw [if_pos (by simp [he])]
      simp [slUnitBox, Record.pushExprs_program]
    rw [hBp] at hlt
    omega

/-- **The letters written by the retirement of a closed tree**: past the program of the content, a letter is the
letter of the box, or a letter of a bank wire of the juxtaposition, written after the nodes of the block. -/
theorem slRetire_letter_cases {q : ℕ} (hq : rf.1.program.length ≤ q)
    (hl : ∃ c o, (slRetire ops scale s t t₀ N stubs V nX cf rf).1.program.getD q .empty = .letter c o) :
    (q = rf.1.program.length ∧ t.isEmptyEquality = false) ∨
      ((slRetNV ops scale s t t₀ N stubs V cf rf).2.length ≤ q ∧
        q < (slRetJ ops scale s t t₀ N stubs V cf rf).1.program.length) := by
  set rj := slRetJ ops scale s t t₀ N stubs V cf rf with hrj
  set V' := (slRetNV ops scale s t t₀ N stubs V cf rf).1.map fun q => (q, true) with hV'
  obtain ⟨mR, hR, nR⟩ := Record.slRotItems_noLetters ops V' rj
  obtain ⟨mL, hL, nL⟩ := slCloseItems_noLetters (slRetI₀ t₀ V nX rf) V' (slRotItems ops V' rj)
  rw [slRetire_eq, hL, hR] at hl
  obtain ⟨-, hl⟩ := letter_lt_of_noLetters nL hl
  obtain ⟨hlt, hl⟩ := letter_lt_of_noLetters nR hl
  by_cases hlo : (slRetNV ops scale s t t₀ N stubs V cf rf).2.length ≤ q
  · exact .inr ⟨hlo, hlt⟩
  · left
    have hJ : ∃ more, rj.1.program = (slRetNV ops scale s t t₀ N stubs V cf rf).2 ++ more :=
      (slJuxtStep_ext ops (slRetBox ops scale s t t₀ N stubs V cf rf).2
        ({ (slRetBox ops scale s t t₀ N stubs V cf rf).1 with program := (slRetNV ops scale s t t₀ N stubs V cf rf).2 },
          rf.2)).program
    have h₁ := letter_of_prefix hJ (by omega) hl
    obtain ⟨mV, hmV, nV⟩ := slRegroupNodes_noLetters (slRetBox ops scale s t t₀ N stubs V cf rf).1.program V
    have hV : (slRetNV ops scale s t t₀ N stubs V cf rf).2 =
        (slRetBox ops scale s t t₀ N stubs V cf rf).1.program ++ mV := hmV
    rw [hV] at h₁
    obtain ⟨-, h₂⟩ := letter_lt_of_noLetters nV h₁
    exact slRetBox_letter_eq ops scale s t t₀ N stubs V cf rf hq h₂

end Letters

section Juxt

variable {R : Record} {q : ℕ} (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length)
include hB hFR hq

/-- **The juxtaposition of two nodes that avoid `q`** avoids `q`, for a node `q` on the program of the
juxtaposition. -/
theorem slFree_juxt_of {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) (rf : Record × BVForm)
    (hext : (slJuxtStep ops f₂ rf).1.Extends R) (hq' : q < (slJuxtStep ops f₂ rf).1.program.length)
    (h₁ : rf.2.node < rf.1.exprs.length ∧ R.VacNodeFree Cat K q rf.2.node ∧ R.VacLegsFree K q rf.2.node)
    (h₂ : f₂.node < rf.1.exprs.length ∧ R.VacNodeFree Cat K q f₂.node ∧ R.VacLegsFree K q f₂.node) :
    SlFree Cat K R q (slJuxtStep ops f₂ rf) := by
  obtain ⟨hn, h₃, h₄⟩ := h₁
  refine ⟨hq', ?_, ?_⟩
  · unfold slJuxtStep
    simp only
    rw [Record.pushExprs_exprs, List.length_append]; simp [juxtNodes]
  · unfold slJuxtStep at hext ⊢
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
    simp only [juxtNodes] at hj
    show R.VacNodeFree Cat K q (r₁.exprs.length + 4) ∧ R.VacLegsFree K q (r₁.exprs.length + 4)
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext hj) ⟨by omega, by omega, ⟨h₃, h₄⟩, h₂.2⟩

/-- **The retirement of a closed tree avoids a letter of its juxtaposition**, when the content and the regrouped box
avoid it, the block lying on the program of the content. -/
theorem slFree_retire_juxt {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hext : (slRetire ops scale s t t₀ N stubs V nX cf rf).1.Extends R)
    (hlo : (slRetNV ops scale s t t₀ N stubs V cf rf).2.length ≤ q)
    (hhi : q < (slRetJ ops scale s t t₀ N stubs V cf rf).1.program.length)
    (hrf : rf.2.node < rf.1.exprs.length ∧ R.VacNodeFree Cat K q rf.2.node ∧ R.VacLegsFree K q rf.2.node)
    (hbox : (slRetBox ops scale s t t₀ N stubs V cf rf).2.node <
        (slRetBox ops scale s t t₀ N stubs V cf rf).1.exprs.length ∧
      R.VacNodeFree Cat K q (slRetBox ops scale s t t₀ N stubs V cf rf).2.node ∧
      R.VacLegsFree K q (slRetBox ops scale s t t₀ N stubs V cf rf).2.node)
    (hV : ∀ x ∈ V, x.1 < rf.1.program.length) :
    SlFree Cat K R q (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  set rbo := slRetBox ops scale s t t₀ N stubs V cf rf with hrbo
  set nV := slRetNV ops scale s t t₀ N stubs V cf rf with hnV
  set V' := nV.1.map fun q => (q, true) with hV'
  set rj := slRetJ ops scale s t t₀ N stubs V cf rf with hrj
  set rr := slRotItems ops V' rj with hrr
  have hret : slRetire ops scale s t t₀ N stubs V nX cf rf = slCloseItems (slRetI₀ t₀ V nX rf) V' rr :=
    slRetire_eq ops scale s t t₀ N stubs V nX cf rf
  rw [hret] at hext ⊢
  have e₆ : rr.1.Extends R := slExt_trans (slCloseItems_ext _ V' rr) hext
  have e₅ : rj.1.Extends R := slExt_trans (slRotItems_extends ops V' rj) e₆
  have eR : rf.1.Extends rbo.1 := slExt_trans (slBoxOf_ext ops scale s t N rf.1) (slExt_trans (slRegroup_ext _ _)
    (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext V cf _)))
  have hlt : rf.2.node < rbo.1.exprs.length := by
    obtain ⟨n', hn'⟩ := eR.exprs; rw [hn', List.length_append]; have := hrf.1; omega
  have F₄ : SlFree Cat K R q rj :=
    slFree_juxt_of hB hFR hq ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2) e₅ hhi
      ⟨hlt, hrf.2⟩ hbox
  have F₅ := slFree_rotItems hB hFR hq ops V' rj e₆ F₄
  have hVb : ∀ x ∈ V, x.1 < rbo.1.program.length := by
    obtain ⟨m, hm⟩ := eR.program
    intro x hx; rw [hm, List.length_append]; have := hV x hx; omega
  exact slFree_closeItems hB hFR hq _ V' rr hext F₅ fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := slRegroupNodes_lt_len rbo.1.program V hVb p hp
    have e : (slRegroupNodes rbo.1.program V).2.length = nV.2.length := rfl
    rw [e] at this
    exact slGood_lt hB hq (by show p < q; omega)

end Juxt

end SymPlGH.Paper.Section14Record
