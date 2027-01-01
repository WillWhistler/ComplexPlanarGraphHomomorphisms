module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvOps
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvNodes
public import SymPlGH.Paper.Section14RecordMoveShadedFormsClose

/-!
# A closing of a content keeps the invariants of the expressions (proof of Lemma 14.23, `Boxes`, closing)

A closing of the content of a face at a letter, against the string of a node or of its dual (written to the program),
with the stored form (`Record.sbClose`), replaces the content and its form (`sbClose_swap`), and keeps the invariants of
the expressions and forms through the contents (`Record.GState.sbClose_step`), when the content has, at that letter, a
cut followed by items spelling the string and its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The node read by a closing. -/
def closeNode (s : Record) (p : ℕ) (dual : Bool) : ℕ := if dual then s.program.length else p

/-- **A closing replaces the content of the face and its form.** -/
theorem sbClose_swap {s : Record} {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (pos p : ℕ) (dual : Bool) :
    s.FaceSwap (s.sbClose fi pos p dual) fi fm ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
      [.close fm.map pos (closeNode s p dual), .close fm.node pos (closeNode s p dual)] := by
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have key : ∀ s₀ : Record, s₀.exprs = s.exprs → s₀.forms = s.forms → s₀.faces = s.faces →
      (∃ more, s₀.program = s.program ++ more) → ∀ q : ℕ,
      s.FaceSwap (((s₀.pushExprs [.close fm.map pos q, .close fm.node pos q]).setContent fi
        (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩) fi fm
        ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ [.close fm.map pos q, .close fm.node pos q] := by
    intro s₀ he hfo' hfa ⟨more, hm⟩ q
    refine ⟨⟨more, by simp [Record.setForm, Record.setContent, Record.pushExprs_program, hm]⟩,
      by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs, he],
      by simp [Record.setForm, Record.setContent, Record.pushExprs_forms, hfo'],
      by simp [Record.setForm, Record.setContent, Record.pushExprs_faces, hfa], hfi, hnode.symm, hmem,
      ⟨by simp, by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs, he]⟩,
      ⟨le_refl _, by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs, he]⟩, by simp,
      ⟨[], ?_, List.nodup_nil, by simp⟩, rfl⟩
    simp only [List.flatMap_cons, List.flatMap_nil, ENode.argRefs, ENode.refs, List.cons_append, List.nil_append,
      List.append_nil]
    exact List.Perm.swap _ _ _
  cases dual
  · have hrw : s.sbClose fi pos p false = ((s.pushExprs [.close fm.map pos p, .close fm.node pos p]).setContent fi
        (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
      unfold Record.sbClose; simp only [Bool.false_eq_true, if_false]; rw [hfo]
    rw [hrw]
    exact key s rfl rfl rfl ⟨[], by simp⟩ p
  · set s₀ : Record := { s with program := s.program ++ [WordNode.dual p] }
    have hf₀ : s₀.formOfNode (s₀.contentOf fi) = some fm := hfo
    have hrw : s.sbClose fi pos p true = ((s₀.pushExprs [.close fm.map pos s.program.length,
        .close fm.node pos s.program.length]).setContent fi (s.exprs.length + 1)).setForm fm.node
        ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
      unfold Record.sbClose; simp only [if_true]; rw [hf₀]
    rw [hrw]
    exact key s₀ rfl rfl rfl ⟨_, rfl⟩ _

/-- **Below the nodes of a closing.** -/
theorem below_close {s s' : Record} (hBk : s.ExprsBackward) {q m cn pos : ℕ}
    (he : s'.exprs = s.exprs ++ [.close m pos q, .close cn pos q])
    (hm : m < s.exprs.length) (hcn : cn < s.exprs.length) :
    s'.below (s'.exprs.length + 1) (s.exprs.length + 1) = [s.exprs.length + 1] ++ s.below (s.exprs.length + 1) cn ∧
      s'.below (s'.exprs.length + 1) s.exprs.length = [s.exprs.length] ++ s.below (s.exprs.length + 1) m := by
  set n := s.exprs.length with hn
  have hl : s'.exprs.length + 1 = n + 3 := by rw [he]; simp [hn]
  have g0 : s'.exprs[n]? = some (.close m pos q) := by
    rw [he, List.getElem?_append_right (by omega)]; simp [hn]
  have g1 : s'.exprs[n + 1]? = some (.close cn pos q) := by
    rw [he, List.getElem?_append_right (by omega)]; simp [hn]
  have old : ∀ F u, u < n → n < F → s'.below F u = s.below (n + 1) u := by
    intro F u hu hF
    rw [below_append_eq he hBk F u hu, below_fuel_eq hBk u F (n + 1) (by omega) (by omega)]
  rw [hl]
  refine ⟨?_, ?_⟩
  · rw [show n + 3 = (n + 2) + 1 from rfl, Record.FaceSwap.below_getD g1]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, old (n + 2) cn hcn (by omega)]
    rfl
  · rw [show n + 3 = (n + 2) + 1 from rfl, Record.FaceSwap.below_getD g0]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, old (n + 2) m hm (by omega)]
    rfl

theorem exprLegs_lt_of_some' {r : Record} {i : ℕ} {x : List Item × List Item}
    (h : r.exprLegs K i = some x) : i < r.exprs.length := by
  by_contra hi
  unfold Record.exprLegs at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at h
  cases h

theorem item_inProgram_append {ws : WordProgram} (more : WordProgram) {it : Item} (h : it.InProgram ws) :
    it.InProgram (ws ++ more) := by
  cases it with
  | node i b => show i < (ws ++ more).length; have : i < ws.length := h; simp; omega
  | wire a => trivial

theorem item_word_ne_of_prog {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {it : Item}
    (h : it.InProgram ws) : it.word ws ≠ [] := by
  cases it with
  | node i b =>
    have hi : i < ws.length := h
    cases b
    · exact hne i hi
    · simp only [Item.word, WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
      exact hne i hi
  | wire a => simp [Item.word]

/-- **The items of a node survive appending nodes.** -/
theorem legsAt_of_extends {r R : Record} (hO : OldExprs K r) (h : r.Extends R) {i : ℕ} {src tgt : List Item}
    (hl : r.LegsAt K i src tgt) : R.LegsAt K i src tgt := by
  obtain ⟨he, hs, ht, hon⟩ := hl
  have hi := exprLegs_lt_of_some' he
  obtain ⟨more, hm⟩ := h.program
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exprLegs_extend hO.detached h hO.backward hO.below (itemsOn_of_wellTyped hO.typed) i hi, he]
  · rw [nodeValue_extend hO.detached h hO.backward hO.below i hi, hm,
      itemsWord_append_prog _ _ _ (fun it hit => hon it (List.mem_append_left _ hit))]; exact hs
  · rw [nodeValue_extend hO.detached h hO.backward hO.below i hi, hm,
      itemsWord_append_prog _ _ _ (fun it hit => hon it (List.mem_append_right _ hit))]; exact ht
  · intro it hit; rw [hm]; exact item_inProgram_append _ (hon it hit)

theorem legsAt_of_wellTyped {r : Record} (hT : r.WellTyped K) {i : ℕ} {src tgt : List Item}
    (he : r.exprLegs K i = some (src, tgt)) : r.LegsAt K i src tgt := by
  obtain ⟨s', t', he', hs, ht, hon⟩ := hT i (exprLegs_lt_of_some' he)
  rw [he] at he'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
  exact ⟨he, hs, ht, hon⟩

/-- **The items of a closing node** at the split of the items of the node it closes. -/
theorem legsAt_close_at {R : Record} {i a pos p₀ : ℕ} (hi : i < R.exprs.length) (he : R.exprs[i] = .close a pos p₀)
    (ha : a < i) {src N UI F C : List Item} (hl : R.LegsAt K a src (N ++ (UI ++ F) ++ C))
    (hN : (itemsWord R.program N).length = pos) (hUI : itemsWord R.program UI = R.program.word p₀)
    (hF : itemsWord R.program F = WordNode.dualWord (R.program.word p₀))
    (hne : ∀ it ∈ N ++ UI ++ F, it.word R.program ≠ []) : R.LegsAt K i src (N ++ C) := by
  have ne : ∀ l : List Item, (∀ it ∈ l, it ∈ N ++ UI ++ F) → ∀ it ∈ l, it.word R.program ≠ [] :=
    fun l hl it hit => hne it (hl it hit)
  have s₁ : splitItems R.program pos (N ++ ((UI ++ F) ++ C)) = some (N, (UI ++ F) ++ C) := by
    rw [← hN]; exact splitItems_of_append _ _ _ (ne N (fun it h => by simp [h]))
  have hlenU : 2 * (R.program.word p₀).length = (itemsWord R.program (UI ++ F)).length := by
    rw [length_itemsWord_append, hUI, hF]; simp [WordNode.dualWord]; omega
  have s₂ : splitItems R.program (2 * (R.program.word p₀).length) ((UI ++ F) ++ C) = some (UI ++ F, C) := by
    rw [hlenU]
    exact splitItems_of_append _ _ _ (ne (UI ++ F) (fun it h => by simp only [List.mem_append] at h ⊢; tauto))
  rw [List.append_assoc] at hl
  exact legsAt_close hi he ha hl s₁ s₂ (by rw [itemsWord_append', hUI, hF])

namespace Record.GState

variable {s : Record}

/-- **A closing keeps the invariants of the expressions and forms through the contents**, when the content has, at
the letter `pos`, items `UI` spelling the string closed against and items `F` spelling its dual. -/
theorem sbClose_step (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) {pos p : ℕ} (hp : p < s.program.length) (dual : Bool)
    {S N UI F C : List Item} (hc : s.exprLegs K fm.node = some ([], N ++ (UI ++ F) ++ C))
    (hmap : s.exprLegs K fm.map = some (S, N ++ (UI ++ F) ++ C))
    (hN : (itemsWord s.program N).length = pos) (hUI : itemsWord s.program UI = closeWord s.program p dual)
    (hF : itemsWord s.program F = WordNode.dualWord (closeWord s.program p dual)) :
    (s.sbClose fi pos p dual).GState K Kt letters bank Gen ∧
      (s.sbClose fi pos p dual).formOfNode ((s.sbClose fi pos p dual).contentOf fi) =
        some ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ ∧
      (s.sbClose fi pos p dual).exprLegs K (s.exprs.length + 1) = some ([], N ++ C) ∧
      (s.sbClose fi pos p dual).exprLegs K s.exprs.length = some (S, N ++ C) ∧
      (s.sbClose fi pos p dual).exprs.length = s.exprs.length + 2 ∧
      (s.sbClose fi pos p dual).faces = s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 1)) := by
  have hr := hg.faceRot hfi hfo
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hsw := sbClose_swap hfi hfo pos p dual
  have hsnd := hg.sound fm hmem
  -- the record after the closing
  set R := s.sbClose fi pos p dual with hRdef
  set q := closeNode s p dual with hq
  have hRe : R.exprs = s.exprs ++ [.close fm.map pos q, .close fm.node pos q] := hsw.exprs
  have hRp : R.program = s.program ++ (if dual then [WordNode.dual p] else []) := by
    cases dual
    · show (s.sbClose fi pos p false).program = _
      unfold Record.sbClose; simp only [Bool.false_eq_true, if_false]; rw [hfo]
      simp [Record.setForm, Record.setContent, Record.pushExprs_program]
    · show (s.sbClose fi pos p true).program = _
      unfold Record.sbClose
      simp only [if_true]
      have hf₀ : ({ s with program := s.program ++ [WordNode.dual p] } : Record).formOfNode
          (({ s with program := s.program ++ [WordNode.dual p] } : Record).contentOf fi) = some fm := hfo
      rw [hf₀]
      simp [Record.setForm, Record.setContent, Record.pushExprs_program]
  have hlen : R.exprs.length = s.exprs.length + 2 := by rw [hRe]; simp
  have hext : s.Extends R := hsw.extends_
  have hwq : R.program.word q = closeWord s.program p dual := by
    rw [hRp]
    cases dual
    · simp [q, closeNode, closeWord, WordProgram.word_append _ _ hp]
    · simp only [q, closeNode, closeWord, if_true]
      rw [word_snoc]; rfl
  have hqlt : q < R.program.length := by
    rw [hRp]; cases dual
    · simpa [q, closeNode] using hp
    · simp [q, closeNode]
  have onS : ∀ it ∈ N ++ (UI ++ F) ++ C, it.InProgram s.program := fun it h =>
    (legsAt_of_wellTyped hg.old.typed hc).2.2.2 it (by simpa using h)
  have wr : ∀ l : List Item, (∀ it ∈ l, it.InProgram s.program) → itemsWord R.program l = itemsWord s.program l :=
    fun l h => by rw [hRp]; exact itemsWord_append_prog _ _ _ h
  have onN : ∀ it ∈ N, it.InProgram s.program := fun it h => onS it (by simp [h])
  have onU : ∀ it ∈ UI, it.InProgram s.program := fun it h => onS it (by simp [h])
  have onF : ∀ it ∈ F, it.InProgram s.program := fun it h => onS it (by simp [h])
  have hneR : ∀ it ∈ N ++ UI ++ F, it.word R.program ≠ [] := by
    intro it hit
    have hin : it.InProgram s.program := by
      simp only [List.mem_append] at hit
      rcases hit with (h | h) | h
      · exact onN it h
      · exact onU it h
      · exact onF it h
    rw [hRp, Item.word_append _ _ _ hin]
    exact item_word_ne_of_prog hg.ne hin
  have lc := legsAt_of_extends hg.old hext (legsAt_of_wellTyped hg.old.typed hc)
  have lm := legsAt_of_extends hg.old hext (legsAt_of_wellTyped hg.old.typed hmap)
  have g0 : R.exprs[s.exprs.length]'(by omega) = .close fm.map pos q := by simp only [hRe]; simp
  have g1 : R.exprs[s.exprs.length + 1]'(by omega) = .close fm.node pos q := by simp only [hRe]; simp
  have l0 := legsAt_close_at (by omega) g0 hsnd.2.1 lm (by rw [wr _ onN, hN]) (by rw [wr _ onU, hUI, hwq])
    (by rw [wr _ onF, hF, hwq]) hneR
  have l1 := legsAt_close_at (by omega) g1 (by have := hsnd.1; omega) lc (by rw [wr _ onN, hN])
    (by rw [wr _ onU, hUI, hwq]) (by rw [wr _ onF, hF, hwq]) hneR
  have hBR : Backward R.program := by
    rw [hRp]; cases dual
    · simpa using hg.old.backward
    · exact backwardS_snoc hg.old.backward (fun _ _ e => by cases e) (fun x e => by cases e; exact hp)
  have hbelowR : ∀ e ∈ R.exprs, e.NodesBelow R.program.length := by
    intro e he
    rw [hRe] at he
    rcases List.mem_append.mp he with he | he
    · exact ENode.nodesBelow_mono (by rw [hRp]; simp) e (hg.old.below e he)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact hqlt
  have hO' : OldExprs K R := ⟨hBR, hbelowR, wellTyped_extend hg.old hext fun i h₁ h₂ => by
    rw [hlen] at h₂
    rcases (show i = s.exprs.length ∨ i = s.exprs.length + 1 by omega) with rfl | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := l0; exact ⟨_, _, a1, a2, a3, a4⟩
    · obtain ⟨a1, a2, a3, a4⟩ := l1; exact ⟨_, _, a1, a2, a3, a4⟩, hg.old.detached⟩
  have hBk' : (s.sbClose fi pos p dual).ExprsBackward := by
    intro i hi c hc'
    rw [hlen] at hi
    by_cases hold : i < s.exprs.length
    · have e : R.exprs[i] = s.exprs[i] := by
        rw [List.getElem_of_eq hRe (by omega), List.getElem_append_left hold]
      rw [e] at hc'
      exact hg.exprBackward i hold c hc'
    · obtain ⟨j, rfl⟩ : ∃ j, i = s.exprs.length + j := ⟨i - s.exprs.length, by omega⟩
      have e : R.exprs[s.exprs.length + j] =
          [ENode.close fm.map pos q, ENode.close fm.node pos q][j]'(by simp; omega) := by
        rw [List.getElem_of_eq hRe (by omega), List.getElem_append_right (by omega)]; simp
      rw [e] at hc'
      have hj : j < 2 := by omega
      interval_cases j
      · simp only [List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc'; have := hsnd.2.1; omega
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc'
        have := hsnd.1; omega
  have hT' : (s.sbClose fi pos p dual).ExprTyped K := by
    refine exprTyped_extend_of hg.old hext hg.exprTyped hg.exprBackward fun i hi hge => ?_
    have hi' : i < s.exprs.length + 2 := by rw [← hlen]; exact hi
    rcases (show i = s.exprs.length ∨ i = s.exprs.length + 1 by omega) with rfl | rfl
    · show (match R.exprs[s.exprs.length] with
        | .apply m a => (nodeValue K R a).tgt = (nodeValue K R m).src
        | .mcomp a b => (nodeValue K R a).tgt = (nodeValue K R b).src
        | .rotate a _ => (nodeValue K R a).src = []
        | .rotMap tR tL j k => _
        | _ => True)
      rw [g0]; trivial
    · show (match R.exprs[s.exprs.length + 1] with
        | .apply m a => (nodeValue K R a).tgt = (nodeValue K R m).src
        | .mcomp a b => (nodeValue K R a).tgt = (nodeValue K R b).src
        | .rotate a _ => (nodeValue K R a).src = []
        | .rotMap tR tL j k => _
        | _ => True)
      rw [g1]; trivial
  have hne' : ∀ q < (s.sbClose fi pos p dual).program.length, (s.sbClose fi pos p dual).program.word q ≠ [] := by
    rw [hRp]
    cases dual
    · simpa using hg.ne
    · intro q hq
      simp only [if_true, List.length_append, List.length_singleton] at hq ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · rw [WordProgram.word_append _ _ hq]; exact hg.ne q hq
      · rw [word_snoc]
        show WordNode.dualWord (s.program.word p) ≠ []
        simpa [WordNode.dualWord] using hg.ne p hp
  have hon' : ∀ q < (s.sbClose fi pos p dual).program.length,
      MagicBlocks.OnWord letters ((s.sbClose fi pos p dual).program.word q) := by
    rw [hRp]
    cases dual
    · simpa using hg.on
    · intro q hq
      simp only [if_true, List.length_append, List.length_singleton] at hq ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · rw [WordProgram.word_append _ _ hq]; exact hg.on q hq
      · rw [word_snoc]; exact MapClosure.onWord_dual (hg.on p hp)
  -- the value of the closed content and its map
  have htc : (nodeValue K s fm.node).tgt = itemsWord s.program N ++
      ((closeWord s.program p dual ++ WordNode.dualWord (closeWord s.program p dual)) ++ itemsWord s.program C) := by
    obtain ⟨src', tgt', he, -, ht, -⟩ := hg.old.typed fm.node hsnd.1
    rw [hc] at he; cases he
    rw [← ht, ← hF, ← hUI]
    simp [itemsWord, List.flatMap_append, List.append_assoc]
  obtain ⟨fm₁, hr₁, -, -, -, -, -, -⟩ := sbClose_spec (letters := letters) hg.old.detached hdim PL hr dual hp hN htc
  have hfm₁ : fm₁ = ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
    have hm₁ := hr₁.mem
    rw [hsw.forms] at hm₁
    obtain ⟨y, hy, hy'⟩ := List.mem_map.mp hm₁
    have hn₁ : fm₁.node = (s.sbClose fi pos p dual).contentOf fi := by
      have := List.find?_some hr₁.form; simpa using this
    have hc₁ : (s.sbClose fi pos p dual).contentOf fi = s.exprs.length + 1 := by
      unfold Record.contentOf; rw [hsw.faces, List.getD_eq_getElem _ _ (by simpa using hfi)]
      simp [List.getElem_modify]
    split at hy'
    · exact hy'.symm
    · have h1 := (hg.below.forms y hy).1
      have h2 : y.node = s.exprs.length + 1 := by rw [hy', hn₁, hc₁]
      omega
  subst hfm₁
  have hgen : Gen (nodeValue K (s.sbClose fi pos p dual) s.exprs.length) := by
    have hmt : (nodeValue K s fm.map).tgt = itemsWord s.program N ++
        ((closeWord s.program p dual ++ WordNode.dualWord (closeWord s.program p dual)) ++ itemsWord s.program C) := by
      rw [hg.mapTgt hmem, htc]
    have hon : MagicBlocks.OnWord letters (closeWord s.program p dual) := by
      unfold closeWord; split
      · exact MapClosure.onWord_dual (hg.on p hp)
      · exact hg.on p hp
    have := M.close hon hmt (hg.gen fm hmem)
    have hv0 : nodeValue K (s.sbClose fi pos p dual) s.exprs.length =
        NVal.closeOut K.A.dim pos (closeWord s.program p dual).length (nodeValue K s fm.map) := by
      have hget : R.exprs[s.exprs.length]? = some (.close fm.map pos q) := by
        rw [hRe, List.getElem?_append_right (by omega)]; simp
      rw [nodeValue_close_of hget hsnd.2.1, hwq,
        nodeValue_extend hg.old.detached hext hg.old.backward hg.old.below _ hsnd.2.1]
    rw [hv0, ← hN, closeWord_length]
    rwa [closeWord_length] at this
  obtain ⟨bN, bM⟩ := below_close hg.exprBackward (s' := s.sbClose fi pos p dual) hRe
    hsnd.2.1 hsnd.1
  refine ⟨hg.of_swap hsw hO' hT' hBk' hne' hon' ⟨S, _, l1.1, l0.1⟩ hr₁.sound
    ⟨hr.right, hr.left⟩ hgen ⟨[s.exprs.length + 1], by simp, by simp, bN⟩
    ⟨[s.exprs.length], by simp, by simp, bM⟩
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> trivial), hr₁.form, l1.1, l0.1, hlen,
    hsw.faces⟩

end Record.GState

end SymPlGH.Paper.Section14Record
