module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageGProg
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageEntries
public import SymPlGH.Paper.Section14RecordContentJuxtStep
public import SymPlGH.Paper.Section14RecordContentCloseStep
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLegs

/-!
# The unshaded bigon on records: the invariants of the expressions at the start of the merge (Lemma 14.23)

A record with the invariants between the stages and sound forms keeps the invariants of the expressions and forms
through the contents (`gstate_of_stage`), and the content of each face is read along its reading
(`faceAt_of_stage`). A step on one face commutes with removing another face (`Record.dropFace_rotBy`,
`Record.dropFace_mgClose`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A record with the invariants between the stages keeps the invariants of the expressions.** -/
theorem gstate_of_stage {r : Record} (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) :
    r.GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f) := by
  refine ⟨⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩, hS.exprTyped, hS.exprBackward, hS.wordsNonempty, hS.programOn,
    hS.exprLinear, hS.contentsFree, hS.mapsFree, hS.formsNodup,
    ⟨fun h hh => ⟨(hF.1 h hh).1, (hF.1 h hh).2.1⟩, fun f hf => ?_⟩, hS.formItems,
    fun fm hfm => ?_, fun fm hfm => hS.formsInBanks fm hfm, hS.formsGen, hF.2, hS.belowSep, hS.fixedArity⟩
  · obtain ⟨h, hh, hn⟩ := hF.2 f hf
    rw [← hn]; exact (hF.1 h hh).1
  · obtain ⟨hn, hm, hsrc, hrest⟩ := hF.1 fm hfm
    exact ⟨hn, hm, hsrc, hrest⟩

/-- **The content of a face is read along its reading**, with the strings of the record. -/
theorem faceAt_of_stage {r : Record} (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {fi : ℕ}
    (hfi : fi < r.faces.length) :
    r.FaceAt K fi (Record.faceReading (r.faces[fi]'hfi)) r.itemWord := by
  have hf₀ : r.faces[fi]'hfi ∈ r.faces := List.getElem_mem _
  have hcon : r.contentOf fi = (r.faces[fi]'hfi).2.2 := by
    simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hfi]
  obtain ⟨fm, hfm, hn⟩ := hF.2 _ hf₀
  have hfo : r.formOfNode (r.contentOf fi) = some fm := by
    rw [hcon, ← hn]; exact Record.FaceAt.formOfNode_of_mem hS.formsNodup.1 hfm
  obtain ⟨its, hl, hF₂⟩ := hS.contentItems _ hf₀
  obtain ⟨src, tgt, h₁, h₂⟩ := hS.formItems fm hfm
  rw [hn, hl] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨-, rfl⟩ := h₁
  obtain ⟨cs, ct, hce, -, hct, hcon'⟩ := hS.typed (r.faces[fi]'hfi).2.2 (by rw [← hn]; exact (hF.1 fm hfm).1)
  rw [hl] at hce
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl⟩ := hce
  have hword := hS.contentWord _ hf₀
  rw [← hct, Record.FaceAt.itemsWord_flatten] at hword
  have hW : List.Forall₂ (fun it l => itemsWord r.program l = r.itemWord it)
      (Record.faceReading (r.faces[fi]'hfi)) its :=
    forall₂_words_of_lengths (hF₂.imp fun it l h => by rw [h, Record.itemWord_length]) hword
  refine ⟨fm, hfo, src, its, by rw [hn]; exact hl, h₂, hW, fun l hl' x hx => ?_⟩
  have hin : x.InProgram r.program := hcon' x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))
  exact ⟨hin, item_word_ne hS.wordsNonempty hin⟩

/-! ## Steps on one face and removing another -/

/-- The index of a face after removing the face `fD`. -/
def shiftIdx (fD fi : ℕ) : ℕ := if fD < fi then fi - 1 else fi

theorem eraseIdx_modify_shift {α : Type} (φ : α → α) : ∀ (l : List α) {fD fi : ℕ}, fi ≠ fD →
    (l.modify fi φ).eraseIdx fD = (l.eraseIdx fD).modify (shiftIdx fD fi) φ
  | [], _, _, _ => by simp
  | a :: l, 0, 0, h => absurd rfl h
  | a :: l, 0, fi + 1, _ => by simp [shiftIdx, List.modify_succ_cons]
  | a :: l, fD + 1, 0, _ => by simp [shiftIdx, List.modify_zero_cons]
  | a :: l, fD + 1, fi + 1, h => by
    have h' : fi ≠ fD := fun e => h (by rw [e])
    have ih := eraseIdx_modify_shift φ l h'
    simp only [List.modify_succ_cons, List.eraseIdx_cons_succ, ih]
    unfold shiftIdx
    by_cases hlt : fD < fi
    · have : fD + 1 < fi + 1 := by omega
      rw [if_pos hlt, if_pos this]
      obtain ⟨k, rfl⟩ : ∃ k, fi = k + 1 := ⟨fi - 1, by omega⟩
      simp [List.modify_succ_cons]
    · have : ¬ fD + 1 < fi + 1 := by omega
      rw [if_neg hlt, if_neg this, List.modify_succ_cons]

theorem getD_eraseIdx_shift {α : Type} (d : α) : ∀ (l : List α) {fD fi : ℕ}, fi ≠ fD →
    (l.eraseIdx fD).getD (shiftIdx fD fi) d = l.getD fi d
  | [], _, _, _ => by simp
  | a :: l, 0, 0, h => absurd rfl h
  | a :: l, 0, fi + 1, _ => by simp [shiftIdx]
  | a :: l, fD + 1, 0, _ => by simp [shiftIdx]
  | a :: l, fD + 1, fi + 1, h => by
    have h' : fi ≠ fD := fun e => h (by rw [e])
    have ih := getD_eraseIdx_shift d l h'
    simp only [List.eraseIdx_cons_succ]
    unfold shiftIdx at ih ⊢
    by_cases hlt : fD < fi
    · have : fD + 1 < fi + 1 := by omega
      rw [if_pos this]
      rw [if_pos hlt] at ih
      obtain ⟨k, rfl⟩ : ∃ k, fi = k + 1 := ⟨fi - 1, by omega⟩
      simpa using ih
    · have : ¬ fD + 1 < fi + 1 := by omega
      rw [if_neg this]
      rw [if_neg hlt] at ih
      simpa using ih

theorem contentOf_dropFace {s : Record} {fD fi : ℕ} (h : fi ≠ fD) :
    (s.dropFace fD).contentOf (shiftIdx fD fi) = s.contentOf fi := by
  unfold Record.contentOf Record.dropFace
  rw [getD_eraseIdx_shift _ _ h]

theorem dropFace_pushSet (s : Record) {fD fi : ℕ} (h : fi ≠ fD) (es : List ENode) (c n : ℕ) (g : BVForm) :
    (((s.pushExprs es).setContent fi c).setForm n g).dropFace fD =
      (((s.dropFace fD).pushExprs es).setContent (shiftIdx fD fi) c).setForm n g := by
  rw [pushExprs_eq_with, pushExprs_eq_with]
  simp only [Record.dropFace, Record.setForm, Record.setContent, eraseIdx_modify_shift _ _ h]

theorem Record.dropFace_mgClose (s : Record) {fD fi : ℕ} (h : fi ≠ fD) (pos p : ℕ) (inv : Bool) :
    (s.mgClose fi pos p inv).dropFace fD = (s.dropFace fD).mgClose (shiftIdx fD fi) pos p inv := by
  set t : Record := if inv then { s with program := s.program ++ [.dual p] } else s with ht
  have e1 : s.mgClose fi pos p inv = match t.formOfNode (t.contentOf fi) with
      | some fm => ((t.pushExprs [.close fm.map pos (if inv then s.program.length else p),
          .close fm.node pos (if inv then s.program.length else p)]).setContent fi (t.exprs.length + 1)).setForm
          fm.node ⟨t.exprs.length + 1, fm.right, fm.left, t.exprs.length⟩
      | none => t := rfl
  have e2 : (s.dropFace fD).mgClose (shiftIdx fD fi) pos p inv = match (t.dropFace fD).formOfNode
      ((t.dropFace fD).contentOf (shiftIdx fD fi)) with
      | some fm => (((t.dropFace fD).pushExprs [.close fm.map pos (if inv then s.program.length else p),
          .close fm.node pos (if inv then s.program.length else p)]).setContent (shiftIdx fD fi)
          ((t.dropFace fD).exprs.length + 1)).setForm
          fm.node ⟨(t.dropFace fD).exprs.length + 1, fm.right, fm.left, (t.dropFace fD).exprs.length⟩
      | none => t.dropFace fD := by
    rw [ht]; cases inv <;> rfl
  rw [e1, e2, show (t.dropFace fD).formOfNode = t.formOfNode from rfl, contentOf_dropFace h]
  split
  · exact dropFace_pushSet t h _ _ _ _
  · rfl

theorem Record.dropFace_rotFace (s : Record) {fD fi : ℕ} (h : fi ≠ fD)
    (ops : KitFormOps K Kt letters bank Gen) (p k : ℕ) :
    (s.rotFace ops fi p k).dropFace fD = (s.dropFace fD).rotFace ops (shiftIdx fD fi) p k := by
  unfold Record.rotFace
  rw [show (s.dropFace fD).formOfNode = s.formOfNode from rfl, contentOf_dropFace h]
  split
  · rfl
  · exact dropFace_pushSet s h _ _ _ _

theorem Record.dropFace_rotBy (s : Record) {fD fi : ℕ} (h : fi ≠ fD)
    (ops : KitFormOps K Kt letters bank Gen) (l : List (ℕ × Bool)) :
    (s.rotBy ops fi l).dropFace fD = (s.dropFace fD).rotBy ops (shiftIdx fD fi) l := by
  unfold Record.rotBy
  rw [show (s.dropFace fD).program = s.program from rfl]
  split
  · exact Record.dropFace_rotFace ({ s with program := _ } : Record) h ops _ _
  · rfl

/-! ## Records with the same expressions and contents -/

theorem exprTyped_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : r.ExprTyped K) : r'.ExprTyped K := by
  intro i hi
  have hi' : i < r.exprs.length := he ▸ hi
  have e : r'.exprs[i] = r.exprs[i]'hi' := List.getElem_of_eq he hi
  have := h i hi'
  rw [e]
  simp only [nodeValue_eq_of K hp he]
  exact this

theorem below_congr_e {r r' : Record} (he : r'.exprs = r.exprs) : r'.below = r.below :=
  WBVisitKeys.below_eq_of_exprs he

/-- **The invariants of the expressions pass to a record with the same program, expressions, forms and contents.** -/
theorem Record.GState.congr {s s' : Record} (hg : s.GState K Kt letters bank Gen) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms)
    (hc : s'.faces.map (fun f => f.2.2) = s.faces.map (fun f => f.2.2)) : s'.GState K Kt letters bank Gen := by
  have hmem : ∀ f ∈ s'.faces, ∃ f₀ ∈ s.faces, f.2.2 = f₀.2.2 := by
    intro f hf'
    have : f.2.2 ∈ s.faces.map (fun f => f.2.2) := by rw [← hc]; exact List.mem_map.mpr ⟨f, hf', rfl⟩
    obtain ⟨f₀, h₀, e⟩ := List.mem_map.mp this
    exact ⟨f₀, h₀, e.symm⟩
  have hbe := below_congr_e he
  have hv := nodeValue_eq_of K hp he
  refine ⟨oldExprs_congr_pe hp he hg.old, exprTyped_congr_pe hp he hg.exprTyped, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show s'.ExprsBackward ↔ s.ExprsBackward by unfold Record.ExprsBackward; rw [he]]; exact hg.exprBackward
  · rw [hp]; exact hg.ne
  · rw [hp]; exact hg.on
  · unfold Record.ExprsLinear; rw [he]; exact hg.linear
  · refine ⟨by rw [hc]; exact hg.contentsFree.1, fun f hf' => ?_⟩
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    rw [e, he]; exact hg.contentsFree.2 f₀ h₀
  · intro fm hfm
    rw [hf] at hfm
    obtain ⟨a, b, c⟩ := hg.mapsFree fm hfm
    refine ⟨by rw [he]; exact a, by rw [he]; exact b, fun f hf' => ?_⟩
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    rw [e]; exact c f₀ h₀
  · rw [hf]; exact hg.formsNodup
  · refine ⟨fun h hh => ?_, fun f hf' => ?_⟩
    · rw [hf] at hh; rw [he]; exact hg.below.forms h hh
    · obtain ⟨f₀, h₀, e⟩ := hmem f hf'
      rw [e, he]; exact hg.below.faces f₀ h₀
  · intro fm hfm
    rw [hf] at hfm
    obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems fm hfm
    exact ⟨src, tgt, by rw [exprLegs_eq_of K hp he]; exact h₁, by rw [exprLegs_eq_of K hp he]; exact h₂⟩
  · intro fm hfm; rw [hf] at hfm; exact (hg.sound fm hfm).of_eq hp he
  · intro fm hfm; rw [hf] at hfm; exact hg.banks fm hfm
  · intro fm hfm; rw [hf] at hfm; rw [hv]; exact hg.gen fm hfm
  · intro f hf'
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    obtain ⟨g, hg', hn⟩ := hg.hasForm f₀ h₀
    exact ⟨g, by rw [hf]; exact hg', by rw [e, hn]⟩
  · obtain ⟨b₁, b₂, b₃⟩ := hg.belowSep
    unfold Record.BelowSep
    rw [hbe, he, hf, hc]
    refine ⟨b₁, b₂, fun f hf' fm hfm hne x hx hx' => ?_⟩
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    rw [e] at hne hx
    exact b₃ f₀ h₀ fm hfm hne x hx hx'
  · rw [hp, he]; exact hg.fixedArity

end SymPlGH.Paper.Section14Record
