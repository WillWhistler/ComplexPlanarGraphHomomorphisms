module

public import SymPlGH.Paper.Section14RecordMoveWBClearRelistKeep

/-!
# A face listed from another dart, its content with its form (proof of Theorem 14.10, `Clearing`)

Listing the face `fi` from its `j`-th dart without a pass (`Record.relistFix`): the content rotated by the letters of
the items read first (`Record.relistPlain`), a node of the program for the dual of their string written from their
pieces (`writePieces`), and the rotated content given its form across it (`Record.wrapFix`). With no items read
first the content is kept (`Record.relistKeep`); `Record.relistAuto` chooses. The record keeps the invariants between
the stages and the sound forms (`relistAuto_spec`) and describes the same state (`relistAuto_denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The dual pieces of the items read first. -/
def relistXs (r : Record) (fi j : ℕ) : List (ℕ × Bool) := wlpDualPairs ((r.relistFront fi j).map r.wlpItemPair)

/-- **The face `fi` listed from its `j`-th dart, its rotated content with its form.** -/
def relistFix (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (fi j : ℕ) : Record :=
  ((r.relistPlain fi j).pushWords ((writePieces r.program (r.relistXs fi j)).1.drop r.program.length)).wrapFix ops
    (r.wrapOldForm fi) r.exprs.length (writePieces r.program (r.relistXs fi j)).2

/-- **The face `fi` listed from its `j`-th dart**, with its content kept when no item is read first. -/
def relistAuto (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (fi j : ℕ) : Record :=
  if r.relistFront fi j = [] then r.relistKeep fi j else r.relistFix ops fi j

end Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi j : ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The relisted face with its form keeps the invariants between the stages and the sound forms.** -/
theorem relistFix_spec (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hfi : fi < r.faces.length)
    (hj : j ≤ (r.faceGet fi).2.1.length) (hA : r.relistFront fi j ≠ []) :
    StageInv K letters ((r.relistPlain fi j).pushWords
        ((writePieces r.program (r.relistXs fi j)).1.drop r.program.length)) ∧
      StageInv K letters (r.relistFix ops fi j) ∧ (r.relistFix ops fi j).FormsSound K Kt := by
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hF₁ := relistPlain_formsSoundOff (j := j) hS hK hfi hF
  have hfm : r.wrapOldForm fi ∈ r.forms ∧ (r.wrapOldForm fi).node = (r.faceGet fi).2.2 := by
    obtain ⟨g, hg, hgn⟩ := ((formsSound_iff K Kt r).mp hF).2 _ (faceGet_mem hfi)
    have hsm : (r.forms.find? fun fm => decide (fm.node = (r.faceGet fi).2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨g, hg, by simpa using hgn⟩
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hsm
    have e : r.wrapOldForm fi = g' := by
      simp only [Record.wrapOldForm, Record.formOfNode, hg', Option.getD_some]
    rw [e]
    exact ⟨List.mem_of_find?_eq_some hg', by simpa using List.find?_some hg'⟩
  have hsound : r.FormSoundAt K Kt (r.wrapOldForm fi) := ((formsSound_iff K Kt r).mp hF).1 _ hfm.1
  obtain ⟨T₁, T₂, hG₁, hT₁⟩ := relistPlain_ghost hS hK hfi hj hfm.1 hfm.2 hsound
  -- the front items name old nodes
  have hfront : ∀ it ∈ r.relistFront fi j, it ∈ r.allItems := by
    intro it hit
    unfold Record.relistFront at hit
    obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hit
    exact List.mem_flatMap.mpr ⟨r.faceGet fi, faceGet_mem hfi,
      List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hitl⟩⟩
  have hxs : ∀ x ∈ r.relistXs fi j, x.1 < r.program.length := by
    intro x hx
    simp only [Record.relistXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
    simpa [Record.wlpItemPair] using stage_item_node_lt hS it (hfront it hit)
  have hxne : r.relistXs fi j ≠ [] := by
    simp only [Record.relistXs, wlpDualPairs, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact hA
  obtain ⟨⟨m₁, hm₁⟩, hB₁, hY, hYw, -⟩ := writePieces_spec hS.backward _ hxne hxs
  obtain ⟨more, hmore, hne₁⟩ := writePieces_noEmpty r.program _ hxne
  set W := writePieces r.program (r.relistXs fi j) with hW
  set mo := W.1.drop r.program.length with hmo
  have hprog : (r.relistPlain fi j).program ++ mo = W.1 := by
    show r.program ++ mo = W.1
    rw [hmo, hm₁, List.drop_left]
  have hon₁ : ProgOn letters W.1 := ProgOn.ofPieces hS.programOn _ hxne hxs
  set s := (r.relistPlain fi j).pushWords mo with hs
  have hsp : s.program = W.1 := hprog
  have hneW : ∀ p < W.1.length, W.1.word p ≠ [] :=
    words_nonempty_of_noEmpty hB₁ (by rw [hmore]; exact (noEmpty_of_words_nonempty hS.wordsNonempty).append hne₁)
  have hS₃ : StageInv K letters s := pushWords_stageInv hS₁ hK (by rw [hprog]; exact hB₁)
    (by rw [hprog]; exact hneW) (by rw [hprog]; exact hon₁)
  have hF₃ := pushWords_formsSoundOff (more := mo) hS₁ hK hF₁
  have hG₃ := pushWords_ghost (more := mo) hS₁ hK hG₁
  have hp : W.2 < s.program.length := by rw [hsp]; exact hY
  have hw : s.program.word W.2 = WordNode.dualWord (itemsWord s.program T₁) := by
    have hin : ∀ it ∈ T₁, it.InProgram r.program := fun it hit => hG₁.inProgram it (List.mem_append_left _ hit)
    rw [show s.program = r.program ++ m₁ by rw [hsp, hm₁], itemsWord_append_prog _ _ _ hin, ← hm₁, hYw, hT₁,
      piecesWord_eq_itemsString, Record.relistXs, itemsString_dual_wb, itemsString_wlpItemPair_wb]
  exact ⟨hS₃, wrapFix_spec ops hrot hdim PL M hbank hS₃ hK hF₃ hG₃ hp hw⟩

/-- **The relisted face keeps the invariants between the stages and the sound forms.** -/
theorem relistAuto_spec (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hfi : fi < r.faces.length)
    (hj : j ≤ (r.faceGet fi).2.1.length) :
    StageInv K letters (r.relistAuto ops fi j) ∧ (r.relistAuto ops fi j).FormsSound K Kt := by
  unfold Record.relistAuto
  split
  · rename_i hA; exact relistKeep_stageInv hS hF hfi hj hA
  · rename_i hA; exact (relistFix_spec ops hrot hdim PL M hbank hS hF hK hfi hj hA).2

/-- **The relisted face describes the same state.** -/
theorem relistAuto_denotesE {Dt : Type} [Fintype Dt] [DecidableEq Dt] (hrot : ops.rotInv = true)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hfi : fi < r.faces.length)
    (hj : j ≤ (r.faceGet fi).2.1.length) {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt K r nm e st) :
    ∃ e' : Dt ≃ Fin (r.relistAuto ops fi j).graph.count, (∀ x, (e' x).val = (e x).val) ∧
      DenotesE Kt K (r.relistAuto ops fi j) nm e' st := by
  by_cases hA : r.relistFront fi j = []
  · rw [show r.relistAuto ops fi j = r.relistKeep fi j from if_pos hA]
    exact ⟨e, fun _ => rfl, relistKeep_denotesE hS hfi hj hA hD⟩
  · rw [show r.relistAuto ops fi j = r.relistFix ops fi j from if_neg hA]
    have hS₁ := relistPlain_stageInv hS hK hfi hj
    have hD₁ := relistPlain_denotesE hS hK hfi hj hD
    have hD₂ := pushWords_denotesE hS₁ hK ((writePieces r.program (r.relistXs fi j)).1.drop r.program.length) hD₁
    exact ⟨e, fun _ => rfl,
      wrapFix_denotesE ops (relistFix_spec ops hrot hdim PL M hbank hS hF hK hfi hj hA).1 hK _ _ _ hD₂⟩

end SymPlGH.Paper.Section14Record
