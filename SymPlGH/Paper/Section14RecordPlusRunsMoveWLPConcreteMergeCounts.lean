module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeRowFull
public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs
public import SymPlGH.Paper.Section14RecordMoveWLPInvWords

/-!
# The letters of the merged content of the face beyond (Lemma 14.11, proof of Lemma 14.23)

The letters that the steps of the merged content of the face beyond count, read in the record with the emitted
vector: the items of the record with the emitted vector read the orientations of the crossings of `r`
(`Record.wlpTrackRun_wlpItemPair`); the letters of the new items before the closing along `U`
(`Record.wlpMerge_pos`), of the new items and the items after `U` for the last rotation (`Record.wlpMerge_k₃`), of
the two sides of `U` (`Record.wlpMerge_ab`), and the string of the node the closing closes against
(`Record.wlpMerge_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {letters : List ℕ} {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ} {dT : Bool → ℕ → ℕ}

/-- The items of the record with the emitted vector read the orientations of the crossings of `r`. -/
theorem Record.wlpTrackRun_wlpItemPair (r F : Record) (d : ℕ) :
    (r.wlpTrackRun ops cT dT d F).wlpItemPair = r.wlpItemPair := by
  have h : (r.wlpTrackRun ops cT dT d F).rtrees = (r.wlpTrackEmit ops cT dT d F).rtrees := by
    unfold Record.wlpTrackRun; split
    · rfl
    · rfl
  funext it
  unfold Record.wlpItemPair
  rw [h]
  exact congrFun (Record.wlpTrackEmit_wlpItemPair ops cT dT r F d) it

/-- **The letters of items on a grown program.** -/
theorem flatMap_itemWord_length {s : Record} {ws more : WordProgram} (hs : s.program = ws ++ more) (l : List RItem)
    (hl : ∀ it ∈ l, it.node < ws.length) : (l.flatMap s.itemWord).length = itemsLetters ws l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.flatMap_cons, List.length_append, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
      itemWord_length_eq, hs, word_prefix _ _ _ (hl it List.mem_cons_self)]
    simp [itemsLetters]

/-- **The letters of the two sides of a crossing** are twice those of its string. -/
theorem Record.wlpMerge_ab (s : Record) (k p : ℕ) :
    (s.itemWord ⟨k, some false, p⟩ ++ s.itemWord ⟨k, some true, p⟩).length = 2 * (s.program.word p).length := by
  simp only [List.length_append, itemWord_length_eq]; omega

/-- **The string of the node the closing along `U` closes against** has the length of the string of `U`. -/
theorem Record.wlpMerge_word {ws : WordProgram} {p n : ℕ} (hpn : p < n) {inv : Bool}
    (hn : inv = false → n < ws.length ∧ ws[n]? = some (.dual p)) :
    (ws.word (if inv then p else n)).length = (ws.word p).length := by
  cases inv
  · obtain ⟨hl, hd⟩ := hn rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [word_dual ws n hl p hpn (Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans hd)), length_dualWord']
  · rfl

end SymPlGH.Paper.Section14Record
