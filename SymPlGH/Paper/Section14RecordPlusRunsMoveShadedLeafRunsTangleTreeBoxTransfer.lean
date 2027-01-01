module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxStarts

/-!
# A tree put into a box transfers the runs (Lemma 14.39(d), Lemma 14.22)

A tree put into a box (`Record.TreeBox`) transfers the runs of the diagram (`Record.RunTransfer`), with the letters of
the new record taken back by `tbBack`, the old ends taken forward by `tbEndFwd` and the new runs `tbNew`
(`Record.TreeBox.runTransfer`): every node of the program is old, the program being the same. The codes of the markers,
the chains of the occurrences and the occurrence clauses are the clauses given.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem portFree_iff (q : ℕ) : Record.PortFree r' q ↔ Record.PortFree r q := by
  unfold Record.PortFree; rw [H.prog, H.exprs]

/-- **A shared leaf of the new record is a shared leaf of the old one**, when the nodes of the items are the same. -/
theorem tbShared_iff (hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r) (q : ℕ) :
    Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf
  rw [H.prog, H.portFree_iff q]
  simp only [hnodes, H.prog]

/-- **A tree put into a box transfers the runs**, given the codes of the markers, the chains of the occurrences and
the occurrence clauses. -/
theorem tbRunTransfer (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r') {ta : List Item}
    (hlm : r'.exprLegs K (Record.faceContent r' r.faces.length) = some ([], ta))
    (hw : itemsWord r'.program ta = mapTreeWord r'.program t)
    (hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r)
    (codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
      e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
      f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    (chains : Record.WRibbonsChain Cat K r')
    (leafOcc : ∀ q p x, Record.WOcc Cat K r' q p x →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (tbBack Cat K r r' t kf x))
    (newOcc : ∀ q p x, Record.WOcc Cat K r' q p x → ¬ tbNew Cat K r r' t x) :
    Record.RunTransfer Cat K r r' (tbBack Cat K r r' t kf) (tbEndFwd Cat r t π) (tbNew Cat K r r' t) (fun _ => True) where
  newClosed := fun _ _ h ha => H.newClosed h ha
  newArcs := fun _ hx hn => H.newArcs hx hn
  newStarts := fun _ hx hn haux => H.newStarts hinj htr hE hlm hx hn haux
  letter := fun _ hx hn => H.letterBack hx hn
  linkBack := fun _ _ h => H.tbLinkBack h
  linkEnd := fun _ _ hx hxn ha han h => H.tbLinkEnd hx hxn ha han h
  wend := fun _ ha => H.tbWend ha
  wend' := fun _ ha hn => H.tbWend' ha hn
  fbEnd := fun _ ha => H.fbEnd ha
  bfEnd := fun _ ha hn => H.bfEnd ha hn
  aux := fun _ ha hn => (H.auxStart hinj htr hE hlm hw ha hn).1
  start := fun _ ha hn => (H.auxStart hinj htr hE hlm hw ha hn).2
  codes := codes
  chains := chains
  oldLeaf := fun _ _ => trivial
  oldLt := fun q _ hq => by rw [← H.prog]; exact hq
  oldNode := fun q _ => by rw [H.prog]
  shared := fun q _ => H.tbShared_iff hnodes q
  leafOcc := fun q _ p x hx => leafOcc q p x hx
  newOcc := fun q _ p x hx => newOcc q p x hx

end Record.TreeBox

end SymPlGH.Paper.Section14Record
