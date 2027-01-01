module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentChains

/-!
# A content rotated in its face keeps the runs of the diagram (Lemma 14.39(d): a rotation)

A content rotated in its face (`Record.RotContent`) is an operation that transfers runs (`Record.RunTransfer`), with
the maps `Record.rotBackW` and `Record.rotFwdW`, no created runs, and the nodes of the program old
(`Record.RotContent.runTransfer`); so it keeps the runs of the diagram (`Record.RotContent.plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Rot

variable {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

/-- **A content rotated in its face transfers the runs.** -/
theorem Record.RotContent.runTransfer (hr : PlusRunInvW Cat K s) :
    Record.RunTransfer Cat K s V (Record.rotBackW Cat K s fi Y C) (Record.rotFwdW Cat s fi Y) (fun _ => False)
      (fun q => q < s.program.length) where
  newClosed := fun _ _ _ hn => hn
  newArcs := fun _ _ hn => hn.elim
  newStarts := fun _ _ hn => hn.elim
  letter := fun x hx _ => h.letter x hx
  linkBack := fun _ _ hxy => h.linked_back hxy
  linkEnd := fun x a hx _ ha _ hl => (h.linked_iff (fun _ _ _ => hx) ha).mpr hl
  wend := fun _ ha => ⟨(h.wend_fwd ha).1, id⟩
  wend' := fun _ ha _ => (h.wend_back ha).1
  fbEnd := fun _ ha => (h.wend_fwd ha).2
  bfEnd := fun _ ha _ => (h.wend_back ha).2
  aux := fun a ha _ => h.aux_iff a ha
  start := fun a ha _ => h.start_iff a ha
  codes := h.codes hr
  chains := h.chains hr
  oldLeaf := fun q hl => by
    obtain ⟨c, o, hq⟩ := hl
    rw [← h.prog]
    by_contra hlt
    rw [List.getD_eq_default _ _ (by omega)] at hq
    cases hq
  oldLt := fun _ hq _ => hq
  oldNode := fun _ _ => by rw [h.prog]
  shared := fun q hq => h.shared q hq
  leafOcc := fun q hq p x hx => h.leafOcc q hq p x hx
  newOcc := fun _ _ _ _ _ hn => hn

/-- **A content rotated in its face keeps the runs of the diagram.** -/
theorem Record.RotContent.plusRunInvW (hr : PlusRunInvW Cat K s) : PlusRunInvW Cat K V :=
  plusRunInvW_of_runTransfer (h.runTransfer hr) hr

end Rot

end SymPlGH.Paper.Section14Record
