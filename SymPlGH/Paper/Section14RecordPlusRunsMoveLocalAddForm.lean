module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveLocalAddComp
public import SymPlGH.Paper.Section14RecordPlusRunsFormRuns

/-!
# The runs of a stored form as runs of expressions (Lemma 14.39(d))

The runs of the map of a stored form against those of its node at a record (`Record.FormRunsE`) are runs of the two
expressions in the sense of `MapRunsX` (`Record.FormRunsE.mapRunsX`), the codes of corresponding markers naming legs
with the same start, the same auxiliary flag and the same leaf (`Record.legsAgree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **Two codes naming legs that agree**: the same start, auxiliary flag and leaf at `r`. -/
def Record.legsAgree (r : Record) (c c' : ℕ) : Prop :=
  Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 =
      Record.runStarts Cat K r (legOfCode c').1 (legOfCode c').2.1 (legOfCode c').2.2 ∧
    Record.legAux Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 =
      Record.legAux Cat K r (legOfCode c').1 (legOfCode c').2.1 (legOfCode c').2.2 ∧
    Record.legLeaf Cat r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 =
      Record.legLeaf Cat r (legOfCode c').1 (legOfCode c').2.1 (legOfCode c').2.2

/-- **The runs of a stored form are runs of its two expressions.** -/
theorem Record.FormRunsE.mapRunsX {r : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (h : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC) :
    MapRunsX (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back fwd NewM NewC (Record.legsAgree Cat K r) where
  newClosedM := h.newClosedM
  newClosedC := h.newClosedC
  newSrc := fun x b hx => h.newSrc x ⟨b, hx⟩
  newTgtM := h.newTgtM
  newTgtC := h.newTgtC
  letter := h.letter
  join := fun a b hab hn => by obtain ⟨φ, hj⟩ := hab; exact h.join a b φ hj hn
  join' := fun a b hab hn => by obtain ⟨φ, hj⟩ := hab; exact h.join' a b φ hj hn
  bf := h.bf
  tgt := h.tgt
  tgtFwd := h.tgtFwd
  marker := fun e he hn => by
    obtain ⟨e₀, he₀, hb, hf, hl, hs, ha⟩ := h.marker e he hn
    exact ⟨e₀, he₀, hb, hf, hs.symm, ha.symm, hl.symm⟩
  marker' := h.marker'

end SymPlGH.Paper.Section14Record
