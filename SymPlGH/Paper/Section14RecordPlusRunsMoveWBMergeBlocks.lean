module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapSteps

/-!
# The merge keeps the chains of the diagram (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

From the merged content through its steps (`Record.MergeSteps`) and its occurrences (`Record.MergeOccs`), with the
chains of the nodes that the merge appends, the occurrences of the merged face satisfy `Record.FaceMergeBlocks`,
the old occurrences moving forward through `mgInhB` (an occurrence of one of the two contents) and `Record.mgCap`
(an occurrence at a closed side): `faceMergeBlocks_of`. Two faces merged into one with these occurrences keep the runs
of the diagram (`plusRunInvW_faceMerge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r R : Record} {fB fD mF kP kR pP pR n₀ : ℕ} {φ : ℕ → ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {WB WD : List (ℕ × Bool)}

/-- **The occurrences of the merged face** (see the head of the file). -/
theorem faceMergeBlocks_of (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
    (ho : Record.MergeOccs Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR pP pR n₀ WB WD)
    (hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B') :
    Record.FaceMergeBlocks Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) n₀
      (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅)
      (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR) where
  inhStep := fun q hq _ fx hfx B B' hB hB' hst => inhStep_merge h ho hq hfx hB hB' hst
  tgtStep := fun q hq hn fx hfx B κ c off rev hg hB hS hst =>
    tgtStep_merge h (lt_of_lt_of_le hq ho.n₀_le) hn hfx hg hB hS hst
  capStep := fun q hq hn fx hfx B κ c off rev hg hB hS hst => capStep_merge h ho hq hn hfx hg hB hS hst
  capSide := fun q hq hn κ c off rev c' off' rev' hg hB hB' hst => by
    rw [capSide_merge (K := K) ho.hcu ho.hinv ho.hP ho.hR ho.hcl ho.hdisj (lt_of_lt_of_le hq ho.n₀_le) hn hg hB hB' hst]
    exact Relation.EqvGen.refl _
  mergedBack := fun q hq hn B hB => mergedBack_merge h ho φ hq hn hB
  newChains := hnew

/-- **Two faces merged into one, with the occurrences of the merged content, keep the runs of the diagram.** -/
theorem plusRunInvW_faceMerge {β : ℕ × ℕ → WPos} {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop}
    {G : ℕ → ℕ → ℕ → WPos} (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) β δ Rel G)
    (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
    (ho : Record.MergeOccs Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR pP pR n₀ WB WD)
    (hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B')
    (hr : PlusRunInvW Cat K r)
    (hocc : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (β u)) : PlusRunInvW Cat K R :=
  hf.plusRunInvW_blocks (faceMergeBlocks_of h ho hnew) hr hocc

end SymPlGH.Paper.Section14Record
