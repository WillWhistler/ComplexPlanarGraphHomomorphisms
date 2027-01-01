module

public import SymPlGH.Problem.Terminal.TerminalFoldedCoefficientRecord

/-!
# The exact referenced rows of a successful terminal coefficient read
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (column : Fin cols)

set_option maxRecDepth 2550 in
/-- The verifier resolves every emitted live root and every original
coefficient dependency. Each dependency must point strictly back
from its stored row. Resolution is only required at these handles. -/
theorem terminalFoldedCoefficientRecordProgram_exists_iff
    (old : NumberedFoldedReplayOwners) (n : ℕ) (registry : WordOwnerRegistry Kind a w cols) :
    let original := old.1.1.1.1
    let lower := terminalFoldedRecipe old.1.2.2 n registry
    let available (address : ℕ) :=
      ∃ entry value, original[address]? = some entry ∧ lower entry = some value
    (∃ record, (terminalFoldedCoefficientRecordProgram kindBits column).run (old,n,registry) = some record) ↔
      (∃ roots, terminalFoldedCoefficientKeysProgram.run old = some roots ∧
        ∀ address ∈ roots, available address) ∧
      ∀ i entry, original[i]? = some entry →
        ∀ child ∈ entry.coefficientReferences, child < i ∧ available child := by
  intro original lower available
  let directory := original.map lower
  have reads (address : ℕ) :
      (∃ row, directory[address]? = some (some row)) ↔ available address := by
    change (∃ row, (original.map lower)[address]? = some (some row)) ↔ _
    simp only [List.getElem?_map]
    constructor
    · rintro ⟨row,found⟩
      obtain ⟨entry,source,resolved⟩ := Option.map_eq_some_iff.mp found
      exact ⟨entry,row,source,resolved⟩
    · rintro ⟨entry,row,source,resolved⟩
      exact ⟨row,Option.map_eq_some_iff.mpr ⟨entry,source,resolved⟩⟩
  constructor
  · rintro ⟨out,printed⟩
    obtain ⟨assigned,_,roots,refs,live⟩ :=
      (terminalFoldedCoefficientRecordProgram_success kindBits column old n registry out).mp printed
    refine ⟨⟨out.2.2,roots,?_⟩,?_⟩
    · intro address root
      apply (reads address).mp
      rw [show directory = out.1 from assigned.symm]
      exact live address root
    · intro i entry atRow child referenced
      obtain ⟨earlier,found⟩ := refs i entry atRow child referenced
      refine ⟨earlier,(reads child).mp ?_⟩
      rw [show directory = out.1 from assigned.symm]
      exact found
  · rintro ⟨⟨roots,picked,live⟩,dependencies⟩
    let out : TerminalFoldedCoefficientRecord := (directory,old.1.1.1.2,roots)
    refine ⟨out,(terminalFoldedCoefficientRecordProgram_success kindBits column old n registry out).mpr
      ⟨rfl,rfl,picked,?_,?_⟩⟩
    · intro i entry atRow child referenced
      obtain ⟨earlier,stored⟩ := dependencies i entry atRow child referenced
      exact ⟨earlier,(reads child).mpr stored⟩
    · intro address root
      exact (reads address).mpr (live address root)

end SymPlGH.Record
