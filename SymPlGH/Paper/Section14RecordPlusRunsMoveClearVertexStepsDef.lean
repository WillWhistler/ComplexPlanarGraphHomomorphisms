module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexMaps

/-!
# An old step between a content and an item, after the clearing (Theorem 14.10, Lemma 14.23)

The statement `ClearContentSteps`: on the cleared record, an occurrence of an old node of positive length in the old
content of a face, joined by a step to an occurrence in an item that the face reads, is on a chain of steps to an
occurrence in an item whose letters go back to those of the old item.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **An old step between a content and an item read by the face continues on the cleared record**: an occurrence
of an old node in the old content and an occurrence in an item that the face reads at its letters are joined, on the
cleared record, by a chain of steps from the occurrence in the content to an occurrence in an item whose letters go
back to those of the old item. -/
def ClearContentSteps (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  ∀ f < r.faces.length, ∀ (q : ℕ) (B : OccBlock) (κ c off : ℕ) (rev : Bool), q < r.program.length →
    0 < Record.itemLen Cat (r.clearGrown x) q →
    Record.WBlockAt Cat K (r.clearGrown x) q (.content f B) →
    Record.WBlockAt Cat K (r.clearGrown x) q (.side κ c off rev) →
    Record.WStep Cat K (r.clearGrown x) q (.content f B) (.side κ c off rev) →
    ∃ κ' c' off' rev', Record.WBlockAt Cat K (r.clearVertex x) q (.side κ' c' off' rev') ∧
      Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) (.side κ' c' off' rev') ∧
      ∀ p < Record.itemLen Cat (r.clearVertex x) q,
        r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q (.side κ' c' off' rev') p) =
          Record.wLetter Cat (r.clearGrown x) q (.side κ c off rev) p

end SymPlGH.Paper.Section14Record
