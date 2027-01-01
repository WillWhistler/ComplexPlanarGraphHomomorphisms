module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccDefs

/-!
# The occurrences of the atoms are occurrences in the items (Theorem 14.10, Lemma 14.23)

The statement `HubOccsSup`: for every node `q` of the program after the clearing, new or old, an occurrence of `q`
in an atom of a token of the cleared tree, at the port of the atom and moved past the letters of the atoms before it
(`atomOccs`), is an occurrence of `q` in the node of the item of the token, read with the flag of its side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **Every occurrence in the atoms of a token is an occurrence in its item**, for every node of the program. -/
def HubOccsSup (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  ∀ itN Ch, (CTok.item itN, Ch) ∈ r.hubTok x → ∀ q < ws.length, ∀ kd : ℕ × Bool, kd ∈ atomOccs Cat ws q Ch 0 →
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws itN.node, itemFlag itN false)

end SymPlGH.Paper.Section14Record
