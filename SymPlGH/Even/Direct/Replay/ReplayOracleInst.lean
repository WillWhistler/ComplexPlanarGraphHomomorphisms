module

public import SymPlGH.Even.Direct.Replay.ReplayOracleAssemble

/-!
# The readings of the variables and the carried slots

See Section 12. The reading of the variables of a node (`TextReads`): one label per
variable, the occurrence variables reading the codes of their lists. The carried slot of a reader variable
(`CarriedSlot`): the slot of its decorated letter under the member. Both pass to the arms of a tensor product and
through the rotations and caps of the elimination, and the top label of a node at its reading is its root list
(`stepHyps_text`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)

variable (P : DecoProgram) (D : DecoReading R)

/-- An identity row has no variables. -/
theorem varKinds_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool),
    CExpr.varKinds (idRow (S := R.signature) e0 addr row) = []
  | [] => rfl
  | _ :: row => by simp [idRow, CExpr.varKinds, varKinds_idRow e0 addr row]

/-- Rotating a node keeps its variable kinds. -/
theorem varKinds_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    CExpr.varKinds (rotNode e0 addr p row c) = CExpr.varKinds c := by
  simp [rotNode, rotateExpr, CExpr.varKinds, varKinds_idRow]

/-- Capping a node keeps its variable kinds. -/
theorem varKinds_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    CExpr.varKinds (capNode e0 addr p row c) = CExpr.varKinds c := by
  simp [capNode, CExpr.varKinds, varKinds_idRow]

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- The address after the program of a state reads the empty word. -/
theorem portWordAt_empty (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState)
    (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    portWordAt (compressWords progOf addrOf p) ((progOf p).length, false) = [] := by
  simp [portWordAt, compressWords_empty progOf addrOf p starts]

end SymPlGH.Record.Direct
