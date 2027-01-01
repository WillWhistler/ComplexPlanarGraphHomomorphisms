module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordSelectedRows

/-!
# Incidence multiplicity under one row insertion

Replacing one ordered variable row by that row with one additional
edge port increases the count of exactly that edge by one.  This
calculation applies independently to the two distinct pair sites.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- Inserting an element into a list raises its count by one and keeps the other counts. -/
theorem count_insertIdx_of_le {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (x new : α) (i : ℕ) (hi : i ≤ l.length) :
    (l.insertIdx i new).count x =
      l.count x + if x = new then 1 else 0 := by
  rw [(List.perm_insertIdx new l hi).count_eq]
  by_cases h : x = new <;> simp [h, eq_comm]

/-- Inserting the port `edge` into a row raises the side count of `edge` by one and keeps the other
    counts. -/
theorem sidePorts_insertRow_count {e : ℕ}
    (rows : List (Row e)) (row : Fin rows.length)
    (after : ℕ) (edge x : Fin e)
    (hafter : after < (rows.get row).ports.length) :
    (sidePorts (pairChordInsertRow rows row after edge)).count x =
      (sidePorts rows).count x + if x = edge then 1 else 0 := by
  induction rows with
  | nil => exact Fin.elim0 row
  | cons head tail ih =>
      cases row with
      | mk index hindex =>
        cases index with
        | zero =>
          have hafter' : after < head.ports.length := by simpa using hafter
          have hcount := count_insertIdx_of_le head.ports x edge (after + 1) (by omega)
          simp [pairChordInsertRow, sidePorts, hcount,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        | succ index =>
          have htail : index < tail.length := by simpa using hindex
          have hafter' : after <
              (tail.get ⟨index, htail⟩).ports.length := by
            simpa using hafter
          have h := ih ⟨index, htail⟩ hafter'
          simpa [pairChordInsertRow, sidePorts, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end SymPlGH.Bridge
