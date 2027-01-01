module

public import SymPlGH.Core.Native.NativeWordCursorReplay

/-!
# Read the cursor path from the recorded word addresses

Each table row holds the two possible child addresses of one word
instruction. A scan follows the indicated child and records the
untouched sibling. No expanded word participates in the scan.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordDag

variable {A : Type*}

@[simp]
theorem map_after_castSucc {n : ℕ} (k : WordNode A (Fin n)) :
    (k.map Fin.castSucc).map Fin.val = k.map Fin.val := by
  cases k <;> rfl

/-- The numbered instruction at an original address agrees with the
typed instruction through the inclusion of its operand addresses. -/
theorem code_at {n : ℕ} (d : WordDag A n) (i : Fin n) :
    d.code[i.val]? = some ((d.node i).map Fin.val) := by
  induction d with
  | nil => exact i.elim0
  | push old k ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · rw [WordDag.code_push, List.getElem?_append_left]
        · simpa only [Fin.val_castSucc, WordDag.node_push_castSucc, map_after_castSucc] using ih j
        · simpa only [Fin.val_castSucc, WordDag.code_length] using j.isLt

end WordDag

namespace WordCursor

/-- A row gives a valid operator flag, a dual flag and operand addresses. -/
abbrev CursorRow := Bool × (Bool × (ℕ × ℕ))

def cursorRow {A : Type*} : WordNode A ℕ → CursorRow
  | .cat a b => (true,false,a,b)
  | .dual a => (true,true,a,0)
  | _ => (false,false,0,0)

/-- The recorded instruction table for reading a cut. -/
def cursorTable {A : Type*} {n : ℕ} (d : WordDag A n) : List CursorRow :=
  d.code.map cursorRow

/-- The original table, the current address and the saved upward tape. -/
abbrev ScanState := List CursorRow × (ℕ × List Frame)

/-- Extend the ancestor tape by reading one actually addressed instruction.
A dual uses its sole operand. -/
def scanStep (s : ScanState) (descendRight : Bool) : ScanState :=
  let row := s.1[s.2.1]?.getD (false,false,0,0)
  if row.1 then
    if row.2.1 then (s.1, row.2.2.1, (true,false,0)::s.2.2)
    else if descendRight then (s.1, row.2.2.2, (false,true,row.2.2.1)::s.2.2)
    else (s.1, row.2.2.1, (false,false,row.2.2.2)::s.2.2)
  else s

variable {A : Type*} {n : ℕ} {d : WordDag A n}

/-- Choose one child at each original node. The flag at a dual
is fixed because the dual has a single operand. -/
def descent : {i : Fin n} → WordCursor d i → List Bool
  | _, .before _ => []
  | _, .after _ => []
  | _, .catLeft _ tail => false :: tail.descent
  | _, .catRight _ tail => true :: tail.descent
  | _, .dual _ tail => false :: tail.descent

/-- The node at the end of a cursor path. -/
def tip : {i : Fin n} → WordCursor d i → Fin n
  | _, .before i => i
  | _, .after i => i
  | _, .catLeft _ tail => tail.tip
  | _, .catRight _ tail => tail.tip
  | _, .dual _ tail => tail.tip

/-- Whether a cursor path ends after its tip node. -/
def afterTip : {i : Fin n} → WordCursor d i → Bool
  | _, .before _ => false
  | _, .after _ => true
  | _, .catLeft _ tail => tail.afterTip
  | _, .catRight _ tail => tail.afterTip
  | _, .dual _ tail => tail.afterTip

end WordCursor
end SymPlGH.NativeOwner
