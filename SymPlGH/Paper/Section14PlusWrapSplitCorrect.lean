module

public import SymPlGH.Paper.Section14PlusWrapSplitTables

/-! Correctness of simultaneous subdivision, at every intermediate level. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record


/-- The retained data of a block. -/
def cutBand (z : CutJob) : (ℕ × Bool) × Occ := (z.1, z.2.1)

theorem cutLayer_advance (db : CutDB) (f : ℕ) (z : CutJob) :
    cutWave db (cutLayer db f z) = cutLayer db (f+1) z := by
  induction f generalizing z with
  | zero => simp [cutLayer, cutWave]
  | succ f ih =>
    conv_rhs => rw [cutLayer]
    rw [cutLayer, cutWave, List.flatMap_assoc]
    exact List.flatMap_congr fun j _ => ih j

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem cutLayer_bands (f i : ℕ) (b : Bool) (a : Occ) (cuts : List ℕ) :
    (cutLayer (cutDB Cat ws) f ((i,b),a,cuts)).map cutBand = refsAt Cat ws f i b a cuts := by
  induction f generalizing i b a cuts with
  | zero => rfl
  | succ f ih =>
    rw [cutLayer, refsAt]
    have e : (cutDB Cat ws).1 = ws := rfl
    simp only [cutChildren, e, cutDB_width Cat ws i b]
    split
    · rename_i ht
      have hi : i < ws.length := by
        by_contra! hle
        obtain ⟨c, _, hc⟩ := List.any_eq_true.mp ht
        rw [decide_eq_true_eq, ← cutDB_width] at hc
        unfold cutDB at hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hle)] at hc
        exact Nat.not_lt_zero c hc.2
      rw [cutDB_addr Cat ws i hi]
      cases hn : ws.getD i .empty with
      | empty | letter =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
        cases f <;> simp only [refsAt, hn, ht, ↓reduceIte]
      | dual =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
      | cat x y =>
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_append, ih, cutBefore, cutAfter]
        · rw [cutDB_width Cat ws x false]
        · rw [cutDB_width Cat ws y true]
    · rename_i ht
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
      cases f <;> simp only [refsAt, ht, Bool.false_eq_true, ↓reduceIte]

/-- The fuel can be supplied as markers by taking a prefix of the source
program. A reference outside the program has no children. -/
theorem refsAt_take (f i : ℕ) (b : Bool) (a : Occ) (cuts : List ℕ) (h : f ≤ i+1) :
    refsAt Cat ws (ws.take f).length i b a cuts = refsAt Cat ws f i b a cuts := by
  by_cases hle : f ≤ ws.length
  · rw [List.length_take, Nat.min_eq_left hle]
  have hn : ws.getD i .empty = .empty := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  have heq (k : ℕ) : refsAt Cat ws k i b a cuts = [((i,b),a)] := by
    cases k
    · rfl
    · rw [refsAt, hn]
      split <;> rfl
  rw [heq, heq f]

end SymPlGH.Paper.Section14Composite
