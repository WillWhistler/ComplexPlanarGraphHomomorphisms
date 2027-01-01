module

public import SymPlGH.Paper.Section14PlusWrapShiftBlocks

/-! Moving the occurrence keys of a detached tree to its place in the record. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)


theorem Record.detReadE_add (k d p u o : ℕ) (G : List ℕ) :
    Record.detReadE Cat K r k d p (u + o) G =
      shiftWrapEntries u (Record.detReadE Cat K r k d p o G) := by
  induction d generalizing p o G with
  | zero => simp only [Record.detReadE, shiftWrapEntries_nil]
  | succ d ih =>
    rw [Record.detReadE, Record.detReadE]
    cases readoutSplit r.program p with
    | none => rfl
    | some xz =>
      simp only [Nat.add_assoc, shiftWrapEntries_append, shiftWrapEntries_prefE]
      rw [crossWrapsE_add, ih]

mutual

theorem Record.detTreeE_add (i : ℕ) (s : Bool) (t : RTree) (j u o : ℕ) (G : List ℕ) :
    Record.detTreeE Cat K r i s t j (u + o) G =
      shiftWrapEntries u (Record.detTreeE Cat K r i s t j o G) := by
  cases t with
  | corner => simp only [Record.detTreeE, shiftWrapEntries_nil]
  | equality cs =>
    rw [Record.detTreeE, Record.detTreeE]
    exact Record.detForestE_add i s cs j u o G
  | readout =>
    rw [Record.detTreeE, Record.detTreeE]
    exact Record.detReadE_add Cat K r _ _ _ u o G
  | crossing _ p inv c =>
    rw [Record.detTreeE, Record.detTreeE, shiftWrapEntries_append, shiftWrapEntries_prefE,
      Nat.add_assoc u o, Nat.add_assoc u o, crossWrapsE_add,
      Record.detTreeE_add i s c j u (o+16)]

theorem Record.detForestE_add (i : ℕ) (s : Bool) (cs : RForest) (j u o : ℕ) (G : List ℕ) :
    Record.detForestE Cat K r i s cs j (u + o) G =
      shiftWrapEntries u (Record.detForestE Cat K r i s cs j o G) := by
  cases cs with
  | nil => simp only [Record.detForestE, shiftWrapEntries_nil]
  | cons t rest =>
    cases rest with
    | nil =>
      rw [Record.detForestE, Record.detForestE]
      exact Record.detTreeE_add i s t j u o G
    | cons t' rest' =>
      have h := fun v => Record.detForestE.eq_3 Cat K r i s j v G t (.cons t' rest') (by simp)
      rw [h (u+o), h o, shiftWrapEntries_append, shiftWrapEntries_prefE,
        shiftWrapEntries_prefE]
      simp only [Nat.add_assoc]
      rw [Record.detForestE_add i s (.cons t' rest') _ u,
        Record.detTreeE_add i s t _ u]
end

end SymPlGH.Paper.Section14Composite
