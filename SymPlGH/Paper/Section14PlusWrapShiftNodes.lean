module

public import SymPlGH.Paper.Section14PlusWrapShiftTree
public import SymPlGH.Paper.Section14PlusWrapShiftInsert
public import SymPlGH.Paper.Section14PlusWrapShiftProgram

/-! A single table of occurrence keys suffices for all copies of an expression node. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)


def shiftWrapPair (u : ℕ) (es : List GeomEntry × List GeomEntry) : List GeomEntry × List GeomEntry :=
  (shiftWrapEntries u es.1, shiftWrapEntries u es.2)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

private theorem shiftWrapEntries_one (u : ℕ) (p : List Step) (X : Word) (k : OccKey) :
    shiftWrapEntries u [(p,X,k)] = [(p,X,shiftWrapKey u k)] := rfl

/-- Increasing the initial leaf number never changes the position, the word, the
flattened node or the slot path. Only the leaf number in the final code moves. -/
theorem Record.wrapEs_add (i u o : ℕ) :
    Record.wrapEs Cat K r leg i (u + o) = shiftWrapPair u (Record.wrapEs Cat K r leg i o) := by
  induction i using Nat.strong_induction_on generalizing o with
  | _ i ih =>
  have hs (a : ℕ) (p : List Step) :
      (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p (u+o)) else ([],[])) =
      shiftWrapPair u (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([],[])) := by
    split
    · rw [Record.childOff_add, ih a ‹_›]
    · rfl
  rw [Record.wrapEs.eq_1 Cat K r leg i (u+o), Record.wrapEs.eq_1 Cat K r leg i o]
  split
  case isFalse => rfl
  rename_i hi
  simp only [dite_eq_ite, hs]
  cases r.exprs[i] with
  | placeCup p a n =>
    dsimp only
    split
    · simp only [shiftWrapPair, shiftWrapEntries_prefE, Record.childOff_add]
      rw [insCupsE_shiftWrapEntries Cat r u _ _ _ _ _ _
        (wrapBlockKey_add_cupBlocks Cat r u _ p _)]
    · rfl
  | rotate a k =>
    dsimp only
    split
    · simp only [shiftWrapPair, shiftWrapEntries_prefE, shiftWrapEntries_append, rotateE_add]
    · rfl
  | rotMap =>
    dsimp only
    split
    · split
      · split
        · simp only [shiftWrapPair, shiftWrapEntries_prefE, Nat.add_assoc, rotMapE_add]
        · rfl
      · rfl
    · rfl
  | detached =>
    dsimp only
    split
    · simp only [shiftWrapPair, shiftWrapEntries_prefE, Nat.add_assoc, Record.detTreeE_add]
    · rfl
  | mcomp =>
    dsimp only
    split
    · split <;> simp only [shiftWrapPair, shiftWrapEntries_prefE]
    · simp only [shiftWrapPair, shiftWrapEntries_prefE]
  | _ =>
    simp only [shiftWrapPair, shiftWrapEntries_nil, shiftWrapEntries_prefE,
      shiftWrapEntries_one, shiftWrapEntries_append, ownKey_add]

/-- Project the two lists to keys once at zero. The same two computations of the
shift give their values at any incoming leaf, including the leaf of a child. -/
theorem Record.wrapEs_key_program (i o : ℕ) :
    let atZero := Record.wrapEs Cat K r leg i 0
    let here := Record.wrapEs Cat K r leg i o
    shiftWrapKeysP.run (o, geomKeys atZero.1) = geomKeys here.1 ∧
      shiftWrapKeysP.run (o, geomKeys atZero.2) = geomKeys here.2 := by
  have h := Record.wrapEs_add Cat K r leg i o 0
  rw [Nat.add_zero] at h
  dsimp only
  rw [h]
  exact ⟨shiftWrapKeysP_run_geom _ _, shiftWrapKeysP_run_geom _ _⟩

end SymPlGH.Paper.Section14Composite
