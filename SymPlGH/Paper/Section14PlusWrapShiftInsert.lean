module

public import SymPlGH.Paper.Section14PlusWrapShift

/-! Translation of occurrence keys for placed cups and the two forms of rotation. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (r : Record)

private theorem insE_shiftWrapEntries (u : ℕ) (d : Disc Letter (Piece P)) (n : ℕ) (X : Word)
    (k : OccKey) (es : List GeomEntry) :
    insE (plusKinds Cat r.program) d n X (shiftWrapKey u k) (shiftWrapEntries u es) =
      shiftWrapEntries u (insE (plusKinds Cat r.program) d n X k es) := by
  simp only [insE, shiftWrapEntries, List.map_cons, List.map_map]
  rfl

/-- Placing the cups only consults keys in the range of block indices. -/
theorem insCupsE_shiftWrapEntries (u : ℕ) (d : Disc Letter (Piece P)) (n : ℕ) (Xs : List Word)
    (kf kf' : ℕ → OccKey) (es : List GeomEntry) (hk : ∀ j < Xs.length, kf' j = shiftWrapKey u (kf j)) :
    insCupsE (plusKinds Cat r.program) d n Xs kf' (shiftWrapEntries u es) =
      shiftWrapEntries u (insCupsE (plusKinds Cat r.program) d n Xs kf es) := by
  induction Xs generalizing d n kf kf' es with
  | nil => rfl
  | cons X Xs ih =>
    rw [insCupsE, insCupsE, hk 0 (by simp), insE_shiftWrapEntries]
    exact ih _ _ (fun j => kf (j+1)) (fun j => kf' (j+1)) _ fun j hj =>
      hk (j+1) (Nat.succ_lt_succ hj)

theorem rotateE_add (ws : WordProgram) (c₁ : List Item) (u o : ℕ) :
    rotateE Cat ws c₁ (u+o) = shiftWrapEntries u (rotateE Cat ws c₁ o) := by
  simp only [rotateE, shiftWrapEntries, List.map_map, Nat.add_assoc, ownKey_add _ u]
  rfl

theorem rotMapE_add (ws : WordProgram) {α β : Type} (oR : Option α) (oL : Option β)
    (c₁ : List Item) (u base : ℕ) (inner : List GeomEntry) :
    rotMapE Cat ws oR oL c₁ (u+base) (shiftWrapEntries u inner) =
      shiftWrapEntries u (rotMapE Cat ws oR oL c₁ base inner) := by
  rw [rotMapE, rotMapE, shiftWrapEntries_append, shiftWrapEntries_prefE]
  simp only [shiftWrapEntries, List.map_map, Nat.add_assoc, ownKey_add _ u]
  rfl


end SymPlGH.Paper.Section14Composite
