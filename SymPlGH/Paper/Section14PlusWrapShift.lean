module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryNodes

/-! Translating the keys of a compressed subexpression to its position in the whole expression. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- Translation affects only the original leaf, the first coordinate of the code. -/
def shiftWrapKey (u : ℕ) (k : OccKey) : OccKey :=
  (k.1, k.2.1, Nat.pair (u + (Nat.unpair k.2.2).1) (Nat.unpair k.2.2).2)

def shiftWrapEntries (u : ℕ) (es : List GeomEntry) : List GeomEntry :=
  es.map fun e => (e.1, e.2.1, shiftWrapKey u e.2.2)

theorem ownKey_add (q : ℕ × Bool) (u o : ℕ) :
    ownKey q (u + o) = shiftWrapKey u (ownKey q o) := by
  simp [ownKey, shiftWrapKey, encB]

theorem shiftWrapEntries_append (u : ℕ) (es fs : List GeomEntry) :
    shiftWrapEntries u (es ++ fs) = shiftWrapEntries u es ++ shiftWrapEntries u fs := by
  rw [shiftWrapEntries, List.map_append]
  rfl

theorem shiftWrapEntries_prefE (u : ℕ) (p : List Step) (es : List GeomEntry) :
    shiftWrapEntries u (prefE p es) = prefE p (shiftWrapEntries u es) := by
  simp only [prefE, shiftWrapEntries, List.map_map]
  rfl

theorem shiftWrapEntries_nil (u : ℕ) : shiftWrapEntries u [] = [] := rfl

theorem compressedBase_add {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}
    (t : CExpr S) (p : List Step) (u o : ℕ) :
    compressedBase t p (u+o) = u + compressedBase t p o := by
  induction p generalizing t o with
  | nil => simp only [compressedBase]
  | cons a p ih =>
    cases t <;> cases a <;> simp only [compressedBase, Nat.add_assoc, ih]

theorem Record.childOff_add (i : ℕ) (p : List Step) (u o : ℕ) :
    Record.childOff Cat K r i p (u + o) = u + Record.childOff Cat K r i p o :=
  compressedBase_add _ p u o

end SymPlGH.Paper.Section14Composite
