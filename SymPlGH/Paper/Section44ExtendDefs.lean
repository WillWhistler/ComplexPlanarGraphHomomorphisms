module

public import SymPlGH.Paper.Section44WithinBoundsVB1Defs

/-!
# Slots and further identities appended to a certificate (Theorem 44.4)

The recorded dimensions of the presented conjugates (`wrapDimIds`) are slots and further identities appended after
those of a certificate. Validity and the sentence of the certificate carry over when every slot that the certificate
reads lies below the slots appended.

* `Shape.appendSI s vs ids`: the slots `vs` appended after the slots of `s`, the identities `ids` after its further
  identities;
* `tokSlots`: the slots named by a token list;
* `SlotsBelow s g N`: every slot named by the tables of `s`, by its layout, by its further identities and by the
  grading part `g` lies below `N`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

namespace Shape

/-- **Slots and further identities appended to a shape**: the slots `vs` after the slots of `s`, the identities
`ids` after its further identities. -/
def appendSI (s : Shape) (vs : List DSlot) (ids : List (List MTok × List MTok)) : Shape :=
  s.extend vs (s.extra ++ ids)

@[simp] theorem mats_appendSI (s : Shape) (vs : List DSlot) (ids : List (List MTok × List MTok)) :
    (s.appendSI vs ids).mats = s.mats ++ vs.map DSlot.entry := rfl

@[simp] theorem extra_appendSI (s : Shape) (vs : List DSlot) (ids : List (List MTok × List MTok)) :
    (s.appendSI vs ids).extra = s.extra ++ ids := rfl

end Shape

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded

/-- The slots named by a token list: the indices of its slot tokens `(0, k, _)`. -/
def tokSlots (ts : List MTok) : List ℕ := ts.filterMap fun t => if t.1 = 0 then some t.2.1 else none

/-- **The slots read by a certificate lie below `N`**: the slots of its swaps, passages, actions, listed maps,
comparisons, further tensors and generators of the whole category, of its layout, of its further identities and of its
grading part, with the slot tokens of its membership witnesses (`packRequest`: after the two letter lists). -/
structure SlotsBelow (s : Shape) (g : GPart) (N : ℕ) : Prop where
  swaps : ∀ row ∈ s.swaps, ∀ k ∈ row, k < N
  remPass : ∀ row ∈ s.remPass, ∀ k ∈ row, k < N
  actL : ∀ row ∈ s.actL, ∀ k ∈ row, k < N
  actR : ∀ row ∈ s.actR, ∀ k ∈ row, k < N
  bmaps : ∀ b ∈ s.bmaps, b.2.2.2 < N
  eblocks : ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ x ∈ blk, x.2.2 < N
  symGens : ∀ t ∈ s.symGens, t.2.2 < N
  catGens : ∀ e ∈ s.catGens, e.2.2 < N
  lay : ∀ lay : Cols.ColsLayout, s.layout Cols.ColsLayout = some lay → ∀ k ∈ laySlots lay, k < N
  gslots : ∀ k ∈ gSlots g, k < N
  extra : ∀ e ∈ s.extra, ∀ k ∈ tokSlots e.1 ++ tokSlots e.2, k < N
  mems : ∀ m ∈ g.mems, ∀ op ∈ m.drop 2, op.1 = 0 → op.2.1 < N

end SymPlGH.Paper.PrintedRows
