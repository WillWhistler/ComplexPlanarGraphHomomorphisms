module

public import SymPlGH.Paper.Section44WithinBoundsVB1Defs
public import SymPlGH.Decision.Compile.Bal.OddPal.Prog

/-!
# Rule (VB1) at the completion of the cut table

Section 41.4, *Within the bounds*, (VB1), at the shape, grading part and layout of the completion of the proof of
Theorem 44.4 (`VB1Cut`): the clauses of (VB1) that the cut table fixes, with the bound `N₀` on the slots of the plain
calculus, the columns and the decoding, the bound `Sz` on the sizes of the slots and the literal constants `lits`.
The clauses on the skeleton, on the queries and on the outer dimensions are read elsewhere.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **Rule (VB1) at the completion of the cut table**: the clauses fixed by the grading part, the layout, the
further identities, the matrices and the generators of the whole category. -/
structure VB1Cut (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (N₀ Sz : ℕ)
    (lits : List (List (List NumC))) (nT : ℕ) : Prop where
  /-- The completion adds the membership lists. -/
  mems_nil : g.mems = []
  /-- The grading letters, rules and wraps are those of the factors and objects. -/
  gKeys : (∀ ℓ ∈ g.lets, ℓ.1 ∈ allLets g.fac) ∧ (∀ r ∈ g.rules, r.1 ∈ allRules g.fac) ∧
    ∀ wr ∈ g.wraps, wr.1 < g.lets.length ∧ wr.2.1 ≤ s.dims.length
  /-- The grading part: a grading letter for each sign of each factor, the basis of the reference, a wrap for each
  grading letter and object, a rule for each step. -/
  lets : g.lets.length ≤ 2 * g.fac.length
  basis : g.basis.length = s.kdim
  wraps : g.wraps.length ≤ g.lets.length * (s.dims.length + 1)
  rules : g.rules.length ≤ (allRules g.fac).length
  /-- The answers: for each ordered pair of components the two cut letters of the legs and the cut letter of the
  unit (the off-diagonal ones zero); the input object a cut word of at most four letters; one label exponent for each
  factor. -/
  ans : g.ans.length ≤ 3 * g.brg.length ^ 2 ∧ ∀ a ∈ g.ans, a.1.length ≤ 4 ∧ a.2.1.length ≤ g.fac.length
  /-- The wire `D` of a relation and the wire `A_C` of a carried wire are single wires, or empty at an empty path. -/
  presLen : (∀ r ∈ g.rules, r.2.1.1.length = 1) ∧ ∀ a ∈ g.ans, a.2.2.1.1.length ≤ 1
  /-- Each outer letter has `kdim` slots of each action. -/
  outerSlots : ∀ o ∈ g.outer, o.2.1.length = s.kdim ∧ o.2.2.length = s.kdim
  /-- The slots named by the grading part are slots of the shape. -/
  gSlots_lt : ∀ k ∈ gSlots g, k < s.mats.length
  /-- The layout: the basis has `kdim` slots; the literal letters, the cups, the images and the columns have their
  slots in range. -/
  layBasis : lay.1.2.2.2.1.length = s.kdim ∧ ∀ i ∈ lay.1.2.2.2.1, i < s.mats.length
  /-- Row 17: the strings of the representatives have length at most `l_rep`. -/
  rep_le : ∀ a ∈ lay.2.1, a.2.length ≤ lRep w.n (printedPeriod w)
  /-- The layout: two carrier cups, two literal letters, an image for each cup. -/
  layCups : lay.1.2.2.1.length = 2
  layLits : lay.1.2.2.2.2.length = 2
  layImages : lay.2.2.2.1.length = 2
  /-- The columns: the zero column and one for each representative. -/
  layCols : lay.2.1.length ≤ nRep w.n (printedPeriod w) + 1 ∧ ∀ a ∈ lay.2.1, a.1 < s.mats.length
  /-- The rows: the empty row, a join row for each ordered pair of columns, two bend rows for each column, the leaf
  rows; each with at most `nT` terms, one for each leaf of the table. -/
  layRows : lay.2.2.2.2.length ≤ 1 + lay.2.1.length ^ 2 + 2 * lay.2.1.length + (OddPal.oddLeafD
      ((SymPlGH.Decision.Branch.cycOf c w).getD default)).length ∧
    ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nT ∧ ∀ t ∈ r.2.2, t.1 < s.mats.length
  /-- The literal letters are the two legs, each one wire; the words of the columns are words of letters. -/
  layWords : (∀ x ∈ lay.1.2.2.2.2, x.1.length = 1 ∧ ∀ c ∈ x.1, c ≤ (layShape s g).dims.length) ∧
    ∀ a ∈ lay.2.1, ∀ c ∈ a.2, c ≤ (layShape s g).dims.length
  /-- The rows are rows that validity asks for, and their terms read columns. -/
  layRowKeys : ∀ r ∈ lay.2.2.2.2, (r.1, r.2.1) ∈ reqRowKeys (layShape s g) lay
      (OddPal.oddLeafD ((SymPlGH.Decision.Branch.cycOf c w).getD default)) ∧
    ∀ t ∈ r.2.2, t.2 ∈ lay.2.1.map Prod.fst
  /-- The slots named by the layout are slots of the shape. -/
  laySlots_lt : ∀ k ∈ laySlots lay, k < s.mats.length
  /-- The first further identity is the header of the layout. -/
  header : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧
    ListIn (reqIdsAll c w s g lay) (reqIdsAll c w s g lay).length rest
  /-- The matrices: those below `N₀`, then the basis of the reference, the actions on the outer letters and the
  slots of the grading part; every entry of size at most `Sz`, literal only at a unit column of the reference or a
  literal constant. -/
  mats_len : s.mats.length ≤ N₀ + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g
  mats_entries : ∀ m ∈ s.mats, m.1 ≤ Sz ∧ m.2.1 ≤ Sz ∧
    (m.2.2 = none ∨ (∃ i < s.kdim, m.2.2 = some (unitCol s.kdim i)) ∨ ∃ lit ∈ lits, m.2.2 = some lit)
  /-- The generators of the whole category: one for each generator of the plain calculus, at its flat codes, and
  one for each term of a row and each image, at the words of the layout; slots in range. -/
  catGens : s.catGens.length ≤ s.sharpItems.length + (origGens lay).length ∧ ∀ e ∈ s.catGens,
    e.2.2 < s.mats.length ∧ ((∃ x ∈ s.sharpItems, e.1 = x.1 ∧ e.2.1 = x.2.1) ∨
      ∃ o ∈ origGens lay, olc e.1 = olc o.1 ∧ olc e.2.1 = olc o.2.1 ∧ e.2.2 = o.2.2)
  /-- The declarations of the odd generators and the two palettes of the cyclic datum are among the slots. -/
  palette : (OddPal.oddGensC ((cycOf c w).getD default)).length +
    2 * 2 ^ (((cycOf c w).getD default).1 + 1) ≤ s.mats.length
  /-- The grading part has bridges. -/
  brg_ne : g.brg ≠ []

end SymPlGH.Paper.PrintedRows
