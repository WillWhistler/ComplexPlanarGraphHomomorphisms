module

public import SymPlGH.Paper.Section44PrintedRows

/-!
# The printed rows 13 to 26, split into the plain calculus and the grading part

`PrintedRows13to26` (Theorem 44.4, Table 45.bounds) is the conjunction of the rows on the plain
calculus `s` (`PrintedRowsS`: rows 13a, 15, 16, 26 and (VB3), (VB4)), the rows on the grading part
`g` (`PrintedRowsG`: rows 13b, 20, 22, 23, 24 and (VB2)) and row 17 on the representatives of the
layout (`printedRows_of_split`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Run
open SymPlGH.Decision.Loops

/-- **The printed rows on the plain calculus**: rows 13a, 15, 16 and 26 with (VB3) and (VB4). -/
structure PrintedRowsS (n ℓ : ℕ) (s : Shape) : Prop where
  /-- Row 13: the dimension of the numbering algebra. -/
  kdim_le : s.kdim ≤ nuNum n
  /-- Row 15: the remainders. -/
  nrem_le : s.nrem ≤ nRem n
  /-- Row 15: the dimension of each remainder. -/
  remDim_le : ∀ l < s.nrem, s.dim (s.nsym + l) ≤ dRem n
  /-- Row 16: the exchangeable wire and its dual. -/
  nsym_le : s.nsym ≤ 2
  /-- Row 16: the dimension of the exchangeable wire. -/
  exDim_le : ∀ i < s.nsym, s.dim i ≤ dEx n
  /-- Row 16: the exchangeable wires of a comparison. -/
  cmp_le : ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ t ∈ blk, wires t.2.1 ≤ nCmp n
  /-- (VB3): the standard strings of the target of a comparison. -/
  cmpTerms_le : ∀ row ∈ s.eblocks, ∀ blk ∈ row, blk.length ≤ 2 ^ (2 * nPrime n)
  /-- Row 26: the listed maps besides the identities. -/
  listed_le : s.bmaps.length ≤ nRk n
  /-- Row 26: the strings of the listed maps. -/
  listedLen_le : ∀ b ∈ s.bmaps, wires b.2.2.1 ≤ lenListed n ℓ
  /-- Row 26: the strings of the further tensors. -/
  furtherLen_le : ∀ t ∈ s.symGens, wires t.1 + wires t.2.1 ≤ lenListed n ℓ
  /-- (VB4): the number of the further tensors (the symmetric generators after the two cups), at the
  dimension of the exchangeable wire of the shape. -/
  further_le : (s.symGens.drop 2).length ≤
    s.kdim * ∑ j ∈ Finset.range (lenListed n ℓ + 1), (2 * exDimOf s) ^ j

/-- **The printed rows on the grading part**: rows 13b, 20, 22, 23 and 24 with (VB2). -/
structure PrintedRowsG (n ℓ : ℕ) (s : Shape) (g : GPart) : Prop where
  /-- Row 13: the components. -/
  components_le : g.brg.length ≤ nuNum n
  /-- Row 20: the cyclic factors. -/
  factors_le : g.fac.length ≤ nuNum n ^ 2
  /-- Row 20: the order of a finite factor. -/
  order_le : ∀ o ∈ g.fac, o ≤ lCut n ℓ ^ (nuNum n ^ 2)
  /-- Row 22: the plain wires of a conjugate. -/
  conj_le : ∀ wr ∈ g.wraps, ∀ sm ∈ wr.2.2, sm.1.length ≤ lCj n ℓ
  /-- Row 23: the reduced grade word of a carried wire. -/
  gradeWord_le : ∀ a ∈ g.ans, gradeLen a ≤ lGw n ℓ
  /-- Row 24: the plain wires of a relation. -/
  rel_le : ∀ r ∈ g.rules, ∀ w ∈ presWords r.2.1, w.length ≤ lRel n ℓ
  /-- Row 24: the plain wires of a carried wire. -/
  carried_le : ∀ a ∈ g.ans, ∀ w ∈ presWords a.2.2.1, w.length ≤ lRel n ℓ
  /-- Row 24: the plain wires of a membership without further tensors, `l_fix`; the conjugate of a generator of
  the plain calculus by a grade wire, `l_cj (λ + 2n_cmp + 6)` at `λ = len_{n_rk + β}` (Table 44.lengths), at the
  layout of the shape. -/
  mem_le : ∀ lay : Cols.ColsLayout, s.layout Cols.ColsLayout = some lay →
    MemRows (lFix n ℓ) (lCj n ℓ * (lenListed n ℓ + 2 * nCmp n + 6)) s g lay
  /-- (VB2): a presentation of the wire of a relation. -/
  ruleTerms_le : ∀ r ∈ g.rules, vb2Slots (presSize s g r.2.1) r.2.1.2.length
  /-- (VB2): a presentation of the wire of a carried wire. -/
  ansTerms_le : ∀ a ∈ g.ans, vb2Slots (presSize s g a.2.2.1) a.2.2.1.2.length

/-- **The printed rows from their two parts and row 17.** -/
theorem printedRows_of_split {n ℓ : ℕ} {s : Shape} {lay : Cols.ColsLayout} {g : GPart} (hS : PrintedRowsS n ℓ s)
    (hG : PrintedRowsG n ℓ s g) (hW : WrapDimsVB2 s g) (hlay : s.layout Cols.ColsLayout = some lay)
    (hrep : lay.2.1.tail.length ≤ nRep n ℓ) :
    PrintedRows13to26 n ℓ s lay g where
  kdim_le := hS.kdim_le
  components_le := hG.components_le
  nrem_le := hS.nrem_le
  remDim_le := hS.remDim_le
  nsym_le := hS.nsym_le
  exDim_le := hS.exDim_le
  cmp_le := hS.cmp_le
  cmpTerms_le := hS.cmpTerms_le
  reps_le := hrep
  factors_le := hG.factors_le
  order_le := hG.order_le
  conj_le := hG.conj_le
  gradeWord_le := hG.gradeWord_le
  rel_le := hG.rel_le
  carried_le := hG.carried_le
  mem_le := hG.mem_le lay hlay
  listed_le := hS.listed_le
  listedLen_le := hS.listedLen_le
  furtherLen_le := hS.furtherLen_le
  further_le := hS.further_le
  wrapDims := hW
  ruleTerms_le := hG.ruleTerms_le
  ansTerms_le := hG.ansTerms_le

end SymPlGH.Paper.PrintedRows
