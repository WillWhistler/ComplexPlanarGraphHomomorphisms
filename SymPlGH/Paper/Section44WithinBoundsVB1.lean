module

public import SymPlGH.Paper.Section44WithinBoundsVB1Defs
public import SymPlGH.Paper.Section44PrintedListDataW
public import SymPlGH.Paper.Section44CandidateOrder
public import SymPlGH.Paper.Section44SupplyAtLength
public import SymPlGH.Paper.Section44ShapeTargets

/-!
# Rule (VB1) of Section 41.4 on a certificate of Theorem 44.4

Section 41.4, *Within the bounds*, (VB1): "A number that validity fixes is fixed: there is one class wire for each
side and each half-degree, one coefficient for each vector of (RV1) to (RV3) and each representative, one identity
among the listed maps for each remainder, one conjugate for each grade wire and each plain wire, one carried wire for
each part of a leg and each empty path, and so on through the lists of the kind."

On a certificate `(s, g, w)` of the sorted odd branch the lists of the shape are read as follows (`WithinVB1`).
Each list has at most the number of members that validity asks for, and each member is one of the finitely many
that validity admits there: a required identity, a required row or query, the generator of a required term,
an entry of an index table of fixed size, or a slot below the number of the matrices. Repetitions are allowed, as
two unknowns of the same size have the same entry. The shape is uncompleted: its queries carry no diagram lists
and its grading part no membership lists; the completion adds them (Table 41.format).

* `ListIn A n l`: at most `n` members, each in `A`.
* `reqIdsPlain`, `reqIdsBrg`, `reqIdsGraded`: the identities that validity asks for among the further identities.
* `reqQueries`: the queries that validity asks for.
* `OuterRows`: the printed dimensions of the outer letters (rows 18, 21, 24 and (PC2)).
* `ProofBounds`: the bound on the objects of the carried wires, which Table 45.bounds does not list.
* `WithinVB1`: rule (VB1) on a certificate.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **The outer letters within their printed dimensions**: the two legs, then for each factor four grade wires and
duals, the wires of the relations, the objects and the wires of the nonzero carried wires, and both directions of
each connecting wire. -/
structure OuterRows (n ℓ : ℕ) (g : GPart) : Prop where
  length_eq : g.outer.length = 2 + (4 * g.fac.length + (allRules g.fac).length + 2 * outerN g) +
    2 * g.brg.length
  outerN_le : outerN g ≤ g.ans.length
  leg_le : ∀ i, i < g.outer.length → i < 2 → (g.outer.getD i (0, [], [])).1 ≤ dLeg n
  grade_le : ∀ i, i < g.outer.length → 2 ≤ i → i < 2 + 4 * g.fac.length → (g.outer.getD i (0, [], [])).1 ≤ dGrade n ℓ
  rel_le : ∀ i, i < g.outer.length → 2 + 4 * g.fac.length ≤ i →
    i < 2 + 4 * g.fac.length + (allRules g.fac).length → (g.outer.getD i (0, [], [])).1 ≤ dRel n ℓ
  carried_le : ∀ i, i < g.outer.length → 2 + 4 * g.fac.length + (allRules g.fac).length + outerN g ≤ i →
    i < 2 + (4 * g.fac.length + (allRules g.fac).length + 2 * outerN g) → (g.outer.getD i (0, [], [])).1 ≤ dRel n ℓ
  conn_le : ∀ i, i < g.outer.length → 2 + (4 * g.fac.length + (allRules g.fac).length + 2 * outerN g) ≤ i →
    (g.outer.getD i (0, [], [])).1 ≤ dConn n

/-- **The dimensions of the objects of the carried wires**, at most `dZ` (Section 45, *The numbers of a shape without
a row*: "A carried wire is the string of a connecting wire, a part of a leg or an empty path, and a connecting
wire; so its dimension is at most `n_P^{2n_num−1}`, by row 18."). -/
structure ProofBounds (dZ : ℕ) (g : GPart) : Prop where
  /-- The dimensions of the objects of the carried wires (the outer letters after those of the rules). -/
  carriedDim_le : ∀ i, i < g.outer.length → 2 + 4 * g.fac.length + (allRules g.fac).length ≤ i →
    i < 2 + 4 * g.fac.length + (allRules g.fac).length + outerN g → (g.outer.getD i (0, [], [])).1 ≤ dZ

/-! ### The matrices -/

section Mats

open SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Loops.Cut

/-- The integers of the candidate data at the code. -/
def candInts (c : SheetCode) (w : PrimCert) : SymPlGH.Decision.Compile.Bal.OddInts :=
  oddIntsCand paperLengthsP w.n c

/-- The bound on the slots of the plain calculus: the largest skeleton bound over the stable indices up to the
bound of Step 5. -/
def skelB (c : SheetCode) (w : PrimCert) : ℕ :=
  (List.range (printedIdx w.n (printedPeriod w) + 1)).foldr
    (fun ia m => max m (pairBndPrinted w.n (printedPeriod w) (prmW (candInts c w) (printedPeriod w) ia).skel)) 0

/-- **The index of the first slot of the grading part**: the slots of the plain calculus, of the columns and of the
decoding come first, below this index. -/
def matsN0 (c : SheetCode) (w : PrimCert) : ℕ :=
  oN0P paperLengthsP (candInts c w) (skelB c w) (oddNSXP paperLengthsP (candInts c w))

/-- The bound on the rows and columns of every slot. -/
def slotSizeB (c : SheetCode) (w : PrimCert) : ℕ :=
  max (skelB c w) (oSlotXP paperLengthsP (candInts c w) (skelB c w) (oddNSXP paperLengthsP (candInts c w)))

/-- **The literal constants of the code**: the literal states of the palette of the cyclic datum. -/
def litConsts (c : SheetCode) (w : PrimCert) : List (List (List NumC)) :=
  ((SymPlGH.Decision.Branch.cycOf c w).map fun cc => (OddPal.oddPal cc).map fun p => p.2.2).getD []

end Mats

/-! ### (VB1) -/

/-- **Rule (VB1) on a certificate of the sorted odd branch** at its layout `lay`, with the cyclic datum of `w`
read at the code `c`. -/
structure VB1At (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (dGr : ℕ) :
    Prop where
  /-- The completion adds the diagram lists of the queries. -/
  queries_bare : ∀ e ∈ s.queries, e.2.2 = []
  /-- The completion adds the membership lists. -/
  mems_nil : g.mems = []
  /-- The queries are those that validity asks for, each once, with normalized source words. -/
  queries_req : (s.queries.map fun e => (e.1, e.2.1)).Nodup ∧ ∀ e ∈ s.queries,
    Prog.nrm s.fillUniv e.1 = e.1 ∧ (e.1, e.2.1) ∈ reqQueryKeys w s.fillUniv g lay
  /-- The first further identity is the header of the layout; the others are identities that validity asks for
  and identities of the recorded dimensions of the conjugates. -/
  header : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧
    ListIn (reqIdsAll c w s g lay ++ dimIdsAll s.fillUniv g) (reqIdsAll c w s g lay ++ dimIdsAll s.fillUniv g).length
      rest
  /-- The matrices: those of the plain calculus, the columns and the decoding below `matsN0`, then the basis of the
  reference, the actions on the outer letters, the slots of the grading part and one slot for the recorded dimension
  of each presented conjugate; every entry of size at most `slotSizeB`, literal only at a unit column of the
  reference or a literal constant of the code. -/
  mats_len : s.mats.length ≤ matsN0 c w + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g + g.wraps.length
  mats_entries : ∀ m ∈ s.mats, m.1 ≤ slotSizeB c w ∧ m.2.1 ≤ slotSizeB c w ∧
    (m.2.2 = none ∨ (∃ i < s.kdim, m.2.2 = some (unitCol s.kdim i)) ∨
      ∃ lit ∈ litConsts c w, m.2.2 = some lit)
  /-- The swaps: a table `nsym × nsym` of slots. -/
  swaps : TableIn (List.range s.mats.length) s.nsym s.nsym s.swaps
  /-- The passages: a table `nsym × nrem` of slots. -/
  remPass : TableIn (List.range s.mats.length) s.nsym s.nrem s.remPass
  /-- The left actions: a table `(ncode + 1) × kdim` of slots. -/
  actL : TableIn (List.range s.mats.length) (s.dims.length + 1) s.kdim s.actL
  /-- The right actions. -/
  actR : TableIn (List.range s.mats.length) (s.dims.length + 1) s.kdim s.actR
  /-- The listed maps: remainder codes, slots. -/
  bmaps : ∀ b ∈ s.bmaps, b.1 ≤ s.nrem ∧ b.2.1 ≤ s.nrem ∧ b.2.2.2 < s.mats.length
  /-- The comparisons: `nrem + 1` rows of `nrem` blocks, codes and slots in range. -/
  eblocks : s.eblocks.length ≤ s.nrem + 1 ∧ ∀ row ∈ s.eblocks, row.length ≤ s.nrem ∧
    ∀ blk ∈ row, ∀ x ∈ blk, x.1 ≤ s.nrem ∧ x.2.2 < s.mats.length
  /-- The further tensors: slots in range, words of exchangeable wires. -/
  symGens : ∀ t ∈ s.symGens, t.2.2 < s.mats.length ∧ SymTok t.1 ∧ SymTok t.2.1
  /-- The words of the listed maps and of the comparisons are words of exchangeable wires. -/
  symToks : (∀ b ∈ s.bmaps, SymTok b.2.2.1) ∧ ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ x ∈ blk, SymTok x.2.1
  /-- The generators of the whole category: one for each generator of the plain calculus, at its flat codes, and
  one for each term of a row and each image, at the words of the layout; slots in range. -/
  catGens : s.catGens.length ≤ s.sharpItems.length + (origGens lay).length ∧ ∀ e ∈ s.catGens,
    e.2.2 < s.mats.length ∧ ((∃ x ∈ s.sharpItems, e.1 = x.1 ∧ e.2.1 = x.2.1) ∨
      ∃ o ∈ origGens lay, olc e.1 = olc o.1 ∧ olc e.2.1 = olc o.2.1 ∧ e.2.2 = o.2.2)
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
  rows; each with at most one term for each leaf of the table and one more. -/
  layRows : lay.2.2.2.2.length ≤ 1 + lay.2.1.length ^ 2 + 2 * lay.2.1.length + (OddPal.oddLeafD
      ((SymPlGH.Decision.Branch.cycOf c w).getD default)).length ∧
    ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ OddCol.oddLeafN (candInts c w) + 1 ∧ ∀ t ∈ r.2.2, t.1 < s.mats.length
  /-- The slots named by the layout and by the grading part are slots of the shape. -/
  slots_lt : (∀ k ∈ laySlots lay, k < s.mats.length) ∧ ∀ k ∈ gSlots g, k < s.mats.length
  /-- The literal letters are the two legs, each one wire; the words of the columns are words of letters. -/
  layWords : (∀ x ∈ lay.1.2.2.2.2, x.1.length = 1 ∧ ∀ c ∈ x.1, c ≤ (layShape s g).dims.length) ∧
    ∀ a ∈ lay.2.1, ∀ c ∈ a.2, c ≤ (layShape s g).dims.length
  /-- The rows are rows that validity asks for, and their terms read columns. -/
  layRowKeys : ∀ r ∈ lay.2.2.2.2, (r.1, r.2.1) ∈ reqRowKeys (layShape s g) lay
      (OddPal.oddLeafD ((SymPlGH.Decision.Branch.cycOf c w).getD default)) ∧
    ∀ t ∈ r.2.2, t.2 ∈ lay.2.1.map Prod.fst
  /-- The grading letters, rules and wraps are those of the factors and objects. -/
  gKeys : (∀ ℓ ∈ g.lets, ℓ.1 ∈ allLets g.fac) ∧ (∀ r ∈ g.rules, r.1 ∈ allRules g.fac) ∧
    ∀ wr ∈ g.wraps, wr.1 < g.lets.length ∧ wr.2.1 ≤ s.dims.length
  /-- The grading part: a grading letter for each sign of each factor, the basis of the reference, a wrap for each
  grading letter and object, a rule for each step. The checks of the grading part list both signed letters of every
  factor (`allLets`), the exchanges of both signs (`allRules`) and four outer letters for each factor (`OuterRows`),
  where Section 41.4, (PC5) and (VB1), list one grade wire for a finite factor and two for an infinite one. For a
  finite factor of order `o` the negative letter is a further wire, the realization of the inverse loop, whose grade
  is the grade of `s^{o−1}`; it satisfies every bound of Table 45.bounds that the positive one does (row 21,
  `OuterRows.grade_le`). No valid string contains it (`Factors.Valid`), and the redex of a step of a valid string is
  valid, so no reduction of a comparison or of an input letter passes through it; it enters only the checks of the
  legal rules and overlaps. -/
  lets : g.lets.length ≤ 2 * g.fac.length
  basis : g.basis.length = s.kdim
  wraps : g.wraps.length ≤ g.lets.length * (s.dims.length + 1)
  rules : g.rules.length ≤ (allRules g.fac).length
  /-- The outer letters within their printed dimensions (rows 18, 21, 24, (PC2)), each with `kdim` slots of each
  action. -/
  outer : OuterRows w.n (printedPeriod w) g ∧ ∀ o ∈ g.outer, o.2.1.length = s.kdim ∧ o.2.2.length = s.kdim
  /-- The answers: for each ordered pair of components the two cut letters of the legs and the cut letter of the
  unit (the off-diagonal ones zero); the input object a cut word of at most four letters; one label exponent for each
  factor. -/
  ans : g.ans.length ≤ 3 * g.brg.length ^ 2 ∧ ∀ a ∈ g.ans, a.1.length ≤ 4 ∧ a.2.1.length ≤ g.fac.length
  /-- The wire `D` of a relation and the wire `A_C` of a carried wire are single wires. -/
  presLen : (∀ r ∈ g.rules, r.2.1.1.length = 1) ∧ ∀ a ∈ g.ans, a.2.2.1.1.length ≤ 1
  /-- The bounds of the proof (`ProofBounds`). -/
  proof : ProofBounds dGr g

/-- **Rule (VB1) on a certificate** `x = (s, g, w)` at the code `c`, at its layout. -/
def WithinVB1 (dGr : ℕ) (c : SheetCode) (x : Shape × GPart × PrimCert) : Prop :=
  ∃ lay : Cols.ColsLayout, x.1.layout Cols.ColsLayout = some lay ∧ VB1At c x.2.2 x.1 x.2.1 lay dGr

end SymPlGH.Paper.PrintedRows
