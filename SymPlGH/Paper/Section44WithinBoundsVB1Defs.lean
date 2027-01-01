module

public import SymPlGH.Paper.Section44PrintedRows
public import SymPlGH.Decision.Compile.Bal.Graded.MemKeys
public import SymPlGH.Decision.Compile.Bal.OddCol.SumEx
public import SymPlGH.Paper.Section44QueryTrim

/-!
# Rule (VB1) of Section 41.4: the lists that validity asks for

The lists, slots and keys that rule (VB1) reads on a certificate of Theorem 44.4: bounded lists (`ListIn`,
`TableIn`), the words of exchangeable wires (`SymTok`), the required identities (`reqIdsAll`), queries
(`reqQueryKeys`) and rows (`reqRowKeys`), the slots of the layout and of the grading part, and the printed
dimensions of the wires of the grading part.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### Bounded lists -/

/-- **A list with at most `n` members, each in `A`.** -/
def ListIn {α : Type} (A : List α) (n : ℕ) (l : List α) : Prop := l.length ≤ n ∧ ∀ x ∈ l, x ∈ A

/-- **A table of `r` rows of `c` entries, each in `A`.** -/
def TableIn {α : Type} (A : List α) (r c : ℕ) (t : List (List α)) : Prop :=
  t.length = r ∧ ∀ row ∈ t, row.length = c ∧ ∀ x ∈ row, x ∈ A

/-- The words of letter codes at most `C` of length at most `L`. -/
def wordsLe (C L : ℕ) : List (List ℕ) := Decision.Bounded.listsLe (List.range (C + 1)) L

/-- The letters of a token list of a word of exchangeable wires: `true` for the dual `Ex^∨` (code `1`). -/
def symLetters (t : List ℕ) : List Bool := t.filterMap fun c => if 2 ≤ c then some (decide (c = 3)) else none

/-- **A word of exchangeable wires in its token form**: the right-nested word on a list of the two exchangeable
letters `Ex`, `Ex^∨` (codes `0`, `1`), in postfix tokens. -/
def SymTok (t : List ℕ) : Prop :=
  t = encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL (symLetters t)))

/-! ### The required identities -/

/-- **The identities asked for by the checks of the plain calculus** (no bridges): the identities of the column
form, the block and size identities of the layout, and the further identities of the branch. -/
def reqIdsPlain (c : SheetCode) (w : PrimCert) (s : Shape) (lay : Cols.ColsLayout) : Ids :=
  Cols.colIds s lay (OddPal.oddPullW c w) ++ blkReq s lay.toRows ++ sizeReq s lay.toRows ++ oddMoreW c w s lay

/-- The identities `slot k = ts` that a decoding slot can read, at slots below `M`. -/
def slotIdsOf (M : ℕ) (ts : List MTok) : Ids := (List.range M).map fun k => ([(0, k, 0)], ts)

/-- **The identities asked for by the checks with bridges**: those of the column shape, its size identities, the
further identities of the branch at the column shape, the map tests of the original generators, the identities of
the answer tests and the identities that the decoding slots read. -/
def reqIdsBrg (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Ids :=
  Cols.colIds (colShape s g lay) lay (OddPal.oddPullW c w) ++
    (Cols.blkSz (colShape s g lay) lay ++ [colId lay.1.2.1 ((colShape s g lay).csz
      ((colShape s g lay).gl' ((colShape s g lay).canonG lay.toRows.2.2.1)))]) ++
    oddMoreW c w (colShape s g lay) lay ++
    (origGens lay).flatMap (fun e => rdIds (ltabOf s g) (olc e.1) (olc e.2.1) e.2.2) ++
    (ansTestsAll s g lay).flatMap Prod.snd ++
    (decEntsLay s g lay).flatMap fun e => slotIdsOf s.mats.length e.2.2.1 ++ slotIdsOf s.mats.length e.2.2.2

/-- **The identities asked for by the grading part**: those of the grading letters, wraps, outer letters and
rules, the map tests of its listed maps, the identities of the answers and of the bridges. -/
def reqIdsGraded (s : Shape) (g : GPart) : Ids :=
  reqIds s g ++
    (if g.lets.length = 0 then [] else (slotsG s g).flatMap fun x => rdIds (ltabOf s g) x.1 x.2.1 x.2.2) ++
    g.ans.flatMap (ansIds (ltabOf s g) g.lets g.fac) ++
    (if g.brg = [] then [] else brgIds (ltabOf s g) g.brg)

/-- **The identities of the recorded dimensions** of the presented conjugates (`wrapDimIds`). -/
def dimIdsAll (s : Shape) (g : GPart) : Ids := (List.range g.wraps.length).flatMap (wrapDimIds s g)

/-- **All identities asked for** at a certificate, read at its completed shape. -/
def reqIdsAll (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Ids :=
  (if g.brg = [] then reqIdsPlain c w s.fillUniv lay else reqIdsBrg c w s.fillUniv g lay) ++
    reqIdsGraded s.fillUniv g ++ s.fillUniv.slotEqIds

/-! ### The required queries -/

/-- The queries asked for by a tested space `H(iU, jV)` (`queriesPresent`): `U → B V` for every listed map
`b : R_i B → R_j`, and `U → 1 V` when `i = j`. -/
def queriesOf (s : Shape) (t : (ℕ × List ℕ) × (ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  (s.bmaps.filter fun b => b.1 = ocN s t.1.1 ∧ b.2.1 = ocN s t.2.1).map
      (fun b => (t.1.2, Prog.nrm s b.2.2.1 ++ Prog.nrm s t.2.2 ++ [1])) ++
    (if ocN s t.1.1 = ocN s t.2.1 then [(t.1.2, [0] ++ Prog.nrm s t.2.2 ++ [1])] else [])

/-- **The queries asked for** at a certificate: those of the tested spaces of the layout (no bridges), or those of
the decoding entries (bridges). -/
def reqQueries (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : List (List ℕ × List ℕ) :=
  if g.brg = [] then (testsAtFn s lay.toRows []).flatMap fun t => queriesOf s t.1
  else (decEntsLay s g lay).flatMap fun e => queriesOf s e.1

/-- **The tests of the branch at a layout** (`oddTests` at a shape whose layout is `lay`). -/
def oddTestsAt (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : List TestSpec :=
  if g.brg = [] then testsAtFn s lay.toRows (mixedPairs w.n 3) else decTests s g lay (mixedPairs w.n 3)

theorem oddTests_eq_oddTestsAt {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (h : s.layout Cols.ColsLayout = some lay) : oddTests c w s g = oddTestsAt w s g lay := by
  unfold oddTests oddTestsAt
  rw [h]
  rfl

/-- **The tested spaces of the branch** do not depend on the further identities or the queries of the shape. -/
theorem oddTestsAt_withMEQ (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout)
    (e : List (List MTok × List MTok)) (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    (oddTestsAt w (s.withMEQ s.mats e qs) g lay).map Prod.fst = (oddTestsAt w s g lay).map Prod.fst := by
  unfold oddTestsAt
  split_ifs
  · rw [testsAtFn_withMEQ]
  · simp only [decTests, List.map_map, Function.comp_def, OddCol.decEntsLay_withMEQ g s e qs lay]

/-- **The keys of the required queries**, normalized source word and target word, each once: those of the tested
spaces of the layout or of the decoding entries, those of the memberships, and those of the spaces that the listed
checks of the tests of the branch read (the completed lists of Lemma 43.1). -/
def reqQueryKeys (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : List (List ℕ × List ℕ) :=
  ((reqQueries s g lay ++ s.memQueryKeys g ++ s.readKeys (oddTestsAt w s g lay)).map
    fun q => (Prog.nrm s q.1, q.2)).dedup

/-! ### The bounds of the proof of Theorem 44.4 -/

/-- `l_rep = 3ℓ · 2^{n_rep}`: the length of the string of a representative (Theorem 44.4, Step 3). -/
def lRep (n ℓ : ℕ) : ℕ := 3 * ℓ * 2 ^ nRep n ℓ

/-! ### The printed dimensions of the wires of the grading part -/

/-- `l_s`, the length of a grade wire (row 21). -/
def lS (n ℓ : ℕ) : ℕ := SymPlGH.Decision.Loops.Cut.gradeWireLen (nuNum n) (lCut n ℓ)

/-- `l_ord` (Step 4). -/
def lOrd (n ℓ : ℕ) : ℕ := SymPlGH.Decision.Loops.Cut.ordLen (nuNum n) (lCut n ℓ)

/-- Row 21, third quantity: the dimension of a grade wire and of its dual, `n_num + n_P^{l_s}`. -/
def dGrade (n ℓ : ℕ) : ℕ := nuNum n + nP n ^ lS n ℓ

/-- Row 24, third quantity: the dimension of the wire `D` of a relation and of the wire `A_C` of a carried wire,
`n_num n_P^k` with `k = max {2 l_ord l_s, 2 n_num + 1 + l_gw l_s}`. -/
def dRel (n ℓ : ℕ) : ℕ := nuNum n * nP n ^ max (2 * lOrd n ℓ * lS n ℓ) (2 * nuNum n + 1 + lGw n ℓ * lS n ℓ)

/-- Row 18, second quantity: the dimension of a connecting wire, `n_P^{n_num - 1}`. -/
def dConn (n : ℕ) : ℕ := nP n ^ (nuNum n - 1)

/-- (PC2): the dimension of a leg wire, the dimension of the numbering algebra times `n⁴`. -/
def dLeg (n : ℕ) : ℕ := nuNum n * nPrime n

/-- **The number of the nonzero cut letters** read from the length of the outer table: the outer letters are the
two legs, four grade wires and duals for each factor, a wire for each rule, the object and the wire of each nonzero
carried wire, and both directions of each connecting wire. -/
def outerN (g : GPart) : ℕ :=
  (g.outer.length - (2 + 4 * g.fac.length + (allRules g.fac).length) - 2 * g.brg.length) / 2

/-- The dimension of the carried wire of a part of a leg or of an empty path: `n_P^{2 n_num − 1}` (Section 45, *The
numbers of a shape without a row*). -/
def dCarried (n : ℕ) : ℕ := nP n ^ (2 * nuNum n - 1)

/-! ### The slots of the grading part -/

/-- **The slots of the grading part**: for each grading letter its cup, its unit and inverse unit, its reversed cup
and the summands of its wraps; for each rule the summands of its object and three slots; for each carried wire the
summands of its wire and three slots; one slot for each bridge. -/
def gSlotCount (g : GPart) : ℕ :=
  4 * g.lets.length + (g.wraps.map fun w => w.2.2.length).sum + (g.rules.map fun r => r.2.1.2.length + 3).sum +
    (g.ans.map fun a => a.2.2.1.2.length + 3).sum + g.brg.length


/-! ### Slots and keys of the layout and of the grading part -/

/-- **The shape on which the layout is read**: the completed shape, with the outer letters appended when there are
bridges (the column shape of the checks with bridges). -/
def layShape (s : Shape) (g : GPart) : Shape :=
  if g.brg = [] then s.fillUniv else s.fillUniv.withOuter g.outer

/-- The slots named by a layout: the unit and the decoding slot, the cups, the basis columns, the encodings of the
literal letters, the columns, the images and the generators of the terms of the rows. -/
def laySlots (lay : Cols.ColsLayout) : List ℕ :=
  lay.1.1 :: lay.1.2.1 :: (lay.1.2.2.1.map Prod.fst ++ lay.1.2.2.2.1 ++ lay.1.2.2.2.2.map Prod.snd ++
    lay.2.1.map Prod.fst ++ lay.2.2.2.1.flatMap (fun im => [im.1, im.2.1]) ++
    lay.2.2.2.2.flatMap fun r => r.2.2.map Prod.fst)

/-- **The rows that validity asks for**: the empty row, a join row for each ordered pair of columns, a bend row for
each cup and column, and the leaf rows of the primitive states, with the letter codes of their words. -/
def reqRowKeys (s : Shape) (lay : Cols.ColsLayout) (leaves : List (List MTok × List ℕ)) :
    List (List MTok × List ℕ) :=
  (Cols.emptyLhsC lay.1.1, []) ::
    ((lay.2.1.flatMap fun a => lay.2.1.map fun b => (Cols.joinLhsC s lay.1.2.2.2.1 a b, a.2 ++ b.2)) ++
    (lay.1.2.2.1.flatMap fun cu => lay.2.1.map fun a =>
      (Cols.bendLhsC s lay.1.2.2.2.1 lay.1.2.2.2.2 cu a,
        Cols.sortW lay.1.2.2.2.2 cu.2.1 ++ (a.2 ++ Cols.sortW lay.1.2.2.2.2 cu.2.2))) ++
    leaves.map fun kw => (Cols.leafLhsC s lay.1.2.2.2.2 lay.1.1 kw.1 kw.2, Cols.litCodes lay.1.2.2.2.2 kw.2))

/-- The slots named by a grading part: the slots of the grading letters, of the summands of the wraps, of the rules
and their objects, of the answers and their wires, of the bridges, the basis and the action slots of the outer
letters. -/
def gSlots (g : GPart) : List ℕ :=
  g.lets.flatMap (fun ℓ => [ℓ.2.2.1.1, ℓ.2.2.1.2.1, ℓ.2.2.1.2.2, ℓ.2.2.2]) ++
    g.wraps.flatMap (fun w => w.2.2.map Prod.snd) ++
    g.rules.flatMap (fun r => r.2.1.2.map Prod.snd ++ [r.2.2.1, r.2.2.2.1, r.2.2.2.2]) ++
    g.ans.flatMap (fun a => a.2.2.1.2.map Prod.snd ++ [a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2]) ++
    g.brg.flatMap (fun b => [b.1, b.2.2.2]) ++ g.basis ++ g.outer.flatMap (fun o => o.2.1 ++ o.2.2)

end SymPlGH.Paper.PrintedRows
