module

public import SymPlGH.Decision.Compile.Bal.RowsUnit
public import SymPlGH.Decision.Compile.Bal.OrdPal.Code

/-!
# The further identities of the ordinary branch in row form

Section 43 (the rows on the replica with sole self-dual carrier `A`, encoding `A` identically and `X`
isometrically in `A A`) with Section 43 and Theorem 45.2. The layout of a
certificate names the carrier by its encoding list: the first carrier code is `A` (`codeA`), and the first
coordinate cup is its cup (`cupA`). The odd sort `X` is encoded in `A A` by the matrix `J` at the slot `jSlot`,
with the scalar `κ⁻¹` at `kSlot`; the projection `J J⁺` is at `pSlot`; the primitive state of the palette entry
`k` encoded in the carrier is at `encSlot k`, on the word `palCodes k` (`A` for `A`, `A A` for `X`).

`ordTyped` checks that the words of the layout are words of the carrier:
* the code of `A` is a letter;
* the tested word is `A A`;
* the leaves have words of the carrier and distinct slots;
* every image is a listed generator between its own words, the empty word written `[]` or `[0]` (`olc`);
* there is exactly one cup, of the literal size of a sort, with an image `1 → A A`; `J J⁺` has an image
  `A A → A A`;
* every encoded primitive state has a listed row (the leaf rows of Section 43 at the encoded states), and so has the
  self-pairing of `X` bent through the carrier (`capXLhs`, Section 43: the self-pairing of `X` is an extra map),
  with terms on `A A A A`;
* every term `B u` of a row uses an image from the word of its leaf to the word of the row;
* the row of the empty state is listed.

`ordIds` lists the identities used by the decoding:
* the decoded unitor identities of the unit and of the carrier (`luId`, `ruId`);
* the sizes of the unit, the basis columns, the encoding slot, the actions and the leaves, of `J`, `κ⁻¹`, `J J⁺`
  and of the encoded states;
* the cup of `A` equals the primitive state of the identity of `A` in the palette (slot `12`);
* (I1) `κ⁻¹ ⊗ (J^† J) = 1`; the encoding identity: every encoded state is `J` on the letters `X` of the palette state;
  the projection identity: the projection is `κ⁻¹ ⊗ (J J^†)`.

`ordMore` is `ordIds` at a typed layout and the false identity `1 = 0` otherwise.

The letter codes of the object of a word of codes (`olc`) write the empty word as `[0]`, the reference: the code
lists of a layout write it as `[]` (so that its encoding is `η̂`), those of the generators of the whole category of a
realization as `[0]`; both have the same right-nested word (`Shape.canonG_olc`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

/-- **The letter codes of the object of a word of codes**: `[0]`, the reference, for the empty word. -/
def olc (l : List ℕ) : List ℕ := if l = [] then [0] else l

/-- The right-nested word of a code list is that of the letter codes of its object. -/
theorem Shape.canonG_olc (s : Shape) (l : List ℕ) : s.canonG (olc l) = s.canonG l := by
  unfold olc
  split_ifs with h
  · subst h
    rfl
  · rfl

/-- Code lists with the same letter codes of their objects have the same right-nested word. -/
theorem Shape.canonG_eq_of_olc (s : Shape) {l l' : List ℕ} (h : olc l = olc l') : s.canonG l = s.canonG l' := by
  rw [← s.canonG_olc l, h, s.canonG_olc]

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Compile RowsEnc

/-- The code of the carrier `A`: the first carrier code of the encoding list. -/
def codeA (lay : RowsLayout) : ℕ := (lay.1.2.2.2.2.getD 0 (0, 0)).1
/-- The cup entry of the carrier: the first cup. -/
def cupA (lay : RowsLayout) : ℕ × ℕ × ℕ := lay.1.2.2.1.getD 0 (0, 0, 0)
/-- The leaf entry with a given slot (the first one listed). -/
def leafOf (lay : RowsLayout) (b : ℕ) : ℕ × ℕ × List ℕ :=
  lay.2.1.getD (lay.2.1.findIdx fun y => decide (y.1 = b)) (0, 0, [])
/-- The literal size of a sort in the replica: one class per digit (`ordDeg c` digits). -/
def qOfAt (c : SheetCode) : ℕ := nCls c ^ ordDegAt pf c

/-- `qOfAt` at the period of the procedure. -/
abbrev qOf := @qOfAt codePeriod

/-- The sorts of the target of the palette entry `j`. -/
def tgtSA (j : ℕ) : List Bool := if j % 2 = 1 then srcB (j / 2) else tgtB (j / 2)
/-- The sorts of the word of the primitive state of the palette entry `j` (reversed source, target). -/
def palSorts (j : ℕ) : List Bool := (srcSA j).reverse ++ tgtSA j

/-- The slot of the primitive state of the palette entry `k` encoded in the carrier, after the `np` palette
slots. -/
def encSlotAt (c : SheetCode) (k : ℕ) : ℕ := 2 * (ordLAt pf c + 8) + k

/-- `encSlotAt` at the period of the procedure. -/
abbrev encSlot := @encSlotAt codePeriod

/-- The slot of the encoding `J : X → A A`. -/
def jSlotAt (c : SheetCode) : ℕ := 2 * (2 * (ordLAt pf c + 8))

/-- `jSlotAt` at the period of the procedure. -/
abbrev jSlot := @jSlotAt codePeriod

/-- The slot of the scalar `κ⁻¹` with `κ⁻¹ ⊗ (J^† J) = 1`. -/
def kSlotAt (c : SheetCode) : ℕ := 2 * (2 * (ordLAt pf c + 8)) + 1

/-- `kSlotAt` at the period of the procedure. -/
abbrev kSlot := @kSlotAt codePeriod

/-- The slot of the projection `J J⁺`. -/
def pSlotAt (c : SheetCode) : ℕ := 2 * (2 * (ordLAt pf c + 8)) + 2

/-- `pSlotAt` at the period of the procedure. -/
abbrev pSlot := @pSlotAt codePeriod

/-- The codes of a list of sorts encoded in the carrier: `A` for `A`, `A A` for `X`. -/
def encCodes (a : ℕ) (ss : List Bool) : List ℕ := ss.flatMap fun b => if b then [a, a] else [a]

/-- The codes of the encoded word of the primitive state of the palette entry `j`. -/
def palCodes (lay : RowsLayout) (j : ℕ) : List ℕ := encCodes (codeA lay) (palSorts j)

/-- **The leg map of a list of sorts** as tokens: the slot `j` on `X`, the identity of size `q` on `A`, right
nested and closed by the identity of size one. -/
def legTok (q j : ℕ) : List Bool → List MTok
  | [] => [(1, 1, 0)]
  | b :: ss => (if b then [(0, j, 0)] else [(1, q, 0)]) ++ legTok q j ss ++ [(3, 0, 0)]

/-- The encoding identity of the encoded state of the palette entry `k` (slot `e`, encoding at `j`). -/
def encId (q j e k : ℕ) : List MTok × List MTok :=
  ([(0, e, 0)], legTok q j (palSorts k) ++ [(0, k, 0)] ++ [(2, 0, 0)])

/-- The identity (I1): `κ⁻¹ ⊗ (J^† J) = 1` (`J` at `j`, `κ⁻¹` at `j + 1`). -/
def jIsoId (q j : ℕ) : List MTok × List MTok :=
  ([(0, j + 1, 0), (0, j, 0), (4, 0, 0), (0, j, 0), (2, 0, 0), (3, 0, 0)], [(1, q, 0)])

/-- The projection identity: the projection at `j + 2` is `κ⁻¹ ⊗ (J J^†)`. -/
def projId (j : ℕ) : List MTok × List MTok :=
  ([(0, j + 2, 0)], [(0, j + 1, 0), (0, j, 0), (0, j, 0), (4, 0, 0), (2, 0, 0), (3, 0, 0)])

/-- **The tokens of the nested coordinate cup** of `n` letters of size `q` from the cup at slot `k`: `cup_0 = 1`,
`cup_{n+1} = (1_q ⊗ cup_n ⊗ 1_q) cup`. -/
def nestTok (q k : ℕ) : ℕ → List MTok
  | 0 => [(1, 1, 0)]
  | n + 1 => [(1, q, 0)] ++ nestTok q k n ++ [(3, 0, 0), (1, q, 0), (3, 0, 0), (0, k, 0), (2, 0, 0)]

/-- **The left side of the row of the self-pairing of `X`** (for Theorem 43.4): the adjoint of the encoded cup of `X`
(`encSlot 14`) bent by the nested coordinate cup of the four letters `A` (the cup at slot `k`),
`(1 ⊗ w^†) cup_4`. -/
def capXLhsAt (c : SheetCode) (k : ℕ) : List MTok :=
  [(1, qOfAt pf c ^ 4, 0), (0, encSlotAt pf c 14, 0), (4, 0, 0), (3, 0, 0)] ++ nestTok (qOfAt pf c) k 4 ++ [(2, 0, 0)]

/-- `capXLhsAt` at the period of the procedure. -/
abbrev capXLhs := @capXLhsAt codePeriod

/-- A term `B u` uses an image from the word of its leaf to the word with codes `W`. -/
def typedTerm (lay : RowsLayout) (W : List ℕ) (t : ℕ × ℕ) : Bool :=
  lay.2.1.any fun y => decide (y.1 = t.2) &&
    lay.2.2.2.2.1.any fun g => decide (g.2.1 = t.1) && decide (g.2.2.1 = y.2.2) && decide (g.2.2.2 = W)

/-- The rows with a given left side have typed terms for the word with codes `W`. -/
def rowsTyped (lay : RowsLayout) (lhs : List MTok) (W : List ℕ) : Bool :=
  lay.2.2.2.2.2.all fun r => !decide (r.1 = lhs) || r.2.all (typedTerm lay W)

/-- An image with a given slot between the words with codes `U` and `W`. -/
def hasImg (lay : RowsLayout) (k : ℕ) (U W : List ℕ) : Bool :=
  lay.2.2.2.2.1.any fun g => decide (g.2.1 = k) && decide (g.2.2.1 = U) && decide (g.2.2.2 = W)

/-- **The words of a layout are words of the carrier.** -/
def ordTypedAt (c : SheetCode) (s : Shape) (lay : RowsLayout) : Bool :=
  decide (0 < codeA lay) && decide (codeA lay ≤ s.dims.length) &&
  decide (lay.2.2.1 = [codeA lay, codeA lay]) &&
  lay.2.1.all (fun y => y.2.2.all (fun d => decide (d = codeA lay)) && decide (leafOf lay y.1 = y)) &&
  lay.2.2.2.2.1.all (fun g => s.catGens.any fun e => decide (e.2.2 = g.1) && decide (olc e.1 = olc g.2.2.1) &&
    decide (olc e.2.1 = olc g.2.2.2)) &&
  decide (lay.1.2.2.1.length = 1) && lay.1.2.2.1.all (fun y => decide (y.2 = (qOfAt pf c, qOfAt pf c))) &&
  hasImg lay (cupA lay).1 [] [codeA lay, codeA lay] &&
  hasImg lay (pSlotAt pf c) [codeA lay, codeA lay] [codeA lay, codeA lay] &&
  (hasRow lay (capXLhsAt pf c (cupA lay).1) &&
    rowsTyped lay (capXLhsAt pf c (cupA lay).1) [codeA lay, codeA lay, codeA lay, codeA lay]) &&
  rowsTyped lay [(1, 1, 0)] [] &&
  (List.range (2 * (ordLAt pf c + 8))).all (fun k => hasRow lay [(0, encSlotAt pf c k, 0)] &&
    rowsTyped lay [(0, encSlotAt pf c k, 0)] (palCodes lay k)) &&
  lay.leafSlots.all (fun b => lay.leafSlots.all fun d =>
    rowsTyped lay (joinLhs b d) ((leafOf lay b).2.2 ++ (leafOf lay d).2.2)) &&
  lay.leafSlots.all (fun d =>
    rowsTyped lay (bendLhs (cupA lay).2.1 (cupA lay).2.2 (cupA lay).1 d)
      ([codeA lay] ++ (leafOf lay d).2.2 ++ [codeA lay])) &&
  hasRow lay [(1, 1, 0)]

/-- `ordTypedAt` at the period of the procedure. -/
abbrev ordTyped := @ordTypedAt codePeriod

/-- **The identities of the decoding of the ordinary branch.** -/
def ordIdsAt (c : SheetCode) (s : Shape) (lay : RowsLayout) : Ids :=
  [luId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1, ruId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1] ++
  [luId s.view lay.1.2.2.2.1 lay.1.1 (codeA lay) (jOf lay.1.2.2.2.2 (codeA lay)),
    ruId s.view lay.1.2.2.2.1 lay.1.1 (codeA lay) (jOf lay.1.2.2.2.2 (codeA lay)),
    sizeId (jOf lay.1.2.2.2.2 (codeA lay)) (s.cdim (codeA lay)) (qOfAt pf c),
    ([(0, (cupA lay).1, 0)], [(0, 12, 0)])] ++
  [sizeId lay.1.1 s.kdim 1] ++
  (List.range s.kdim).map (fun i => sizeId (lay.1.2.2.2.1.getD i 0) s.kdim 1) ++
  actIds s 0 ++ actIds s (codeA lay) ++
  lay.2.1.map (fun y => colId y.1 1) ++
  [sizeId (jSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c), sizeId (kSlotAt pf c) 1 1, sizeId (pSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c * qOfAt pf c),
    jIsoId (qOfAt pf c) (jSlotAt pf c), projId (jSlotAt pf c)] ++
  (List.range (2 * (ordLAt pf c + 8))).flatMap (fun k =>
    [sizeId (encSlotAt pf c k) (qOfAt pf c ^ (encCodes 0 (palSorts k)).length) 1, encId (qOfAt pf c) (jSlotAt pf c) (encSlotAt pf c k) k])

/-- `ordIdsAt` at the period of the procedure. -/
abbrev ordIds := @ordIdsAt codePeriod

/-- **The further identities of the ordinary branch**: the identities of the decoding at a typed
layout, the false identity `1 = 0` otherwise. -/
def ordMoreAt (c : SheetCode) (s : Shape) (lay : RowsLayout) : Ids :=
  if (ordTypedAt pf) c s lay then ordIdsAt pf c s lay else [([(1, 1, 0)], zero1)]

/-- `ordMoreAt` at the period of the procedure. -/
abbrev ordMore := @ordMoreAt codePeriod

end SymPlGH.Decision.Compile.Bal.OrdPal
