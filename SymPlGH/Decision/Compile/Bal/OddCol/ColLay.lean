module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatTab
public import SymPlGH.Decision.Compile.Bal.Graded.ColShape
public import SymPlGH.Decision.Compile.Bal.OddPal.ColsMore
public import SymPlGH.Decision.Compile.Bal.EncUnitor

/-!
# The layout of the column part of a certificate of the odd branch

Section 43 with Theorem 44.2 and Section 44, completeness direction. From a column
table in a flat reading (`FlatTab`), the column part of a certificate of the sorted odd branch with bridges:

* the declared slots of the branch (`oddDecl`): the palette (`oddPalSlots`, its literal states at `ζ`) and the
  encodings of the sorts after it (`oddIotaSlots`);
* the appended slots (`colTl`): the basis columns, `η̂`, the encodings of the carriers, the decoding slot, the images
  of the carrier cups, the columns and the coefficients of the rows (`M` for every row, `coefSlotsC`);
* the layout (`colLay`): the carriers `V`, `Vᵛ` as the literal letters (`litLC`), the carrier cups (`cupsC`), the
  columns (`layColsC`), the tested word `V^{2h}`, the images of the cups and the rows (`colRows`): the empty row, the
  join row of every ordered pair of columns, the bend row of every column at the cup of each carrier and the leaf row
  of every leaf of `oddLeafD`, with their left sides computed at a shape (`rowLhs`) and their terms (coefficient slot,
  column slot);
* the further identities (`colEx`): the identities of the column form (`colIds`), those of the branch (`oddMore`),
  the size identities of the layout (`blkSz`) and the column identity of the decoding slot.

The left sides and the identities read only the letters, the symmetric letters, the reference and the action slots
of a shape (`SameFrame`, `colEx_frame`): computed at the skeleton with the outer letters, they are those of the
column shape of every completion.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Branch SymPlGH.Decision.Run

universe u v

/-! ### The declared slots -/

section Decl

variable (cc : CycCode) [NeZero cc.2.2.1]

/-- The sort of a literal index (`sortIdx` read backwards): the charge on the left shore below `h`, on the right
shore from `h` on. -/
def sortOfIdx (i : ℕ) : OddSort (2 ^ (cc.1 + 1)) :=
  if i < 2 ^ (cc.1 + 1) then (false, (i : ZMod (2 ^ (cc.1 + 1))))
  else (true, ((i - 2 ^ (cc.1 + 1) : ℕ) : ZMod (2 ^ (cc.1 + 1))))

/-- **The declared slots of the palette**: its literal states at `ζ`. -/
def oddPalSlots : List DSlot :=
  (oddPal cc).zipIdx.map fun p => (p.1.1, p.1.2.1, some p.1.2.2, palStateD cc p.2)

/-- **The encoding slots of the sorts** (`iotaSlot`): the encoding of the sort of index `i` in `V^k`. -/
def oddIotaSlots (iota : OddSort (2 ^ (cc.1 + 1)) → FM) : List DSlot :=
  (List.range (2 * 2 ^ (cc.1 + 1))).map fun i =>
    (litQ cc ^ sortKi (2 ^ (cc.1 + 1)) i, litQ cc, none, iota (sortOfIdx cc i))

/-- **The declared slots of the odd branch**: the palette, then the encodings of the sorts. -/
def oddDecl (iota : OddSort (2 ^ (cc.1 + 1)) → FM) : List DSlot := oddPalSlots cc ++ oddIotaSlots cc iota

/-- The carrier cups of the layout (`oddCupsOK`): `V_{L,1}` on `V Vᵛ` and `V_{L,-1}` on `Vᵛ V`. -/
def cupsC : List (ℕ × ℕ × ℕ) := [(1, 0, 1), (2 ^ (cc.1 + 1) - 1, 1, 0)]

/-- The cup of a carrier: slot, carrier, dual carrier. -/
def cupOf (y : Bool) : ℕ × ℕ × ℕ := if y then (2 ^ (cc.1 + 1) - 1, 1, 0) else (1, 0, 1)

/-- **The leaf row of a position** of `oddLeafD`: the encoded palette states, then their bent adjoints, then the bent
identities of the sorts. -/
def leafRowOf (l : ℕ) : OddLeafRow cc :=
  if h1 : l < (oddGens cc).length then .inl ⟨l, h1⟩
  else if h2 : l - (oddGens cc).length < (oddGens cc).length then .inr (.inl ⟨l - (oddGens cc).length, h2⟩)
  else .inr (.inr (sortOfIdx cc (l - 2 * (oddGens cc).length)))

end Decl

/-- The literal letters of the layout: the carriers `V`, `Vᵛ` on the words of their codes, with their encoding
slots. -/
def litLC (cL : Bool → ℕ) (N k : ℕ) : List (List ℕ × ℕ) := [([cL false], N + k + 1), ([cL true], N + k + 2)]

/-- The columns of the layout: their slots and the codes of their words. -/
def layColsC (N k : ℕ) (cols : List (List ℕ × FM)) : List (ℕ × List ℕ) :=
  cols.zipIdx.map fun p => (N + k + 6 + p.2, p.1.1)

/-- The rows of the column form: the empty row, the join rows, the bend rows and the leaf rows. -/
abbrev RowD : Type := Unit ⊕ (ℕ × ℕ) ⊕ (Bool × ℕ) ⊕ ℕ

/-- **The rows of the column form** with `nc` columns and `nL` leaves, in order. -/
def rowDs (nc nL : ℕ) : List RowD :=
  [Sum.inl ()] ++ ((List.range nc).flatMap fun a => (List.range nc).map fun b => Sum.inr (Sum.inl (a, b))) ++
    ([false, true].flatMap fun y => (List.range nc).map fun a => Sum.inr (Sum.inr (Sum.inl (y, a)))) ++
    (List.range nL).map fun l => Sum.inr (Sum.inr (Sum.inr l))

/-- **The left side and the codes of a row** at a shape (`emptyLhsC`, `joinLhsC`, `bendLhsC`, `leafLhsC`). -/
def rowLhs (s : Shape) (N k : ℕ) (cc : CycCode) (cL : Bool → ℕ) (cols : List (List ℕ × FM)) :
    RowD → List MTok × List ℕ
  | .inl _ => (emptyLhsC (N + k), [])
  | .inr (.inl ab) => (joinLhsC s (basIdx N k) ((layColsC N k cols).getD ab.1 (0, []))
      ((layColsC N k cols).getD ab.2 (0, [])),
      ((layColsC N k cols).getD ab.1 (0, [])).2 ++ ((layColsC N k cols).getD ab.2 (0, [])).2)
  | .inr (.inr (.inl ya)) => (bendLhsC s (basIdx N k) (litLC cL N k) (cupOf cc ya.1)
      ((layColsC N k cols).getD ya.2 (0, [])),
      sortW (litLC cL N k) (cupOf cc ya.1).2.1 ++
        (((layColsC N k cols).getD ya.2 (0, [])).2 ++ sortW (litLC cL N k) (cupOf cc ya.1).2.2))
  | .inr (.inr (.inr l)) => (leafLhsC s (litLC cL N k) (N + k) ((oddLeafD cc).getD l ([], [])).1
      ((oddLeafD cc).getD l ([], [])).2, litCodes (litLC cL N k) ((oddLeafD cc).getD l ([], [])).2)

/-- **The codes of the word of a row.** -/
def rowCodes (cc : CycCode) [NeZero cc.2.2.1] (cL : Bool → ℕ) (cols : List (List ℕ × FM)) : RowD → List ℕ
  | .inl _ => []
  | .inr (.inl ab) => (cols.getD ab.1 ([], 0)).1 ++ (cols.getD ab.2 ([], 0)).1
  | .inr (.inr (.inl ya)) => cL ya.1 :: ((cols.getD ya.2 ([], 0)).1 ++ [cL (!ya.1)])
  | .inr (.inr (.inr l)) => (leafWordD cc (some (leafRowOf cc l))).map cL

/-! ### The slots and the layout of a table -/

section Layout

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota)

/-- **The terms of a row** (coefficient, column). -/
def FlatTab.rowT : RowD → ℕ → FM × ℕ
  | .inl _ => T.emptyT
  | .inr (.inl ab) => T.joinT ab.1 ab.2
  | .inr (.inr (.inl ya)) => T.bendT ya.1 ya.2
  | .inr (.inr (.inr l)) => T.leafT (leafRowOf cc l)

/-- The rows of the table. -/
abbrev FlatTab.rows : List RowD := rowDs T.cols.length (oddLeafD cc).length

/-- The first coefficient slot after `N` slots and `k` basis columns. -/
abbrev FlatTab.cBase (N k : ℕ) : ℕ := N + k + 6 + T.cols.length

/-- **The rows of the layout** at a shape: the left side, the codes and the terms (coefficient slot, column slot). -/
def colRows (s : Shape) (N k : ℕ) : List ColRow :=
  T.rows.zipIdx.map fun p =>
    ((rowLhs s N k cc cL T.cols p.1).1, (rowLhs s N k cc cL T.cols p.1).2,
      (List.range T.M).map fun j => (T.cBase N k + p.2 * T.M + j, N + k + 6 + (T.rowT p.1 j).2))

/-- **The layout of the column part** after `N` slots, with `k` basis columns, at a shape. -/
def colLay (s : Shape) (N k : ℕ) : ColsLayout :=
  ((N + k, N + k + 3, cupsC cc, (basIdx N k, litLC cL N k)), layColsC N k T.cols,
    List.replicate (2 * 2 ^ (cc.1 + 1)) 0,
    [(N + k + 4, 1, [], [0, 1]), (N + k + 5, 2 ^ (cc.1 + 1) - 1, [], [1, 0])], colRows T s N k)

/-- The slot of the encoding of a carrier. -/
def FlatTab.jSlot (b : Bool) : DSlot := (r.dim (cL b), litQ cc, none, T.enc b)

/-- The decoding slot of the tested word. -/
def FlatTab.decSlot : DSlot :=
  (litQ cc * litQ cc, szL r.dim (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false)), none, T.dec)

/-- The slot of the image of the cup of a carrier. -/
def FlatTab.imgSlot (b : Bool) : DSlot := (szL r.dim [cL b, cL (!b)], r.dim r.u, none, T.cup b)

/-- The slots of the columns. -/
def FlatTab.colSlots : List DSlot := T.cols.map fun a => (szL r.dim (olc a.1), 1, none, a.2)

/-- The slot of the coefficient of term `j` of a row. -/
def FlatTab.coefSlot (dd : RowD) (j : ℕ) : DSlot :=
  (szL r.dim (olc (rowCodes cc cL T.cols dd)), szL r.dim (olc (T.cols.getD (T.rowT dd j).2 ([], 0)).1), none,
    (T.rowT dd j).1)

/-- **The slots of the coefficients**: `M` for every row, in the order of the rows. -/
def FlatTab.coefSlots : List DSlot :=
  (List.range (T.rows.length * T.M)).map fun p => T.coefSlot (T.rows.getD (p / T.M) (Sum.inl ())) (p % T.M)

/-- The appended slots after the basis columns: `η̂` of the numbers `t`, the encodings of the carriers, the decoding
slot, the images of the cups, the columns and the coefficients. -/
def FlatTab.tlRest (k : ℕ) (t : ℕ → ℂ) : List DSlot :=
  [etaSlot k t, T.jSlot false, T.jSlot true, T.decSlot, T.imgSlot false, T.imgSlot true] ++ T.colSlots ++
    T.coefSlots

/-- **The appended slots of the column part**: the basis columns of a reference of dimension `k`, then the rest. -/
def FlatTab.colTl (k : ℕ) (t : ℕ → ℂ) : List DSlot := basisSlots k ++ T.tlRest k t

end Layout

/-- **The further identities of the column part** at a shape: the identities of the column form with the pull back
of the branch, the identities of the branch, the size identities of the layout and the column identity of the
decoding slot. -/
def colEx (cc : CycCode) (s : Shape) (lay : ColsLayout) : Ids :=
  colIds s lay (oddPull cc) ++ oddMore cc s lay ++ blkSz s lay ++
    [colId lay.1.2.1 (s.csz (s.gl' (s.canonG lay.toRows.2.2.1)))]

/-! ### The frame of a shape -/

/-- **Two shapes with the same frame**: the same letters, symmetric letters, reference and action slots. -/
structure SameFrame (s s' : Shape) : Prop where
  dims : s.dims = s'.dims
  nsym : s.nsym = s'.nsym
  kdim : s.kdim = s'.kdim
  actL : s.actL = s'.actL
  actR : s.actR = s'.actR

section Frame

/-- The projection token depends only on the frame part of the shape view. -/
theorem projTok_view {v v' : ShapeView} (h : v.2.2.2 = v'.2.2.2) (c d : ℕ) : projTok v c d = projTok v' c d := by
  unfold projTok vActR vActL
  rw [h]

/-- The left action token depends only on the frame part of the shape view. -/
theorem lactTok_view {v v' : ShapeView} (h : v.2.2.2 = v'.2.2.2) (bas : List ℕ) (c : ℕ) :
    RowsEnc.lactTok v bas c = RowsEnc.lactTok v' bas c := by
  unfold RowsEnc.lactTok vActL
  rw [h]

/-- The right action token depends only on the frame part of the shape view. -/
theorem ractTok_view {v v' : ShapeView} (h : v.2.2.2 = v'.2.2.2) (bas : List ℕ) (c : ℕ) :
    RowsEnc.ractTok v bas c = RowsEnc.ractTok v' bas c := by
  unfold RowsEnc.ractTok vActR
  rw [h]

/-- The left unitor identity depends only on the frame part of the shape view. -/
theorem luId_view {v v' : ShapeView} (h : v.2.2.2 = v'.2.2.2) (bas : List ℕ) (eta c j : ℕ) :
    RowsEnc.luId v bas eta c j = RowsEnc.luId v' bas eta c j := by
  unfold RowsEnc.luId
  rw [lactTok_view h, projTok_view h]

/-- The right unitor identity depends only on the frame part of the shape view. -/
theorem ruId_view {v v' : ShapeView} (h : v.2.2.2 = v'.2.2.2) (bas : List ℕ) (eta c j : ℕ) :
    RowsEnc.ruId v bas eta c j = RowsEnc.ruId v' bas eta c j := by
  unfold RowsEnc.ruId
  rw [ractTok_view h, projTok_view h]

variable {s s' : Shape} (h : SameFrame s s')
include h

/-- Shapes with the same frame have the same frame part of their views. -/
theorem SameFrame.view3 : s.view.2.2.2 = s'.view.2.2.2 := by
  show (s.kdim, s.actL, s.actR) = (s'.kdim, s'.actL, s'.actR)
  rw [h.kdim, h.actL, h.actR]

/-- Shapes with the same frame have the same letter dimensions. -/
theorem SameFrame.cdim (c : ℕ) : s.cdim c = s'.cdim c := by
  simp only [Shape.cdim, Shape.dim, h.dims, h.kdim]

/-- Shapes with the same frame have the same code dimensions. -/
theorem SameFrame.cdim_fun : s.cdim = s'.cdim := funext h.cdim

/-- Shapes with the same frame give code lists the same size. -/
theorem SameFrame.csz (l : List ℕ) : s.csz l = s'.csz l := by
  simp only [Shape.csz, h.cdim_fun]

/-- Shapes with the same frame have the same left action slots. -/
theorem SameFrame.actLIdx (c i : ℕ) : s.actLIdx c i = s'.actLIdx c i := by
  simp only [Shape.actLIdx, h.actL]

/-- Shapes with the same frame have the same right action slots. -/
theorem SameFrame.actRIdx (c i : ℕ) : s.actRIdx c i = s'.actRIdx c i := by
  simp only [Shape.actRIdx, h.actR]

/-- Shapes with the same frame have the same projection forms. -/
theorem SameFrame.tFP : ∀ l : List ℕ, tFP s l = tFP s' l
  | [] => rfl
  | [c] => by simp only [Bal.tFP, h.cdim]
  | c :: d :: l => by
    simp only [Bal.tFP, projTok_view h.view3, h.csz, h.cdim, SameFrame.tFP (d :: l)]

/-- Shapes with the same frame have the same left action forms. -/
theorem SameFrame.tLact (l : List ℕ) (i : ℕ) : tLact s l i = tLact s' l i := by
  rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩
  · rfl
  · simp only [Bal.tLact, h.actLIdx]
  · simp only [Bal.tLact, h.actLIdx, h.csz]

/-- Shapes with the same frame have the same right action forms. -/
theorem SameFrame.tRact : ∀ (l : List ℕ) (i : ℕ), tRact s l i = tRact s' l i
  | [], _ => rfl
  | [c], i => by simp only [Bal.tRact, h.actRIdx]
  | c :: d :: l, i => by simp only [Bal.tRact, h.cdim, SameFrame.tRact (d :: l) i]

/-- Shapes with the same frame have the same left unit forms. -/
theorem SameFrame.tLu (bas : List ℕ) (l : List ℕ) : tLu s bas l = tLu s' bas l := by
  simp only [Bal.tLu, h.kdim, h.tLact, h.tFP]

/-- Shapes with the same frame have the same right unit forms. -/
theorem SameFrame.tRu (bas : List ℕ) (l : List ℕ) : tRu s bas l = tRu s' bas l := by
  simp only [Bal.tRu, h.kdim, h.tRact, h.tFP]

/-- Shapes with the same frame have the same whiskering forms. -/
theorem SameFrame.tWl (lX lZ : List ℕ) (g : List MTok) : tWl s lX lZ g = tWl s' lX lZ g := by
  simp only [Bal.tWl, h.tFP]

/-- Shapes with the same frame have the same star forms. -/
theorem SameFrame.starTok (l l' : List ℕ) (a b : List MTok) : starTok s l l' a b = starTok s' l l' a b := by
  simp only [Cols.starTok, h.tFP]

/-- Shapes with the same frame have the same literal encodings. -/
theorem SameFrame.encLit (L : List (List ℕ × ℕ)) (eta : ℕ) (X : List ℕ) : encLit s L eta X = encLit s' L eta X := by
  unfold Cols.encLit
  have e : encLitStep s L = encLitStep s' L := by
    funext i st
    simp only [encLitStep, h.starTok]
  rw [e]

/-- Shapes with the same frame have the same join left-hand sides. -/
theorem SameFrame.joinLhsC (bas : List ℕ) (a b : ℕ × List ℕ) : joinLhsC s bas a b = joinLhsC s' bas a b := by
  simp only [Cols.joinLhsC, h.starTok, h.tLu, h.tRu]

/-- Shapes with the same frame have the same bend left-hand sides. -/
theorem SameFrame.bendLhsC (bas : List ℕ) (L : List (List ℕ × ℕ)) (cu : ℕ × ℕ × ℕ) (a : ℕ × List ℕ) :
    bendLhsC s bas L cu a = bendLhsC s' bas L cu a := by
  simp only [Cols.bendLhsC, h.starTok, h.tWl, h.tLu]

/-- Shapes with the same frame have the same leaf left-hand sides. -/
theorem SameFrame.leafLhsC (L : List (List ℕ × ℕ)) (eta : ℕ) (σ : List MTok) (X : List ℕ) :
    leafLhsC s L eta σ X = leafLhsC s' L eta σ X := by
  simp only [Cols.leafLhsC, h.encLit]

/-- Shapes with the same frame have the same row left-hand sides. -/
theorem SameFrame.rowLhs (N k : ℕ) (cc : CycCode) (cL : Bool → ℕ) (cols : List (List ℕ × FM)) (dd : RowD) :
    rowLhs s N k cc cL cols dd = rowLhs s' N k cc cL cols dd := by
  rcases dd with _ | ab | ya | l
  · rfl
  · simp only [OddCol.rowLhs, h.joinLhsC]
  · simp only [OddCol.rowLhs, h.bendLhsC]
  · simp only [OddCol.rowLhs, h.leafLhsC]

/-- Shapes with the same frame have the same column rows. -/
theorem SameFrame.colRows {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (N k : ℕ) :
    colRows T s N k = colRows T s' N k := by
  simp only [OddCol.colRows, h.rowLhs]

/-- Shapes with the same frame have the same column layout. -/
theorem SameFrame.colLay {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (N k : ℕ) :
    colLay T s N k = colLay T s' N k := by
  simp only [OddCol.colLay, h.colRows]

/-- Shapes with the same frame have the same fixing requirements. -/
theorem SameFrame.colFixReq (lay : ColsLayout) : colFixReq s lay = colFixReq s' lay := by
  simp only [Cols.colFixReq, h.tFP]

/-- Shapes with the same frame have the same unit projection identities. -/
theorem SameFrame.unitPIds (bas : List ℕ) (eta c : ℕ) : unitPIds s bas eta c = unitPIds s' bas eta c := by
  simp only [Cols.unitPIds, lactTok_view h.view3, ractTok_view h.view3, projTok_view h.view3, h.cdim]

/-- Shapes with the same frame have the same unit projection requirements. -/
theorem SameFrame.unitPReq (lay : ColsLayout) : unitPReq s lay = unitPReq s' lay := by
  unfold Cols.unitPReq
  rw [show Cols.unitPIds s lay.1.2.2.2.1 lay.1.1 = Cols.unitPIds s' lay.1.2.2.2.1 lay.1.1 from
    funext (h.unitPIds _ _)]

/-- Shapes with the same frame have the same sort identities. -/
theorem SameFrame.sortIds (bas : List ℕ) (eta : ℕ) (x : List ℕ × ℕ) : sortIds s bas eta x = sortIds s' bas eta x := by
  simp only [Cols.sortIds, h.tFP, h.starTok, h.tLu, h.tRu]

/-- Shapes with the same frame have the same sort requirements. -/
theorem SameFrame.sortReq (lay : ColsLayout) : sortReq s lay = sortReq s' lay := by
  unfold Cols.sortReq
  rw [show Cols.sortIds s lay.1.2.2.2.1 lay.1.1 = Cols.sortIds s' lay.1.2.2.2.1 lay.1.1 from
    funext (h.sortIds _ _)]

/-- Shapes with the same frame have the same intertwiner requirements. -/
theorem SameFrame.intwReqW (lay : ColsLayout) : intwReqW s lay = intwReqW s' lay := by
  unfold Cols.intwReqW
  rw [show Cols.intwIdsW s lay = Cols.intwIdsW s' lay from funext fun g => by simp only [Cols.intwIdsW, h.encLit]]

/-- Shapes with the same frame have the same decomposition requirements. -/
theorem SameFrame.decReqC (lay : ColsLayout) (pb : List MTok × ℕ) : decReqC s lay pb = decReqC s' lay pb := by
  simp only [Cols.decReqC, h.encLit]

/-- Shapes with the same frame have the same column identities. -/
theorem SameFrame.colIds (lay : ColsLayout) (pb : List MTok × ℕ) : colIds s lay pb = colIds s' lay pb := by
  simp only [Cols.colIds, h.intwReqW, h.decReqC, h.colFixReq, h.unitPReq, h.sortReq]

/-- Shapes with the same frame have the same further odd identities. -/
theorem SameFrame.oddMore (cc : CycCode) (lay : ColsLayout) : oddMore cc s lay = oddMore cc s' lay := by
  simp only [OddPal.oddMore, h.csz, luId_view h.view3, ruId_view h.view3, h.kdim]

/-- Shapes with the same frame have the same action identities. -/
theorem SameFrame.actIds (c : ℕ) : actIds s c = actIds s' c := by
  simp only [Bal.actIds, h.kdim, h.actLIdx, h.actRIdx, h.cdim]

/-- Shapes with the same frame have the same size requirements. -/
theorem SameFrame.sizeReq (lay : RowsLayout) : sizeReq s lay = sizeReq s' lay := by
  simp only [Bal.sizeReq, h.kdim, h.dims, show Bal.actIds s = Bal.actIds s' from funext h.actIds]

end Frame

/-- **The word codes of a right-nested word of valid codes** are the codes, with `[0]` for the empty list. -/
theorem gl'_canonG {s : Shape} {l : List ℕ} (h : ∀ c ∈ l, c ≠ 0 ∧ c ≤ s.dims.length) :
    s.gl' (s.canonG l) = olc l := by
  obtain ⟨ls, rfl⟩ := Cols.exists_letters l h
  rw [RowsCert.canonG_map]
  rcases ls with _ | ⟨x, ls⟩
  · rfl
  · have hne : x :: ls ≠ [] := List.cons_ne_nil _ _
    have ho : olc ((x :: ls).map RowsEnc.mcode) = (x :: ls).map RowsEnc.mcode := olc_of_ne (by simp)
    show wcode s.gc (canonL (x :: ls)) = _
    rw [wcode_canonL, ho]
    simp only [hne, ↓reduceIte]
    exact List.map_congr_left fun y _ => Prog.gc_eq s y

section FrameValid

variable {s s' : Shape} (h : SameFrame s s')
include h

/-- The size identities of a layout whose columns and tested word have valid codes depend only on the frame. -/
theorem SameFrame.blkSz {lay : ColsLayout} (hc : ∀ a ∈ lay.2.1, ∀ c ∈ a.2, c ≠ 0 ∧ c ≤ s.dims.length) :
    blkSz s lay = blkSz s' lay := by
  have hc' : ∀ a ∈ lay.2.1, ∀ c ∈ a.2, c ≠ 0 ∧ c ≤ s'.dims.length := fun a ha c hcc => by
    rw [← h.dims]; exact hc a ha c hcc
  unfold Cols.blkSz
  rw [h.sizeReq]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [gl'_canonG (hc a ha), gl'_canonG (hc' a ha), h.csz]

/-- **The further identities of the column part depend only on the frame**, at a layout whose columns and tested
word have valid codes. -/
theorem SameFrame.colEx (cc : CycCode) {lay : ColsLayout}
    (hc : ∀ a ∈ lay.2.1, ∀ c ∈ a.2, c ≠ 0 ∧ c ≤ s.dims.length)
    (hX : ∀ c ∈ lay.toRows.2.2.1, c ≠ 0 ∧ c ≤ s.dims.length) : colEx cc s lay = colEx cc s' lay := by
  have hX' : ∀ c ∈ lay.toRows.2.2.1, c ≠ 0 ∧ c ≤ s'.dims.length := fun c hcc => by
    rw [← h.dims]; exact hX c hcc
  unfold OddCol.colEx
  rw [h.colIds, h.oddMore, h.blkSz hc, gl'_canonG hX, gl'_canonG hX', h.csz]

end FrameValid

end SymPlGH.Decision.Compile.Bal.OddCol
