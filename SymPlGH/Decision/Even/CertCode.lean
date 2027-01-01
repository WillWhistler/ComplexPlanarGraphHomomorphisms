module

public import SymPlGH.Decision.Compile.Bal.PosSearch
public import SymPlGH.Decision.Even.ExtraEntry
public import SymPlGH.Decision.Arithmetic.SortedDigits

/-!
# The even certificate: layout and the identities of the interval calculation

Theorem 42.2 (the bounded lists of Section 42 are used in a single existential real sentence, disjoining the
shapes; for the interval step one takes at each type a list of vectors of length its dimension, allowing zero
padding, imposes that all rule values on tuples from the lists belong to the receiving span, using unknown
coefficients, including for nullary rules, and requires the zero tests on those lists, using all pairs for the
last contraction).

An even certificate is a shape of the word problem (Lemma 43.2) whose remainders are the names
(the first `nN`) and the old letters, with the reference `ℂ`, no symmetric letters and only the identity
maps `b`; its layout (`EvenLayout`, read from the header of the shape) names the physical leg kinds by
their dimensions, the mark kind, the pieces (parent leg, slots in cyclic order, slot of the transposed
tensor), the replica size `q` and the period `N` of the grades. The tests read the mixed replica of
Lemma 41.2 with four digits and digit exponents `(1,1,1,3)` (`sortedLam`; `3 ∤ N` at the dyadic period),
numbered with the first digit least significant: the head tuple `(x, x, x, y)` has the flat index
`x (1 + q + q²) + y q³` (`headIdx`), and the tail tuple `(y, y, y, x)` is the head tuple at the exchanged pair
(`tailIdx`), the distinguished digit last in both.

The interval calculation of Section 42 is not part of the shape: its lists, coefficients, unit columns and
identities are computed from the layout (`evenAug`). The reached types (`keys`) are coded as
`(tag, kind, slots, name, name)`: tag `0` a subtree with a physical parent leg, `1` a fill whose slots
are a suffix of the slots of a piece, `2`, `3` the marked versions. Every type gets a list of unknown
vectors of length its dimension (stored transposed), every rule value on list tuples one identity with
fresh unknown coefficients (`closureIds`), and every test vector one identity per pair of colour pairs
(`testIds`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-- **The layout of an even certificate**: `(nN, kind dimensions, mark kind, pieces (parent code,
slot codes, tensor slot), q, N)`. Parent code `0` is a root corner and `k + 1` the kind `k`; slot code
`2k` is the kind `k` and `2o + 1` the old letter (remainder) `o`. `N` is the period of the grades. -/
abbrev EvenLayout := ℕ × List ℕ × ℕ × List (ℕ × List ℕ × ℕ) × ℕ × ℕ

namespace EvenLayout

variable (lay : EvenLayout)

/-- The first number of the layout. -/
def nN : ℕ := lay.1
/-- The kind list of the layout. -/
def kinds : List ℕ := lay.2.1
/-- The mark of the layout. -/
def mk : ℕ := lay.2.2.1
/-- The pieces of the layout. -/
def pieces : List (ℕ × List ℕ × ℕ) := lay.2.2.2.1
/-- The number `q` of the layout. -/
def q : ℕ := lay.2.2.2.2.1
/-- The number `N` of the layout. -/
def N : ℕ := lay.2.2.2.2.2

/-- The dimension of a kind. -/
def kd (k : ℕ) : ℕ := lay.kinds.getD k 0
/-- The dimension of the mark leg. -/
def P : ℕ := lay.kd lay.mk
/-- The fills reached by the rules: the empty fill and the suffixes of the slots of the pieces. -/
def fills : List (List ℕ) := [] :: lay.pieces.flatMap fun p => p.2.1.tails

end EvenLayout

variable (s : Shape) (lay : EvenLayout)

/-- The dimension of a name code (`0` is `R₀`). -/
def dimC (c : ℕ) : ℕ := if c = 0 then 1 else s.dim (c - 1)

/-- The dimension of a slot code. -/
def slotSz (c : ℕ) : ℕ := if c % 2 = 0 then lay.kd (c / 2) else s.dim (c / 2)

/-- The dimension of the colours of a list of slot codes. -/
def sigSz (l : List ℕ) : ℕ := (l.map (slotSz s lay)).prod

/-- The dimension of a parent code. -/
def parSz (p : ℕ) : ℕ := if p = 0 then 1 else lay.kd (p - 1)

/-- The name codes. -/
def names : List ℕ := List.range (s.nrem + 1)

/-- A coded type: `(tag, kind, slots, name, name)`. -/
abbrev Key := ℕ × ℕ × List ℕ × ℕ × ℕ

/-- **The reached types.** -/
def keys : List Key :=
  ((List.range lay.kinds.length).flatMap fun k => (names s).map fun i => ((0, k, [], i, 0) : Key)) ++
  (lay.fills.flatMap fun l => (names s).map fun i => ((1, 0, l, i, 0) : Key)) ++
  ((List.range lay.kinds.length).flatMap fun k => (names s).flatMap fun i => (names s).map fun j =>
    ((2, k, [], i, j) : Key)) ++
  (lay.fills.flatMap fun l => (names s).flatMap fun i => (names s).map fun j => ((3, 0, l, i, j) : Key))

/-- The rows of the stored vectors of a type (the name side). -/
def rowsK (t : Key) : ℕ := if t.1 < 2 then dimC s t.2.2.2.1 else
  dimC s t.2.2.2.1 * (lay.P * dimC s t.2.2.2.2)

/-- The columns of the stored vectors of a type (the parent or slot side). -/
def colsK (t : Key) : ℕ := if t.1 % 2 = 0 then lay.kd t.2.1 else sigSz s lay t.2.2.1

/-- The dimension of a type: the length of its list. -/
def nOf (t : Key) : ℕ := rowsK s lay t * colsK s lay t

/-- The width of the slot blocks. -/
def wid : ℕ := ((keys s lay).map (nOf s lay)).foldr max 0

/-- The first slot of the lists. -/
def base : ℕ := s.mats.length

/-- The slot of the vector `m` of the list of a type. -/
def listSlot (t : Key) (m : ℕ) : ℕ := base s + (keys s lay).idxOf t * wid s lay + m

/-- The slots of the list of a type. -/
def listSlots (t : Key) : List ℕ := (List.range (nOf s lay t)).map (listSlot s lay t)

/-- The matrices of the lists. -/
def listMats : List (ℕ × ℕ × Option (List (List NumC))) :=
  (keys s lay).flatMap fun t => List.replicate (wid s lay) (rowsK s lay t, colsK s lay t, none)

/-! ### Decompositions -/

/-- The token lists of the rows of the decomposition of `R_i R_j`, with the codes of their names. -/
def decToks (ci cj : ℕ) : List (ℕ × List MTok) :=
  if ci = 0 then
    (if cj = 0 then [(0, [(1, 1, 0)])] else (s.eblk 0 (cj - 1)).map fun y => (y.1, [(0, y.2.2, 0)]))
  else if cj = 0 then (s.eblk 0 (ci - 1)).map fun x => (x.1, [(0, x.2.2, 0)])
  else (s.eblk 0 (ci - 1)).flatMap fun x => (s.eblk x.1 (cj - 1)).map fun y =>
    (y.1, [(0, y.2.2, 0), (0, x.2.2, 0), (1, dimC s cj, 0), (3, 0, 0), (2, 0, 0)])

/-- The token lists of the rows of the decomposition of the old letter `o`. -/
def odecToks (o : ℕ) : List (ℕ × List MTok) := (s.eblk 0 o).map fun x => (x.1, [(0, x.2.2, 0)])

/-! ### The closure identities -/

/-- `a ++ b ++ [op]`. -/
def bin (a b : List MTok) (op : ℕ) : List MTok := a ++ b ++ [(op, 0, 0)]

/-- The tokens of a list slot. -/
def slotTok (k : ℕ) : List MTok := [(0, k, 0)]

/-- The tensor slot of a piece. -/
def pslot (p : ℕ × List ℕ × ℕ) : ℕ := p.2.2

/-- The unit rule. -/
def idsUnit : List (List MTok × Key) := [([(1, 1, 0)], (1, 0, [], 0, 0))]

/-- Contraction with a piece tensor, unmarked and marked. -/
def idsNode : List (List MTok × Key) :=
  lay.pieces.flatMap fun p => if p.1 = 0 then [] else (names s).flatMap fun i =>
    ((listSlots s lay (1, 0, p.2.1, i, 0)).map fun v => (bin (slotTok v) (slotTok (pslot p)) 2,
      ((0, p.1 - 1, [], i, 0) : Key))) ++
    (names s).flatMap fun j => (listSlots s lay (3, 0, p.2.1, i, j)).map fun v =>
      (bin (slotTok v) (slotTok (pslot p)) 2, ((2, p.1 - 1, [], i, j) : Key))

/-- The rules of a fill with an old letter `o` first and rest `l`. -/
def idsOld (o : ℕ) (l : List ℕ) : List (List MTok × Key) :=
  (List.range (odecToks s o).length).flatMap fun b =>
    let nb := ((odecToks s o).getD b (0, [])).1
    let B := ((odecToks s o).getD b (0, [])).2
    ((names s).flatMap fun j => (List.range (decToks s nb j).length).flatMap fun e =>
      let ne := ((decToks s nb j).getD e (0, [])).1
      let Dt := ((decToks s nb j).getD e (0, [])).2
      (listSlots s lay (1, 0, l, j, 0)).map fun v =>
        (bin Dt (bin B (slotTok v) 3) 2, ((1, 0, (2 * o + 1) :: l, ne, 0) : Key))) ++
    ((names s).flatMap fun i => (names s).flatMap fun j =>
      (List.range (decToks s nb i).length).flatMap fun e =>
      let ne := ((decToks s nb i).getD e (0, [])).1
      let Dt := ((decToks s nb i).getD e (0, [])).2
      (listSlots s lay (3, 0, l, i, j)).map fun v =>
        (bin (bin Dt [(1, lay.P * dimC s j, 0)] 3) (bin B (slotTok v) 3) 2,
          ((3, 0, (2 * o + 1) :: l, ne, j) : Key)))

/-- The rules of a fill with a child of kind `k` first and rest `l`. -/
def idsChild (k : ℕ) (l : List ℕ) : List (List MTok × Key) :=
  ((names s).flatMap fun i => (names s).flatMap fun j => (List.range (decToks s i j).length).flatMap fun e =>
    let ne := ((decToks s i j).getD e (0, [])).1
    let Dt := ((decToks s i j).getD e (0, [])).2
    (listSlots s lay (0, k, [], i, 0)).flatMap fun v => (listSlots s lay (1, 0, l, j, 0)).map fun w =>
      (bin Dt (bin (slotTok v) (slotTok w) 3) 2, ((1, 0, (2 * k) :: l, ne, 0) : Key))) ++
  ((names s).flatMap fun i => (names s).flatMap fun i' => (names s).flatMap fun j =>
    (List.range (decToks s i i').length).flatMap fun e =>
    let ne := ((decToks s i i').getD e (0, [])).1
    let Dt := ((decToks s i i').getD e (0, [])).2
    (listSlots s lay (0, k, [], i, 0)).flatMap fun v => (listSlots s lay (3, 0, l, i', j)).map fun w =>
      (bin (bin Dt [(1, lay.P * dimC s j, 0)] 3) (bin (slotTok v) (slotTok w) 3) 2,
        ((3, 0, (2 * k) :: l, ne, j) : Key))) ++
  ((names s).flatMap fun i => (names s).flatMap fun j => (names s).flatMap fun j' =>
    (List.range (decToks s j j').length).flatMap fun e =>
    let ne := ((decToks s j j').getD e (0, [])).1
    let Dt := ((decToks s j j').getD e (0, [])).2
    (listSlots s lay (2, k, [], i, j)).flatMap fun v => (listSlots s lay (1, 0, l, j', 0)).map fun w =>
      (bin (bin [(1, dimC s i * lay.P, 0)] Dt 3) (bin (slotTok v) (slotTok w) 3) 2,
        ((3, 0, (2 * k) :: l, i, ne) : Key))) ++
  (if k = lay.mk then (names s).flatMap fun j => (listSlots s lay (1, 0, l, j, 0)).map fun v =>
    (bin [(1, lay.P, 0)] (slotTok v) 3, ((3, 0, (2 * k) :: l, 0, j) : Key)) else [])

/-- The rules of a fill. -/
def idsFill : List ℕ → List (List MTok × Key)
  | [] => []
  | c :: l => if c % 2 = 0 then idsChild s lay (c / 2) l else idsOld s lay (c / 2) l

/-- **The rule values on list tuples** with their output types. -/
def preIds : List (List MTok × Key) :=
  idsUnit ++ idsNode s lay ++ lay.fills.flatMap (idsFill s lay)

/-- The rule values at types of positive dimension. -/
def posIds : List (List MTok × Key) := (preIds s lay).filter fun x => 0 < nOf s lay x.2

/-- The first slot of the coefficients. -/
def base2 : ℕ := base s + (keys s lay).length * wid s lay

/-- The coefficient `m` of the identity `z`. -/
def coefSlot (z m : ℕ) : ℕ := base2 s lay + z * wid s lay + m

/-- The sum of the tokens of a list of terms. -/
def sumToks : List (List MTok) → List MTok
  | [] => []
  | [t] => t
  | t :: u :: l => bin t (sumToks (u :: l)) 5

/-- The span of the list of a type with the coefficients of the identity `z`. -/
def spanToks (z : ℕ) (t : Key) : List MTok :=
  sumToks ((List.range (nOf s lay t)).map fun m => bin (slotTok (coefSlot s lay z m)) (slotTok (listSlot s lay t m)) 3)

/-- **The closure identities** (for Theorem 42.1). -/
def closureIds : List (List MTok × List MTok) :=
  ((posIds s lay).zipIdx).map fun x => (x.1.1, spanToks s lay x.2 x.1.2)

/-- The coefficient matrices. -/
def coefMats : List (ℕ × ℕ × Option (List (List NumC))) :=
  List.replicate ((posIds s lay).length * wid s lay) (1, 1, none)

/-! ### The tests -/

/-- The flat index of a replica tuple whose `i`-th colour is `f i` (the first digit least significant). -/
def tupIdx (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map fun i => f i * q ^ i).sum

/-- The head tuple `(x, x, x, y)` as a flat index: `x` on the first three digits, `y` on the distinguished one. -/
def headIdx (q x y : ℕ) : ℕ := tupIdx q (fun i => if i < 3 then x else y) 4

/-- The tail tuple `(y, y, y, x)` as a flat index: the head tuple at the exchanged pair (Theorem 41.3: the
distinguished embedding is last in **both** terms). -/
def tailIdx (q x y : ℕ) : ℕ := headIdx q y x

/-- The first slot of the unit columns. -/
def base3 : ℕ := base2 s lay + (posIds s lay).length * wid s lay

/-- The unit column `e_a` of length `P`. -/
def unitP (a : ℕ) : ℕ := base3 s lay + a

/-- The unit column `e_a` of length `P²`. -/
def unitPP (a : ℕ) : ℕ := base3 s lay + lay.P + a

/-- The literal entries of a unit column. -/
def unitLit (n a : ℕ) : List (List NumC) :=
  (List.range n).map fun i => [if i = a then (CP.int 1, CP.int 1) else (CP.int 0, CP.int 1)]

/-- The unit columns. -/
def unitMats : List (ℕ × ℕ × Option (List (List NumC))) :=
  ((List.range lay.P).map fun a => (lay.P, 1, some (unitLit lay.P a))) ++
  ((List.range (lay.P * lay.P)).map fun a => (lay.P * lay.P, 1, some (unitLit (lay.P * lay.P) a)))

/-- The colour quadruples of the pair tests. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range lay.q).flatMap fun a => (List.range lay.q).flatMap fun b => (List.range lay.q).flatMap fun c =>
    (List.range lay.q).map fun e => (a, b, c, e)

/-- **The test identities** (for Theorem 42.1). -/
def testIds : List (List MTok × List MTok) :=
  ((listSlots s lay (2, lay.mk, [], 0, 0)).flatMap fun S => (quads lay).map fun x =>
    (entryToks (unitP s lay (headIdx lay.q x.2.1 x.2.2.2)) S (unitP s lay (headIdx lay.q x.1 x.2.2.1)),
     entryToks (unitP s lay (tailIdx lay.q x.2.1 x.2.2.2)) S (unitP s lay (tailIdx lay.q x.1 x.2.2.1)))) ++
  ((names s).flatMap fun i => (names s).flatMap fun j => (List.range (decToks s i j).length).flatMap fun e =>
    if ((decToks s i j).getD e (0, [])).1 = 0 then
      let Dt := ((decToks s i j).getD e (0, [])).2
      (listSlots s lay (0, lay.mk, [], i, 0)).flatMap fun X => (listSlots s lay (0, lay.mk, [], j, 0)).flatMap
        fun Y => (quads lay).map fun x =>
          (bin (bin Dt (bin (slotTok X) (slotTok Y) 3) 2)
              (slotTok (unitPP s lay (headIdx lay.q x.1 x.2.2.1 * lay.P + headIdx lay.q x.2.1 x.2.2.2))) 2,
           bin (bin Dt (bin (slotTok X) (slotTok Y) 3) 2)
              (slotTok (unitPP s lay (tailIdx lay.q x.1 x.2.2.1 * lay.P + tailIdx lay.q x.2.1 x.2.2.2))) 2)
    else [])

/-- A shape with replaced matrices and further identities. -/
def withME (mats : List (ℕ × ℕ × Option (List (List NumC)))) (ex : List (List MTok × List MTok)) :
    Shape :=
  (s.1, s.2.1, mats, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, ex, s.2.2.2.2.2.2.2.2.2.2.2)

/-- **The augmented shape** of an even certificate: the interval calculation of Section 42 adjoined as
unknown lists, coefficients, literal unit columns, closure identities and test identities. -/
def evenAug : Shape :=
  withME s (s.mats ++ listMats s lay ++ coefMats s lay ++ unitMats lay)
    (s.extra ++ closureIds s lay ++ testIds s lay)

end SymPlGH.Decision.Even.Cert
