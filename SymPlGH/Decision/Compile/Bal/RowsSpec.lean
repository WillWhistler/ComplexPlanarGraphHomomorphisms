module

public import SymPlGH.Decision.Compile.Bal.PosSearch
public import SymPlGH.Decision.Bounded.Fill
public import SymPlGH.Algorithm.Language.Library

/-!
# Certificates in row form

Section 43 (the rows on the replica with the sole self-dual
carrier `A`, opened **after** the rows, with Lemmas 43.1 and 43.2 applied directly over the resulting
algebra and the spans tested as in Section 41), Section 44 (the same certificate form with the
opening before the rows) and Theorem 45.2.

A certificate in row form is a shape whose layout (`RowsLayout`, read by `Shape.layout` from the header)
names:

* the slot `η̂` of the unit of the reference, the decoding slot `ℓ` of the tested word, the coordinate cups
  of the carrier letters (slot, size, dual size), the literal basis columns `e_i` of the reference and the
  encoding slots `j_c` of the carrier letters;
* the leaves `u_a : 1 → T_a` of the row table (Section 43), the slots `r_a` of their encoded inputs
  and the letter codes of `T_a`;
* the letter codes of the tested word (`A A` on the ordinary branch);
* the coefficient slots `B_{U,a}` of the rows (the row tests);
* the images `(g, t, X, Y)`: a generator slot `g` of the whole category for the literal slot `t` between
  the words with letter codes `X`, `Y`;
* the row identities: a left side and the terms `(B, u)` of `Σ B u`.

The validity test (`rowsValid`) checks: the palette computed from the code comes first as literal constants;
the leaves and the basis columns are literal; a join row for every pair of leaves and a bend row for every cup
and leaf (Section 43; the leaf rows of the primitive states are branch data); the terms use coefficients and leaves; the
coefficients and the cups have images among the generators; and the further identities of the shape contain
the rows in the form `Σ B u`, the encoding clauses (`encReq`: (U) the unit acts as the identity on every
letter, (I) every image intertwines with its literal matrix through the encodings `J_w`, (T) the decoded
inputs `J_{T_a} u_a` and a left inverse of the encoding of the tested word) and the identities of the data.

The tests (`rowsTests`) are the row form of the tested spans of Section 43: for every leaf, the decoded values
`M_ℓ h M_{r_a}` of
the listed terms `h` of the tested space agree at the coordinate pairs computed from the code
(on the ordinary branch those of the mixed tests of Theorem 41.3, at the head tuples `(x, …, x, y)` and the
tail tuples `(y, …, y, x)`). The branch data (`RowsData`) are the palette, the pairs and further identities;
`ordOddData` is the ordinary branch.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.Compile

/-! ### The view of a shape -/

/-- Literal palette entries: rows, columns, entries. -/
abbrev Pal := List (ℕ × ℕ × List (List NumC))
/-- Further identities. -/
abbrev Ids := List (List MTok × List MTok)
/-- The parts of a shape the validity test reads: matrices, further identities, generators of the whole
category, dimension of the reference, indices of the left and right actions. -/
abbrev ShapeView :=
  List (ℕ × ℕ × Option (List (List NumC))) × Ids × List (List ℕ × List ℕ × ℕ) × ℕ × List (List ℕ) ×
    List (List ℕ)

/-- The view of a shape. -/
def Shape.view (s : Shape) : ShapeView := (s.mats, s.extra, s.catGens, s.kdim, s.actL, s.actR)

/-! ### Layouts -/

/-- **An encoding layout**: the literal basis columns `e_i` of the reference and the encoding slots
`(letter code c, j_c)` of the carrier letters. -/
abbrev EncLayout := List ℕ × List (ℕ × ℕ)
/-- An image: generator slot `g`, literal slot `t`, letter codes of its source and target words. -/
abbrev Image := ℕ × ℕ × List ℕ × List ℕ
/-- **The layout of a certificate in row form**: `((η̂, ℓ, cups (slot, size, dual size), encoding),
leaves (u_a, r_a, letter codes of T_a), letter codes of the tested word, coefficient slots, images,
rows (left side, terms (B, u)))`. -/
abbrev RowsLayout :=
  (ℕ × ℕ × List (ℕ × ℕ × ℕ) × EncLayout) × List (ℕ × ℕ × List ℕ) × List ℕ × List ℕ × List Image ×
    List (List MTok × List (ℕ × ℕ))

instance (priority := high) instPrimcodableShapeView : Primcodable ShapeView :=
  inferInstanceAs (Primcodable (List (ℕ × ℕ × Option (List (List NumC))) × Ids ×
    List (List ℕ × List ℕ × ℕ) × ℕ × List (List ℕ) × List (List ℕ)))
instance (priority := high) instPrimcodableEncLayout : Primcodable EncLayout :=
  inferInstanceAs (Primcodable (List ℕ × List (ℕ × ℕ)))
instance (priority := high) instPrimcodableRowsLayout : Primcodable RowsLayout :=
  inferInstanceAs (Primcodable ((ℕ × ℕ × List (ℕ × ℕ × ℕ) × EncLayout) × List (ℕ × ℕ × List ℕ) × List ℕ ×
    List ℕ × List Image × List (List MTok × List (ℕ × ℕ))))

/-- Membership as a boolean. -/
def memE {α : Type} [DecidableEq α] (e : α) (l : List α) : Bool := l.any fun e' => decide (e' = e)

/-- A sum of matrix expressions in tokens: the first, then each further one followed by a sum. -/
def sumTerms : List (List MTok) → List MTok
  | [] => []
  | t :: ts => t ++ ts.flatMap fun t' => t' ++ [(5, 0, 0)]

/-- The sum `Σ B u` of row terms. -/
def sumForm (ts : List (ℕ × ℕ)) : List MTok :=
  sumTerms (ts.map fun t => [(0, t.1, 0), (0, t.2, 0), (2, 0, 0)])

/-- The zero matrix of the shape of the slot `b`: `b + (-b)`. -/
def zeroOf (b : ℕ) : List MTok := [(0, b, 0), (0, b, 0), (6, 0, 0), (5, 0, 0)]

/-- The `1 × 1` zero: `1 + (-1)`. -/
def zero1 : List MTok := [(1, 1, 0), (1, 1, 0), (6, 0, 0), (5, 0, 0)]

/-- The left side of the bend row of the leaf `c` at a cup of a letter of size `d` and dual size `d'`:
`(1 ⊗ u_c ⊗ 1) · cup`. -/
def bendLhs (d d' cup c : ℕ) : List MTok :=
  [(1, d, 0), (0, c, 0), (3, 0, 0), (1, d', 0), (3, 0, 0), (0, cup, 0), (2, 0, 0)]

/-- The left side of the join row of two leaves: `u_b ⊗ u_c`. -/
def joinLhs (b c : ℕ) : List MTok := [(0, b, 0), (0, c, 0), (3, 0, 0)]

section Checks

variable (P : Pal) (v : ShapeView) (lay : RowsLayout)

/-- The leaf slots. -/
def RowsLayout.leafSlots : List ℕ := lay.2.1.map fun x => x.1

/-- The palette comes first, as literal constants. -/
def palOK : Bool :=
  decide (Encodable.encode (v.1.take P.length) = Encodable.encode (P.map fun x => (x.1, x.2.1, some x.2.2)))

/-- A row with a given left side is listed. -/
def hasRow (lhs : List MTok) : Bool := lay.2.2.2.2.2.any fun r => decide (r.1 = lhs)

/-- The rows required: join rows for pairs of leaves, bend rows for every cup and leaf. The leaf rows of the
primitive states are checked with the further identities of the branch, at the slots where the branch places
the primitive states as maps of the carrier. -/
def rowsOK : Bool :=
  lay.leafSlots.all (fun b => lay.leafSlots.all fun c => hasRow lay (joinLhs b c)) &&
  lay.1.2.2.1.all (fun y => lay.leafSlots.all fun c => hasRow lay (bendLhs y.2.1 y.2.2 y.1 c))

/-- The terms of the rows use coefficient slots and leaves. -/
def termsOK : Bool :=
  lay.2.2.2.2.2.all fun r => r.2.all fun t => memE t.1 lay.2.2.2.1 && memE t.2 lay.leafSlots

/-- A slot has an image among the generators of the whole category. -/
def imageGen (t : ℕ) : Bool :=
  lay.2.2.2.2.1.any fun g => decide (g.2.1 = t) && memE g.1 (v.2.2.1.map fun e => e.2.2)

/-- The coefficients and the cups have images among the generators. -/
def gensOK : Bool := lay.2.2.2.1.all (imageGen v lay) && lay.1.2.2.1.all fun y => imageGen v lay y.1

/-- The leaves are literal. -/
def leavesOK : Bool := lay.leafSlots.all fun u => ((v.1.getD u (0, 0, none)).2.2).isSome

/-- The rows in the form `Σ B u`. -/
def rowReq : Ids := lay.2.2.2.2.2.map fun r => (r.1, sumForm r.2)

/-- **The validity test at a layout**, without the encoding and the identities of the data. -/
def rowsCore : Bool :=
  palOK P v && leavesOK v lay && rowsOK lay && termsOK lay && gensOK v lay &&
    (rowReq lay).all fun e => memE e v.2.1

end Checks

/-- The index of a tuple of coordinates in a word of `a` coordinates per place (first place most
significant). -/
def tupleIdx (a : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc z => acc * a + z) 0

/-- The places of `(x^{N+1}, y)` at one mark. -/
def headList (N u v : ℕ) : List ℕ := (List.range (N + 1)).map (fun _ => u) ++ [v]

/-- The places of `(x, y^{N+1})` at one mark. -/
def tailList (N u v : ℕ) : List ℕ := u :: (List.range (N + 1)).map (fun _ => v)

/-- The flat coordinate on `A A` in the replica of degree `N + 2` of `(x^{N+1}, y)`, for the
assignments `x = (x / a, x % a)` and `y = (y / a, y % a)` of the two marks: the first mark's places
followed by the second mark's places. -/
def headIdx (a N x y : ℕ) : ℕ := tupleIdx a (headList N (x / a) (y / a) ++ headList N (x % a) (y % a))

/-- The flat coordinate of `(x, y^{N+1})`. -/
def tailIdx (a N x y : ℕ) : ℕ := tupleIdx a (tailList N (x / a) (y / a) ++ tailList N (x % a) (y % a))

/-! ### The encoding (intertwining form) -/

section Encoding

variable (v : ShapeView) (L : List (ℕ × ℕ))

/-- The left action index on a code (`Shape.actLIdx`). -/
def vActL (c i : ℕ) : ℕ := (v.2.2.2.2.1.getD c []).getD i 0
/-- The right action index on a code (`Shape.actRIdx`). -/
def vActR (c i : ℕ) : ℕ := (v.2.2.2.2.2.getD c []).getD i 0

/-- The encoding slot `j_c` of a letter code. -/
def jOf (c : ℕ) : ℕ := (L.getD (L.findIdx fun x => decide (x.1 = c)) (0, 0)).2

/-- The size of the opened letter of a code: `k` at the reference, the rows of `j_c` otherwise. -/
def cdimV (c : ℕ) : ℕ := if c = 0 then v.2.2.2.1 else (v.1.getD (jOf L c) (0, 0, none)).1

/-- The literal size of a letter: the columns of `j_c`. -/
def ncV (c : ℕ) : ℕ := (v.1.getD (jOf L c) (0, 0, none)).2.1

/-- The balancing projection `P_{c,d} = Σ_i R_c(b_i) ⊗ L_d(b_i)`. -/
def projTok (c d : ℕ) : List MTok :=
  sumTerms ((List.range v.2.2.2.1).map fun i => [(0, vActR v c i, 0), (0, vActL v d i, 0), (3, 0, 0)])

/-- The state of the encoding of a word, built from its last letter: `((J, fP), (size, size of the
tail, literal size), (first letter, nonempty))`. -/
abbrev EncState := (List MTok × List MTok) × (ℕ × ℕ × ℕ) × (ℕ × Bool)

instance (priority := high) instPrimcodableEncState : Primcodable EncState :=
  inferInstanceAs (Primcodable ((List MTok × List MTok) × (ℕ × ℕ × ℕ) × (ℕ × Bool)))

/-- One letter in front of a word: `J_{c l} = fP_{c l} (j_c ⊗ J_l)`,
`fP_{c l} = (P_{c, l₀} ⊗ 1)(1_c ⊗ fP_l)`, `J_c = j_c`, `fP_c = 1`. -/
def encFP (c : ℕ) (st : EncState) : List MTok :=
  projTok v c st.2.2.1 ++ [(1, st.2.1.2.1, 0), (3, 0, 0), (1, cdimV v L c, 0)] ++ st.1.2 ++ [(3, 0, 0), (2, 0, 0)]

/-- One letter in front of a nonempty word. -/
def encStepNe (c : ℕ) (st : EncState) : EncState :=
  ((encFP v L c st ++ [(0, jOf L c, 0)] ++ st.1.1 ++ [(3, 0, 0), (2, 0, 0)], encFP v L c st),
    (cdimV v L c * st.2.1.1, st.2.1.1, ncV v L c * st.2.1.2.2), (c, true))

/-- One letter alone. -/
def encStepNew (c : ℕ) : EncState :=
  (([(0, jOf L c, 0)], [(1, cdimV v L c, 0)]), (cdimV v L c, 1, ncV v L c), (c, true))

/-- One letter in front of a word. -/
def encStep (c : ℕ) (st : EncState) : EncState :=
  if st.2.2.2 then encStepNe v L c st else encStepNew v L c

/-- **The encoding `J_w` of a word of letter codes** with its literal size; `J_∅ = η̂`. -/
def encOf (eta : ℕ) (w : List ℕ) : EncState :=
  w.foldr (encStep v L) (([(0, eta, 0)], []), (1, 1, 1), (0, false))

/-- The literal unit column `e_i` of size `k`. -/
def unitCol (k i : ℕ) : List (List NumC) :=
  (List.range k).map fun a => [if a = i then NumC.ofCP (CP.int 1) else NumC.ofCP (CP.int 0)]

variable (lay : RowsLayout)

/-- (U): `η̂` acts as the unit on every letter and on the reference. -/
def unitReq : Ids :=
  (0 :: lay.1.2.2.2.2.map fun x => x.1).flatMap fun c =>
    [(sumTerms ((List.range v.2.2.2.1).map fun i => [(0, lay.1.2.2.2.1.getD i 0, 0), (4, 0, 0),
        (0, lay.1.1, 0), (2, 0, 0), (0, vActL v c i, 0), (3, 0, 0)]), [(1, cdimV v lay.1.2.2.2.2 c, 0)]),
      (sumTerms ((List.range v.2.2.2.1).map fun i => [(0, lay.1.2.2.2.1.getD i 0, 0), (4, 0, 0),
        (0, lay.1.1, 0), (2, 0, 0), (0, vActR v c i, 0), (3, 0, 0)]), [(1, cdimV v lay.1.2.2.2.2 c, 0)])]

/-- (I): every image slot intertwines with its literal matrix. -/
def intwReq : Ids :=
  lay.2.2.2.2.1.flatMap fun g =>
    let JX := (encOf v lay.1.2.2.2.2 lay.1.1 g.2.2.1).1.1
    let JY := (encOf v lay.1.2.2.2.2 lay.1.1 g.2.2.2).1.1
    [([(0, g.1, 0)] ++ JX ++ [(2, 0, 0)], JY ++ [(0, g.2.1, 0), (2, 0, 0)]),
      ([(0, g.1, 0), (4, 0, 0)] ++ JY ++ [(2, 0, 0)], JX ++ [(0, g.2.1, 0), (4, 0, 0), (2, 0, 0)])]

/-- (T): the decoded input of each leaf is `J_{T_a} u_a`, and the decoding slot is a left inverse of
the encoding of the tested word. -/
def testReq : Ids :=
  ([(0, lay.1.2.1, 0)] ++ (encOf v lay.1.2.2.2.2 lay.1.1 lay.2.2.1).1.1 ++ [(2, 0, 0)],
      [(1, (encOf v lay.1.2.2.2.2 lay.1.1 lay.2.2.1).2.1.2.2, 0)]) ::
    lay.2.1.map fun x =>
      ([(0, x.2.1, 0)], (encOf v lay.1.2.2.2.2 lay.1.1 x.2.2).1.1 ++ [(0, x.1, 0), (2, 0, 0)])

/-- **The identities of the encoding**: (U), (I), (T). -/
def encReq : Ids := unitReq v lay ++ intwReq v lay ++ testReq v lay

/-- The basis slots are the literal unit columns of the reference. -/
def basisOK : Bool :=
  decide (lay.1.2.2.2.1.length = v.2.2.2.1) &&
    (List.range v.2.2.2.1).all fun i => decide (Encodable.encode ((v.1.getD (lay.1.2.2.2.1.getD i 0)
      (0, 0, none)).2.2) = Encodable.encode (some (unitCol v.2.2.2.1 i)))

end Encoding

/-! ### Encoding blocks on data -/

section Blocks

variable (s : Shape) (bas : List ℕ)

/-- **The tokens of the flat projection** of a code list: `fP_{c l} = (P_{c,l₀} ⊗ 1)(1_c ⊗ fP_l)`. -/
def tFP : List ℕ → List MTok
  | [] => [(1, 1, 0)]
  | [c] => [(1, s.cdim c, 0)]
  | c :: d :: l => (projTok s.view c d ++ [(1, s.csz l, 0)] ++ [(3, 0, 0)]) ++
      ([(1, s.cdim c, 0)] ++ tFP (d :: l) ++ [(3, 0, 0)]) ++ [(2, 0, 0)]

/-- The tokens of the left action `L_l(b_i)` of a basis element on the first letter of a code list. -/
def tLact : List ℕ → ℕ → List MTok
  | [], _ => [(1, 1, 0)]
  | [c], i => [(0, s.actLIdx c i, 0)]
  | c :: d :: l, i => [(0, s.actLIdx c i, 0)] ++ [(1, s.csz (d :: l), 0)] ++ [(3, 0, 0)]

/-- The tokens of the right action `R_l(b_i)` on the last letter of a code list. -/
def tRact : List ℕ → ℕ → List MTok
  | [], _ => [(1, 1, 0)]
  | [c], i => [(0, s.actRIdx c i, 0)]
  | c :: d :: l, i => [(1, s.cdim c, 0)] ++ tRact (d :: l) i ++ [(3, 0, 0)]

/-- The tokens of the left unitor `K l → l`: the flat left action cut down by the projections. -/
def tLu (l : List ℕ) : List MTok :=
  sumTerms ((List.range s.kdim).map fun i => [(0, bas.getD i 0, 0), (4, 0, 0)] ++
    (tLact s l i ++ tFP s l ++ [(2, 0, 0)]) ++ [(3, 0, 0)]) ++ tFP s (0 :: l) ++ [(2, 0, 0)]

/-- The tokens of the right unitor `l K → l`. -/
def tRu (l : List ℕ) : List MTok :=
  sumTerms ((List.range s.kdim).map fun i => (tRact s l i ++ tFP s l ++ [(2, 0, 0)]) ++
    ([(0, bas.getD i 0, 0)] ++ [(4, 0, 0)]) ++ [(3, 0, 0)]) ++ tFP s (l ++ [0]) ++ [(2, 0, 0)]

/-- The tokens of the left whiskering `X ◁ g` of tokens `g` from `lY` to `lZ`. -/
def tWl (lX lZ : List ℕ) (g : List MTok) : List MTok :=
  tFP s (lX ++ lZ) ++ (tFP s lX ++ g ++ [(3, 0, 0)]) ++ [(2, 0, 0)]

/-- The tokens of the right whiskering `f ▷ Z`. -/
def tWr (lY lZ : List ℕ) (f : List MTok) : List MTok :=
  tFP s (lY ++ lZ) ++ (f ++ tFP s lZ ++ [(3, 0, 0)]) ++ [(2, 0, 0)]

/-- The tokens of a composite `f ≫ g`. -/
def tComp (f g : List MTok) : List MTok := g ++ f ++ [(2, 0, 0)]

/-- The tokens of an adjoint. -/
def tAdj (f : List MTok) : List MTok := f ++ [(4, 0, 0)]

/-- The tokens of the start `X → R₀ 1 X` of the encoding of a general word with code list `lX`. -/
def startT (lX : List ℕ) : List MTok :=
  tComp (tAdj (tLu s bas lX)) (tWr s [0, 0] lX (tAdj (tRu s bas [0])))

/-- The code list of the normal word `R_k u` of a remainder code and symmetric word tokens. -/
def blkNl (k : ℕ) (u : List ℕ) : List ℕ := s.rl (s.odec k) ++ s.sl (s.canonS u)

/-- The code list and the tokens of the cabled passage of the empty word through `lX`. -/
def blkCab0 (lX : List ℕ) : List ℕ × List MTok := ([0], tComp (tLu s bas lX) (tAdj (tRu s bas lX)))

/-- The cabled passage of a symmetric letter number through `lX`, with the tokens `h` of the letters. -/
def blkCabLeaf (lX : List ℕ) (h : ℕ → List MTok) (c : ℕ) : List ℕ × List MTok :=
  if c < s.nsym then ([c + 1], h c) else blkCab0 s bas lX

/-- The cabled passage of a product from those of its factors, with their code lists. -/
def blkCabNd (lX : List ℕ) (p q : List ℕ × List MTok) : List ℕ × List MTok :=
  (p.1 ++ q.1, tComp (tFP s (p.1 ++ (q.1 ++ lX)))
    (tComp (tWl s p.1 (lX ++ q.1) q.2)
      (tComp (tAdj (tFP s (p.1 ++ (lX ++ q.1))))
        (tComp (tWr s (lX ++ p.1) q.1 p.2) (tFP s (lX ++ (p.1 ++ q.1)))))))

/-- **The tokens of the passage** `c_{U,L}` of the symmetric word of tokens `u` through the general
letter of index `n`. -/
def blkPl (u : List ℕ) (n : ℕ) : List MTok :=
  (Prog.wcata (blkCab0 s bas [n + 1]) (blkCabLeaf s bas [n + 1] fun c => [(0, Prog.lidxN s n c, 0)])
    (blkCabNd s [n + 1]) (decW u)).2

/-- A block on data: a remainder code, symmetric word tokens and the tokens of its map. -/
abbrev BlkD := ℕ × List ℕ × List MTok

/-- **The blocks of the transition** `E_{kU;L}` on data, for the general letter code `c` (`0` and invalid
codes read as the empty word). -/
def blkLeaf (c k : ℕ) (u : List ℕ) : List BlkD :=
  if c = 0 then [(k, Prog.nrm s u, tRu s bas (blkNl s k u))]
  else if c - 1 < s.nsym then
    [(k, [c - 1 + 2] ++ Prog.nrm s u ++ [1],
      tComp (tFP s (s.rl (s.odec k) ++ (s.sl (s.canonS u) ++ [c])))
        (tWl s (s.rl (s.odec k)) ([c] ++ s.sl (s.canonS u)) (blkPl s bas u (c - 1))))]
  else if c - 1 - s.nsym < s.nrem then
    (s.eblk (s.ocode (s.odec k)) (c - 1 - s.nsym)).map fun e =>
      (e.1, Prog.nrm s e.2.1 ++ Prog.nrm s u ++ [1],
        tComp (tFP s (s.rl (s.odec k) ++ (s.sl (s.canonS u) ++ [c])))
          (tComp (tWl s (s.rl (s.odec k)) ([c] ++ s.sl (s.canonS u)) (blkPl s bas u (c - 1)))
            (tComp (tAdj (tFP s (s.rl (s.odec k) ++ ([c] ++ s.sl (s.canonS u)))))
              (tComp (tWr s (blkNl s e.1 e.2.1) (s.sl (s.canonS u)) [(0, e.2.2, 0)])
                (tFP s (s.rl (s.odec e.1) ++ (s.sl (s.canonS e.2.1) ++ s.sl (s.canonS u))))))))
  else [(k, Prog.nrm s u, tRu s bas (blkNl s k u))]

/-- One step of the forward pass at a letter code `c` followed by the codes `rest`: the blocks of the
letter, with the tokens of the rest of the transition put in front of the accumulated tokens. -/
def blkStep (c : ℕ) (rest : List ℕ) (t : BlkD) : List BlkD :=
  (blkLeaf s bas c t.1 t.2.1).map fun p => (p.1, p.2.1,
    tWr s (blkNl s p.1 p.2.1) (s.gl' (s.canonG rest)) p.2.2 ++ [(2, 0, 0)] ++
      tAdj (tFP s (blkNl s t.1 t.2.1 ++ (Prog.glLeaf s c ++ s.gl' (s.canonG rest)))) ++ [(2, 0, 0)] ++ t.2.2)

/-- The final step of the forward pass at the last letter code. -/
def blkFinal (c : ℕ) (t : BlkD) : List BlkD :=
  (blkLeaf s bas c t.1 t.2.1).map fun p => (p.1, p.2.1, p.2.2 ++ t.2.2)

/-- **The forward pass** of the transitions of a right-nested general word of letter codes. -/
def blkPass : List ℕ → List BlkD → List BlkD
  | [], ts => ts.map fun t => (t.1, Prog.nrm s t.2.1, tRu s bas (blkNl s t.1 t.2.1) ++ t.2.2)
  | [c], ts => ts.flatMap (blkFinal s bas c)
  | c :: d :: l, ts => blkPass (d :: l) (ts.flatMap (blkStep s bas c (d :: l)))

/-- **The encoding blocks `E_X` on data** of the general word of letter codes `cs` from the unit
Lemma 43.2: remainder codes, symmetric word tokens and the tokens of the maps. -/
def encBlocks (cs : List ℕ) : List BlkD :=
  (blkPass s bas cs [(0, [0], [])]).map fun q => (q.1, q.2.1, tComp (startT s bas (s.gl' (s.canonG cs))) q.2.2)

/-- The identity fixing the sizes of the slot `k`: `k = 1_r k 1_c`. -/
def sizeId (k r c : ℕ) : List MTok × List MTok :=
  ([(0, k, 0)], [(1, r, 0)] ++ [(0, k, 0)] ++ [(2, 0, 0)] ++ [(1, c, 0)] ++ [(2, 0, 0)])

/-- The identity fixing the columns of the slot `k`: `k = k 1_c`. -/
def colId (k c : ℕ) : List MTok × List MTok :=
  ([(0, k, 0)], [(0, k, 0)] ++ [(1, c, 0)] ++ [(2, 0, 0)])

/-- The size identities of the actions of the basis of the reference on the letter of code `d`. -/
def actIds (d : ℕ) : List (List MTok × List MTok) :=
  (List.range s.kdim).flatMap fun i =>
    [sizeId (s.actLIdx d i) (s.cdim d) (s.cdim d), sizeId (s.actRIdx d i) (s.cdim d) (s.cdim d)]

end Blocks

section Tests

variable (s : Shape) (lay : RowsLayout)

/-- **The block identities** (Lemma 43.2, the decoded span): for every leaf `(u_a, r_a, T_a)`, the slot `r_a` is a
column of the size of `T_a` and, for the block `p_j` of `E_{T_a}`, the slot `r_a + 1 + j` is `p_j r_a`; the
decoding slot `ℓ` has the columns of the tested word `X` and, for the block `q_k` of `E_X`, the slot
`ℓ + 1 + k` is `ℓ q_k^†`. -/
def blkReq : Ids :=
  lay.2.1.flatMap (fun y => sizeId y.2.1 (s.csz (s.gl' (s.canonG y.2.2))) 1 ::
    (encBlocks s lay.1.2.2.2.1 y.2.2).zipIdx.map fun p =>
      ([(0, y.2.1 + 1 + p.2, 0)], tComp [(0, y.2.1, 0)] p.1.2.2)) ++
    colId lay.1.2.1 (s.csz (s.gl' (s.canonG lay.2.2.1))) ::
    (encBlocks s lay.1.2.2.2.1 lay.2.2.1).zipIdx.map fun q =>
      ([(0, lay.1.2.1 + 1 + q.2, 0)], tComp (tAdj q.1.2.2) [(0, lay.1.2.1, 0)])

/-- The size identities of the basis columns and of the actions on every letter code. -/
def sizeReq : Ids :=
  (List.range s.kdim).map (fun i => sizeId (lay.1.2.2.2.1.getD i 0) s.kdim 1) ++
    (List.range (s.dims.length + 1)).flatMap (actIds s)

/-- **The tests at a layout** (the decoded span over the blocks of Lemma 43.2): for every leaf `(u_a, r_a, T_a)`,
every block `p_j` of `E_{T_a}` and every block `q_k` of `E_X`, the decoded values `M_{ℓ+1+k} h M_{r_a+1+j}`
of the listed terms `h` of `H(p_j, q_k)` agree at the coordinate pairs (no identities beside `h`). -/
def testsAtFn (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) : List TestSpec :=
  lay.2.1.flatMap fun y => (encBlocks s lay.1.2.2.2.1 y.2.2).zipIdx.flatMap fun p =>
    (encBlocks s lay.1.2.2.2.1 lay.2.2.1).zipIdx.map fun q =>
      (((p.1.1, p.1.2.1), (q.1.1, q.1.2.1)), (y.2.1 + 1 + p.2, lay.1.2.1 + 1 + q.2), ((1, 1), pairs))

/-- The remainder code of a code: invalid codes read as `R₀`. -/
def ocN (k : ℕ) : ℕ := if k ≠ 0 ∧ k - 1 < s.nrem then k else 0

/-- A query between the symmetric words of tokens `u` and of normalized tokens `v` is listed. -/
def qHas (u v : List ℕ) : Bool :=
  s.queries.any fun e => decide (Prog.nrm s e.1 = Prog.nrm s u) && decide (Prog.nrm s e.2.1 = v)

/-- **The queries of a tested space** `H(iU, jV)` are listed: `U → B V` for every listed map
`b : R_i B → R_j`, and `U → 1 V` when `i = j`. -/
def queriesPresent (w : (ℕ × List ℕ) × (ℕ × List ℕ)) : Bool :=
  (s.bmaps.all fun b => !(decide (b.1 = ocN s w.1.1) && decide (b.2.1 = ocN s w.2.1)) ||
      qHas s w.1.2 (Prog.nrm s b.2.2.1 ++ Prog.nrm s w.2.2 ++ [1])) &&
    (!decide (ocN s w.1.1 = ocN s w.2.1) || qHas s w.1.2 ([0] ++ Prog.nrm s w.2.2 ++ [1]))

/-- **The block checks of a layout**: the universal diagram lists at every query (`univB`, the result of
`fillUniv`), the symmetric letters and cups first (`symOKb`), a nonzero reference, the symmetric letters
among the letters, the block and size identities, and the queries of every tested space. -/
def blkOK : Bool :=
  s.univB && s.symOKb && decide (0 < s.kdim) && decide (s.nsym ≤ s.dims.length) &&
    (blkReq s lay ++ sizeReq s lay).all (fun e => memE e s.extra) &&
    (testsAtFn s lay []).all fun t => queriesPresent s t.1

end Tests

/-! ### Computability -/

section Comp

/-- `List.all` is primitive recursive in its arguments. -/
theorem primrec_all {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {q : α → β → Bool}
    (hf : Primrec f) (hq : Primrec₂ q) : Primrec fun a => (f a).all (q a) := by
  have e : ∀ a, (f a).all (q a) = (f a).foldl (fun acc x => acc && q a x) true := fun a => by
    rw [SymPlGH.Algorithm.Language.Expr.foldl_and]; simp
  refine (Primrec.list_foldl hf (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hq.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun a => (e a).symm

/-- `List.any` is primitive recursive in its arguments. -/
theorem primrec_any {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {q : α → β → Bool}
    (hf : Primrec f) (hq : Primrec₂ q) : Primrec fun a => (f a).any (q a) := by
  have h := primrec_all hf (Primrec.not.comp hq).to₂
  refine (Primrec.not.comp h).of_eq fun a => ?_
  simp [List.all_eq_not_any_not]

/-- `memE` is primitive recursive in its arguments. -/
theorem primrec_memE {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β] {e : α → β}
    {l : α → List β} (he : Primrec e) (hl : Primrec l) : Primrec fun a => memE (e a) (l a) :=
  primrec_any hl (Primrec.eq.decide.comp Primrec.snd (he.comp Primrec.fst)).to₂

section Tokens

variable {α : Type} [Primcodable α]

/-- The token `(a x, b x, c x)` is primitive recursive in `x` when its three components are. -/
theorem pr_tok {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => ((a x, b x, c x) : MTok) :=
  Primrec.pair ha (Primrec.pair hb hc)

/-- Consing `f x` onto `l x` is primitive recursive in `x` when `f` and `l` are. -/
theorem pr_cons {β : Type} [Primcodable β] {f : α → β} {l : α → List β} (hf : Primrec f) (hl : Primrec l) :
    Primrec fun x => f x :: l x :=
  Primrec.list_cons.comp hf hl

/-- The constant empty list is primitive recursive. -/
theorem pr_nil {β : Type} [Primcodable β] : Primrec fun _ : α => ([] : List β) := Primrec.const []

end Tokens

/-- Reading the field `mats` of a shape is primitive recursive. -/
theorem Shape.mats_primrec : Primrec fun s : Shape => s.mats := by
  unfold Shape.mats
  exact Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

/-- Reading the field `extra` of a shape is primitive recursive. -/
theorem Shape.extra_primrec : Primrec fun s : Shape => s.extra := by
  unfold Shape.extra
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.snd)))))))))

/-- Reading the field `catGens` of a shape is primitive recursive. -/
theorem Shape.catGens_primrec : Primrec fun s : Shape => s.catGens := by
  unfold Shape.catGens
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))

/-- Reading the field `kdim` of a shape is primitive recursive. -/
theorem Shape.kdim_primrec : Primrec fun s : Shape => s.kdim := by
  unfold Shape.kdim
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))))))))

/-- Reading the field `actL` of a shape is primitive recursive. -/
theorem Shape.actL_primrec : Primrec fun s : Shape => s.actL := by
  unfold Shape.actL
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))))))

/-- Reading the field `actR` of a shape is primitive recursive. -/
theorem Shape.actR_primrec : Primrec fun s : Shape => s.actR := by
  unfold Shape.actR
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))))))

/-- The function `sumTerms` is primitive recursive. -/
theorem sumTerms_primrec : Primrec sumTerms := by
  refine (Primrec.list_casesOn Primrec.id (Primrec.const ([] : List MTok))
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
        (Primrec.list_append.comp Primrec.snd (Primrec.const [((5, 0, 0) : MTok)])).to₂)).to₂).of_eq ?_
  intro l
  cases l <;> rfl

/-- The function `sumForm` is primitive recursive. -/
theorem sumForm_primrec : Primrec sumForm :=
  sumTerms_primrec.comp (Primrec.list_map Primrec.id
    (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (pr_cons (pr_tok (Primrec.const 0) (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
        (pr_cons (Primrec.const _) pr_nil))).to₂)

/-- The function `Shape.view` is primitive recursive. -/
theorem view_primrec : Primrec Shape.view :=
  Primrec.pair Shape.mats_primrec (Primrec.pair Shape.extra_primrec (Primrec.pair Shape.catGens_primrec
    (Primrec.pair Shape.kdim_primrec (Primrec.pair Shape.actL_primrec Shape.actR_primrec))))

/-- Taking the component `.2.2.2.1` of a tuple is primitive recursive. -/
theorem vK : Primrec fun v : ShapeView => v.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

/-- The function `tupleIdx` is primitive recursive. -/
theorem tupleIdx_primrec : Primrec₂ tupleIdx :=
  Primrec.list_foldl Primrec.snd (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)).to₂

/-! ### The checks -/

/-- A shape view with its row layout. -/
abbrev VL := ShapeView × RowsLayout

/-- Taking the component `.1.2.2.1` of a tuple is primitive recursive. -/
theorem lay_cups : Primrec fun lay : RowsLayout => lay.1.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
/-- Taking the component `.2.1` of a tuple is primitive recursive. -/
theorem lay_leaves : Primrec fun lay : RowsLayout => lay.2.1 := Primrec.fst.comp Primrec.snd
/-- Taking the component `.2.2.2.1` of a tuple is primitive recursive. -/
theorem lay_coeffs : Primrec fun lay : RowsLayout => lay.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
/-- Taking the component `.2.2.2.2.1` of a tuple is primitive recursive. -/
theorem lay_images : Primrec fun lay : RowsLayout => lay.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
/-- Taking the component `.2.2.2.2.2` of a tuple is primitive recursive. -/
theorem lay_rows : Primrec fun lay : RowsLayout => lay.2.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

/-- `lay.leafSlots` is primitive recursive as a function of the tuple of its arguments. -/
theorem leafSlots_primrec : Primrec fun lay : RowsLayout => lay.leafSlots :=
  Primrec.list_map lay_leaves (Primrec.fst.comp Primrec.snd).to₂

/-- The function `hasRow` is primitive recursive. -/
theorem hasRow_primrec : Primrec₂ hasRow :=
  primrec_any (lay_rows.comp Primrec.fst)
    (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂

/-- `leafSlots.all` is primitive recursive as a function of the tuple of its arguments. -/
theorem rows2inner_primrec : Primrec fun y : RowsLayout × ℕ =>
    y.1.leafSlots.all fun c => hasRow y.1 (joinLhs y.2 c) :=
  primrec_all (f := fun y : RowsLayout × ℕ => y.1.leafSlots) (q := fun y c => hasRow y.1 (joinLhs y.2 c))
    (leafSlots_primrec.comp Primrec.fst)
    (hasRow_primrec.comp (Primrec.fst.comp Primrec.fst)
      (pr_cons (pr_tok (Primrec.const 0) (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
        (pr_cons (pr_tok (Primrec.const 0) Primrec.snd (Primrec.const 0))
          (pr_cons (Primrec.const _) pr_nil)))).to₂

/-- `lay.leafSlots.all` is primitive recursive as a function of the tuple of its arguments. -/
theorem rows2_primrec : Primrec fun lay : RowsLayout =>
    lay.leafSlots.all fun b => lay.leafSlots.all fun c => hasRow lay (joinLhs b c) :=
  primrec_all (f := fun lay : RowsLayout => lay.leafSlots)
    (q := fun lay b => lay.leafSlots.all fun c => hasRow lay (joinLhs b c)) leafSlots_primrec
    rows2inner_primrec.to₂

/-- `leafSlots.all` is primitive recursive as a function of the tuple of its arguments. -/
theorem rows3inner_primrec : Primrec fun y : RowsLayout × (ℕ × ℕ × ℕ) =>
    y.1.leafSlots.all fun c => hasRow y.1 (bendLhs y.2.2.1 y.2.2.2 y.2.1 c) :=
  primrec_all (f := fun y : RowsLayout × (ℕ × ℕ × ℕ) => y.1.leafSlots)
    (q := fun y c => hasRow y.1 (bendLhs y.2.2.1 y.2.2.2 y.2.1 c)) (leafSlots_primrec.comp Primrec.fst)
    (hasRow_primrec.comp (Primrec.fst.comp Primrec.fst)
      (pr_cons (pr_tok (Primrec.const 1) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.const 0))
        (pr_cons (pr_tok (Primrec.const 0) Primrec.snd (Primrec.const 0))
          (pr_cons (Primrec.const _)
            (pr_cons (pr_tok (Primrec.const 1) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
                (Primrec.const 0))
              (pr_cons (Primrec.const _)
                (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
                    (Primrec.const 0))
                  (pr_cons (Primrec.const _) pr_nil)))))))).to₂

/-- The test that every bend left-hand side of the layout, at every leaf slot, is a listed row is
    primitive recursive. -/
theorem rows3_primrec : Primrec fun lay : RowsLayout =>
    lay.1.2.2.1.all fun y => lay.leafSlots.all fun c => hasRow lay (bendLhs y.2.1 y.2.2 y.1 c) :=
  primrec_all (f := fun lay : RowsLayout => lay.1.2.2.1)
    (q := fun lay y => lay.leafSlots.all fun c => hasRow lay (bendLhs y.2.1 y.2.2 y.1 c)) lay_cups
    rows3inner_primrec.to₂

/-- The function `rowsOK` is primitive recursive. -/
theorem rowsOK_primrec : Primrec rowsOK :=
  Primrec.and.comp rows2_primrec rows3_primrec

/-- The test that every listed term has its two tokens among the layout's tokens and leaf slots is
    primitive recursive. -/
theorem termsInner_primrec : Primrec fun y : RowsLayout × (List MTok × List (ℕ × ℕ)) =>
    y.2.2.all fun t => memE t.1 y.1.2.2.2.1 && memE t.2 y.1.leafSlots :=
  primrec_all (f := fun y : RowsLayout × (List MTok × List (ℕ × ℕ)) => y.2.2)
    (q := fun y t => memE t.1 y.1.2.2.2.1 && memE t.2 y.1.leafSlots)
    (Primrec.snd.comp Primrec.snd)
    (Primrec.and.comp
      (primrec_memE (Primrec.fst.comp Primrec.snd) (lay_coeffs.comp (Primrec.fst.comp Primrec.fst)))
      (primrec_memE (Primrec.snd.comp Primrec.snd) (leafSlots_primrec.comp (Primrec.fst.comp Primrec.fst))))

/-- The function `termsOK` is primitive recursive. -/
theorem termsOK_primrec : Primrec termsOK :=
  primrec_all (f := fun lay : RowsLayout => lay.2.2.2.2.2)
    (q := fun lay r => r.2.all fun t => memE t.1 lay.2.2.2.1 && memE t.2 lay.leafSlots)
    lay_rows termsInner_primrec.to₂

/-- `imageGen` is primitive recursive as a function of the tuple of its arguments. -/
theorem imageGen_primrec : Primrec fun x : VL × ℕ => imageGen x.1.1 x.1.2 x.2 := by
  have inner : Primrec fun y : (VL × ℕ) × Image =>
      decide (y.2.2.1 = y.1.2) && memE y.2.1 (y.1.1.1.2.2.1.map fun e => e.2.2) :=
    Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst))
      (primrec_memE (Primrec.fst.comp Primrec.snd) (Primrec.list_map
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂))
  exact primrec_any (f := fun x : VL × ℕ => x.1.2.2.2.2.2.1)
    (q := fun x g => decide (g.2.1 = x.2) && memE g.1 (x.1.1.2.2.1.map fun e => e.2.2))
    (lay_images.comp (Primrec.snd.comp Primrec.fst)) inner.to₂

/-- The function `gensOK` is primitive recursive. -/
theorem gensOK_primrec : Primrec₂ gensOK := by
  have h1 : Primrec fun x : VL => x.2.2.2.2.1.all (imageGen x.1 x.2) :=
    primrec_all (q := fun x t => imageGen x.1 x.2 t) (lay_coeffs.comp Primrec.snd) imageGen_primrec.to₂
  have h2 : Primrec fun x : VL => x.2.1.2.2.1.all fun y => imageGen x.1 x.2 y.1 :=
    primrec_all (q := fun x y => imageGen x.1 x.2 y.1) (lay_cups.comp Primrec.snd)
      (imageGen_primrec.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  exact Primrec.and.comp h1 h2

/-- Reading the literal value `vLit` is primitive recursive as a function of the tuple of its
    arguments. -/
theorem vLit_primrec : Primrec fun x : ShapeView × ℕ => (x.1.1.getD x.2 (0, 0, none)).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.list_getD (0, 0, none) |>.comp (Primrec.fst.comp Primrec.fst)
    Primrec.snd))

/-- The function `leavesOK` is primitive recursive. -/
theorem leavesOK_primrec : Primrec₂ leavesOK :=
  primrec_all (f := fun x : VL => x.2.leafSlots) (q := fun x u => ((x.1.1.getD u (0, 0, none)).2.2).isSome)
    (leafSlots_primrec.comp Primrec.snd)
    (Primrec.option_isSome.comp (vLit_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))).to₂

/-- The function `palOK` is primitive recursive. -/
theorem palOK_primrec : Primrec₂ palOK :=
  Primrec.eq.decide.comp
    (Primrec.encode.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)))
    (Primrec.encode.comp (Primrec.list_map Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂))

/-- The function `rowReq` is primitive recursive. -/
theorem rowReq_primrec : Primrec rowReq :=
  Primrec.list_map lay_rows
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (sumForm_primrec.comp (Primrec.snd.comp Primrec.snd))).to₂

/-- Reading the field `all` of a list is primitive recursive. -/
theorem allMem_primrec : Primrec₂ fun (v : ShapeView) (l : Ids) => l.all fun e => memE e v.2.1 :=
  primrec_all (f := fun x : ShapeView × Ids => x.2) (q := fun x e => memE e x.1.2.1) Primrec.snd
    (primrec_memE Primrec.snd (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂

/-- `rowsCore` is primitive recursive as a function of the tuple of its arguments. -/
theorem rowsCore_primrec : Primrec fun x : Pal × VL => rowsCore x.1 x.2.1 x.2.2 := by
  have hp : Primrec fun x : Pal × VL => x.1 := Primrec.fst
  have hv : Primrec fun x : Pal × VL => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : Pal × VL => x.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (palOK_primrec.comp hp hv) (leavesOK_primrec.comp hv hl)) (rowsOK_primrec.comp hl))
    (termsOK_primrec.comp hl)) (gensOK_primrec.comp hv hl))
    (allMem_primrec.comp hv (rowReq_primrec.comp hl))

end Comp

/-! ### The branch data -/

/-- **The data of a branch in row form** (Theorem 43.4): the literal palette and the coordinate pairs of the
linear tests computed from the code, and further identities of a layout. -/
structure RowsData where
  pal : SheetCode → Pal
  pal_computable : Computable pal
  pairs : SheetCode → List ((ℕ × ℕ) × (ℕ × ℕ))
  pairs_computable : Computable pairs
  more : SheetCode → Shape → RowsLayout → Ids
  more_computable : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2

/-- The checks of a layout that do not depend on the code beyond its palette. -/
def layoutOK (P : Pal) (v : ShapeView) (lay : RowsLayout) : Bool :=
  rowsCore P v lay && basisOK v lay && (encReq v lay).all fun e => memE e v.2.1

/-- The validity test at a layout. -/
def rowsValidAt (D : RowsData) (c : SheetCode) (s : Shape) (lay : RowsLayout) : Bool :=
  layoutOK (D.pal c) s.view lay && blkOK s lay && (D.more c s lay).all fun e => memE e s.view.2.1

/-- **The validity test in row form.** -/
def rowsValid (D : RowsData) (c : SheetCode) (s : Shape) : Bool :=
  (s.layout RowsLayout).elim false (rowsValidAt D c s)

/-- The tests at a layout. -/
def rowsTestsAt (D : RowsData) (c : SheetCode) (s : Shape) (lay : RowsLayout) : List TestSpec :=
  testsAtFn s lay (D.pairs c)

/-- Every test built by `testsAtFn` carries the given pair list. -/
theorem testsAtFn_pairs {s : Shape} {lay : RowsLayout} {pairs : List ((ℕ × ℕ) × (ℕ × ℕ))} {t : TestSpec}
    (ht : t ∈ testsAtFn s lay pairs) : t.2.2.2 = pairs := by
  simp only [testsAtFn, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨_, _, _, _, _, _, rfl⟩ := ht
  rfl

/-- The tests at a layout have no identities beside the tested map. -/
theorem testsAtFn_one {s : Shape} {lay : RowsLayout} {pairs : List ((ℕ × ℕ) × (ℕ × ℕ))} {t : TestSpec}
    (ht : t ∈ testsAtFn s lay pairs) : t.2.2.1 = (1, 1) := by
  simp only [testsAtFn, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨_, _, _, _, _, _, rfl⟩ := ht
  rfl

/-- **The tests in row form** (the decoded span over the blocks of Lemma 43.2): for every leaf `u_a`, every block of
the encoding of its word and every block of the encoding of the tested word, the decoded values of the
listed terms of the space between the blocks agree at the coordinate pairs of the code. -/
def rowsTests (D : RowsData) (c : SheetCode) (s : Shape) : List TestSpec :=
  (s.layout RowsLayout).elim [] (rowsTestsAt D c s)

section CompSpec

/-- `vActL` is primitive recursive as a function of the tuple of its arguments. -/
theorem vActL_primrec : Primrec fun x : ShapeView × ℕ × ℕ => vActL x.1 x.2.1 x.2.2 :=
  Primrec.list_getD 0 |>.comp (Primrec.list_getD [] |>.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

/-- `vActR` is primitive recursive as a function of the tuple of its arguments. -/
theorem vActR_primrec : Primrec fun x : ShapeView × ℕ × ℕ => vActR x.1 x.2.1 x.2.2 :=
  Primrec.list_getD 0 |>.comp (Primrec.list_getD [] |>.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

/-- The function `jOf` is primitive recursive. -/
theorem jOf_primrec : Primrec₂ jOf :=
  Primrec.snd.comp (Primrec.list_getD (0, 0) |>.comp Primrec.fst (Primrec.list_findIdx Primrec.fst
    (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂))

/-- `cdimV` is primitive recursive as a function of the tuple of its arguments. -/
theorem cdimV_primrec : Primrec fun x : (ShapeView × List (ℕ × ℕ)) × ℕ => cdimV x.1.1 x.1.2 x.2 :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (vK.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.list_getD (0, 0, none) |>.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (jOf_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

/-- `ncV` is primitive recursive as a function of the tuple of its arguments. -/
theorem ncV_primrec : Primrec fun x : (ShapeView × List (ℕ × ℕ)) × ℕ => ncV x.1.1 x.1.2 x.2 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.list_getD (0, 0, none) |>.comp
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (jOf_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

/-- `projTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem projTok_primrec : Primrec fun x : ShapeView × ℕ × ℕ => projTok x.1 x.2.1 x.2.2 := by
  have term : Primrec₂ fun (x : ShapeView × ℕ × ℕ) (i : ℕ) =>
      ([(0, vActR x.1 x.2.1 i, 0), (0, vActL x.1 x.2.2 i, 0), (3, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) (vActR_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))) (Primrec.const 0))
      (pr_cons (pr_tok (Primrec.const 0) (vActL_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))) (Primrec.const 0))
        (pr_cons (Primrec.const _) pr_nil))
  have l : Primrec fun x : ShapeView × ℕ × ℕ => (List.range x.1.2.2.2.1).map fun i =>
      ([(0, vActR x.1 x.2.1 i, 0), (0, vActL x.1 x.2.2 i, 0), (3, 0, 0)] : List MTok) :=
    Primrec.list_map (f := fun x : ShapeView × ℕ × ℕ => List.range x.1.2.2.2.1)
      (g := fun x i => ([(0, vActR x.1 x.2.1 i, 0), (0, vActL x.1 x.2.2 i, 0), (3, 0, 0)] : List MTok))
      (Primrec.list_range.comp (vK.comp Primrec.fst)) term
  exact Primrec.comp (f := sumTerms) (g := fun x : ShapeView × ℕ × ℕ => (List.range x.1.2.2.2.1).map fun i =>
      ([(0, vActR x.1 x.2.1 i, 0), (0, vActL x.1 x.2.2 i, 0), (3, 0, 0)] : List MTok)) sumTerms_primrec l

/-- A shape view with a list of pairs. -/
abbrev VLst := ShapeView × List (ℕ × ℕ)

instance (priority := high) instPrimcodableVLst : Primcodable VLst :=
  inferInstanceAs (Primcodable (ShapeView × List (ℕ × ℕ)))

/-- The argument of a step of the encoding. -/
abbrev StepArg := VLst × ℕ × EncState

instance (priority := high) instPrimcodableStepArg : Primcodable StepArg :=
  inferInstanceAs (Primcodable (VLst × ℕ × EncState))

/-- Taking the component `.1.1` of a tuple is primitive recursive. -/
theorem sa_v : Primrec fun x : StepArg => x.1.1 := Primrec.fst.comp Primrec.fst
/-- Taking the component `.1.2` of a tuple is primitive recursive. -/
theorem sa_L : Primrec fun x : StepArg => x.1.2 := Primrec.snd.comp Primrec.fst
/-- Taking the component `.2.1` of a tuple is primitive recursive. -/
theorem sa_c : Primrec fun x : StepArg => x.2.1 := Primrec.fst.comp Primrec.snd
/-- Taking the component `.2.2` of a tuple is primitive recursive. -/
theorem sa_st : Primrec fun x : StepArg => x.2.2 := Primrec.snd.comp Primrec.snd
/-- Taking the component `.2.2.1.1` of a tuple is primitive recursive. -/
theorem sa_J : Primrec fun x : StepArg => x.2.2.1.1 := Primrec.fst.comp (Primrec.fst.comp sa_st)
/-- Taking the component `.2.2.1.2` of a tuple is primitive recursive. -/
theorem sa_fP : Primrec fun x : StepArg => x.2.2.1.2 := Primrec.snd.comp (Primrec.fst.comp sa_st)
/-- Taking the component `.2.2.2.1.1` of a tuple is primitive recursive. -/
theorem sa_sz : Primrec fun x : StepArg => x.2.2.2.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp sa_st))
/-- Taking the component `.2.2.2.1.2.1` of a tuple is primitive recursive. -/
theorem sa_szT : Primrec fun x : StepArg => x.2.2.2.1.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp sa_st)))
/-- Taking the component `.2.2.2.1.2.2` of a tuple is primitive recursive. -/
theorem sa_nsz : Primrec fun x : StepArg => x.2.2.2.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp sa_st)))
/-- Taking the component `.2.2.2.2.1` of a tuple is primitive recursive. -/
theorem sa_hd : Primrec fun x : StepArg => x.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp sa_st))
/-- Taking the component `.2.2.2.2.2` of a tuple is primitive recursive. -/
theorem sa_ne : Primrec fun x : StepArg => x.2.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp sa_st))
/-- `cdimV` is primitive recursive as a function of the tuple of its arguments. -/
theorem sa_cd : Primrec fun x : StepArg => cdimV x.1.1 x.1.2 x.2.1 :=
  Primrec.comp (f := fun y : (ShapeView × List (ℕ × ℕ)) × ℕ => cdimV y.1.1 y.1.2 y.2)
    (g := fun x : StepArg => ((x.1.1, x.1.2), x.2.1)) cdimV_primrec
    (Primrec.pair (Primrec.pair sa_v sa_L) sa_c)
/-- `ncV` is primitive recursive as a function of the tuple of its arguments. -/
theorem sa_nc : Primrec fun x : StepArg => ncV x.1.1 x.1.2 x.2.1 :=
  Primrec.comp (f := fun y : (ShapeView × List (ℕ × ℕ)) × ℕ => ncV y.1.1 y.1.2 y.2)
    (g := fun x : StepArg => ((x.1.1, x.1.2), x.2.1)) ncV_primrec
    (Primrec.pair (Primrec.pair sa_v sa_L) sa_c)
/-- `jOf` is primitive recursive as a function of the tuple of its arguments. -/
theorem sa_j : Primrec fun x : StepArg => jOf x.1.2 x.2.1 :=
  Primrec.comp (f := fun y : List (ℕ × ℕ) × ℕ => jOf y.1 y.2) (g := fun x : StepArg => (x.1.2, x.2.1))
    jOf_primrec (Primrec.pair sa_L sa_c)
/-- `projTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem sa_P : Primrec fun x : StepArg => projTok x.1.1 x.2.1 x.2.2.2.2.1 :=
  Primrec.comp (f := fun y : ShapeView × ℕ × ℕ => projTok y.1 y.2.1 y.2.2)
    (g := fun x : StepArg => (x.1.1, x.2.1, x.2.2.2.2.1)) projTok_primrec
    (Primrec.pair sa_v (Primrec.pair sa_c sa_hd))

/-- The three-token middle list of a step argument is primitive recursive. -/
theorem sa_mid : Primrec fun x : StepArg =>
    ([(1, x.2.2.2.1.2.1, 0), (3, 0, 0), (1, cdimV x.1.1 x.1.2 x.2.1, 0)] : List MTok) :=
  pr_cons (pr_tok (Primrec.const 1) sa_szT (Primrec.const 0)) (pr_cons (Primrec.const _)
    (pr_cons (pr_tok (Primrec.const 1) sa_cd (Primrec.const 0)) pr_nil))

/-- `encFP` is primitive recursive as a function of the tuple of its arguments. -/
theorem encFP_primrec : Primrec fun x : StepArg => encFP x.1.1 x.1.2 x.2.1 x.2.2 :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp sa_P sa_mid) sa_fP)
    (Primrec.const ([(3, 0, 0), (2, 0, 0)] : List MTok))

/-- `encFP` is primitive recursive as a function of the tuple of its arguments. -/
theorem sa_Jn : Primrec fun x : StepArg =>
    encFP x.1.1 x.1.2 x.2.1 x.2.2 ++ [(0, jOf x.1.2 x.2.1, 0)] ++ x.2.2.1.1 ++ ([(3, 0, 0), (2, 0, 0)] : List MTok) :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp encFP_primrec
      (pr_cons (pr_tok (Primrec.const 0) sa_j (Primrec.const 0)) pr_nil)) sa_J)
    (Primrec.const ([(3, 0, 0), (2, 0, 0)] : List MTok))

/-- `encStepNe` is primitive recursive as a function of the tuple of its arguments. -/
theorem encStepNe_primrec : Primrec fun x : StepArg => encStepNe x.1.1 x.1.2 x.2.1 x.2.2 :=
  Primrec.pair (Primrec.pair sa_Jn encFP_primrec) (Primrec.pair (Primrec.pair (Primrec.nat_mul.comp sa_cd sa_sz)
    (Primrec.pair sa_sz (Primrec.nat_mul.comp sa_nc sa_nsz))) (Primrec.pair sa_c (Primrec.const true)))

/-- `encStepNew` is primitive recursive as a function of the tuple of its arguments. -/
theorem encStepNew_primrec : Primrec fun x : StepArg => encStepNew x.1.1 x.1.2 x.2.1 :=
  Primrec.pair (Primrec.pair (pr_cons (pr_tok (Primrec.const 0) sa_j (Primrec.const 0)) pr_nil)
    (pr_cons (pr_tok (Primrec.const 1) sa_cd (Primrec.const 0)) pr_nil))
    (Primrec.pair (Primrec.pair sa_cd (Primrec.pair (Primrec.const 1) sa_nc)) (Primrec.pair sa_c (Primrec.const true)))

/-- `encStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem encStep_primrec : Primrec fun x : StepArg => encStep x.1.1 x.1.2 x.2.1 x.2.2 := by
  have h := Primrec.cond sa_ne encStepNe_primrec encStepNew_primrec
  refine h.of_eq fun x => ?_
  unfold encStep
  cases x.2.2.2.2.2 <;> rfl

/-- The argument of the encoding of a word. -/
abbrev EncArg := (VLst × ℕ) × List ℕ

/-- `encOf` is primitive recursive as a function of the tuple of its arguments. -/
theorem encOf_primrec : Primrec fun x : EncArg => encOf x.1.1.1 x.1.1.2 x.1.2 x.2 :=
  Primrec.list_foldr (f := fun x : EncArg => x.2)
    (g := fun x => ((([(0, x.1.2, 0)], []), (1, 1, 1), (0, false)) : EncState))
    (h := fun x q => encStep x.1.1.1 x.1.1.2 q.1 q.2) Primrec.snd
    (Primrec.pair (Primrec.pair (pr_cons (pr_tok (Primrec.const 0) (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
      pr_nil) pr_nil) (Primrec.const _))
    (Primrec.comp (f := fun y : StepArg => encStep y.1.1 y.1.2 y.2.1 y.2.2)
      (g := fun p : EncArg × ℕ × EncState => (p.1.1.1, p.2.1, p.2.2)) encStep_primrec
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂

/-- Taking the component `.1` of a tuple is primitive recursive. -/
theorem vl_v : Primrec fun y : VL => y.1 := Primrec.fst
/-- Taking the component `.2.1.2.2.2.2` of a tuple is primitive recursive. -/
theorem vl_L : Primrec fun y : VL => y.2.1.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
/-- Taking the component `.2.1.2.2.2.1` of a tuple is primitive recursive. -/
theorem vl_basis : Primrec fun y : VL => y.2.1.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
/-- Taking the component `.2.1.1` of a tuple is primitive recursive. -/
theorem vl_eta : Primrec fun y : VL => y.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
/-- Taking the component `.2.1.2.1` of a tuple is primitive recursive. -/
theorem vl_dec : Primrec fun y : VL => y.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
/-- Taking the component `.1.2.2.2.1` of a tuple is primitive recursive. -/
theorem vl_k : Primrec fun y : VL => y.1.2.2.2.1 := vK.comp Primrec.fst

/-- The encoding of a word at a layout. -/
theorem encAt_primrec : Primrec fun y : VL × List ℕ => encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2 :=
  Primrec.comp (f := fun x : EncArg => encOf x.1.1.1 x.1.1.2 x.1.2 x.2)
    (g := fun y : VL × List ℕ => (((y.1.1, y.1.2.1.2.2.2.2), y.1.2.1.1), y.2)) encOf_primrec
    (Primrec.pair (Primrec.pair (Primrec.pair (vl_v.comp Primrec.fst) (vl_L.comp Primrec.fst))
      (vl_eta.comp Primrec.fst)) Primrec.snd)

/-- `encOf` is primitive recursive as a function of the tuple of its arguments. -/
theorem encJ_primrec : Primrec fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).1.1 :=
  Primrec.fst.comp (Primrec.fst.comp encAt_primrec)

/-- `encOf` is primitive recursive as a function of the tuple of its arguments. -/
theorem encN_primrec : Primrec fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).2.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp encAt_primrec)))

/-- One clause of (U) at a code, with the action index function `act`. -/
def unitTerm (act : ShapeView → ℕ → ℕ → ℕ) (y : VL) (c : ℕ) : List MTok × List MTok :=
  (sumTerms ((List.range y.1.2.2.2.1).map fun i => [(0, y.2.1.2.2.2.1.getD i 0, 0), (4, 0, 0),
      (0, y.2.1.1, 0), (2, 0, 0), (0, act y.1 c i, 0), (3, 0, 0)]), [(1, cdimV y.1 y.2.1.2.2.2.2 c, 0)])

/-- `unitTerm` is primitive recursive in its arguments. -/
theorem unitTerm_primrec {act : ShapeView → ℕ → ℕ → ℕ}
    (hact : Primrec fun x : ShapeView × ℕ × ℕ => act x.1 x.2.1 x.2.2) :
    Primrec fun z : VL × ℕ => unitTerm act z.1 z.2 := by
  have hi : Primrec fun w : (VL × ℕ) × ℕ => w.1.1.2.1.2.2.2.1.getD w.2 0 :=
    Primrec.list_getD 0 |>.comp (vl_basis.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have ha : Primrec fun w : (VL × ℕ) × ℕ => act w.1.1.1 w.1.2 w.2 :=
    Primrec.comp (f := fun x : ShapeView × ℕ × ℕ => act x.1 x.2.1 x.2.2)
      (g := fun w : (VL × ℕ) × ℕ => (w.1.1.1, w.1.2, w.2)) hact
      (Primrec.pair (vl_v.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair (Primrec.snd.comp Primrec.fst)
        Primrec.snd))
  have term : Primrec₂ fun (z : VL × ℕ) (i : ℕ) => ([(0, z.1.2.1.2.2.2.1.getD i 0, 0), (4, 0, 0),
      (0, z.1.2.1.1, 0), (2, 0, 0), (0, act z.1.1 z.2 i, 0), (3, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hi (Primrec.const 0)) (pr_cons (Primrec.const _)
      (pr_cons (pr_tok (Primrec.const 0) (vl_eta.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0))
        (pr_cons (Primrec.const _) (pr_cons (pr_tok (Primrec.const 0) ha (Primrec.const 0))
          (pr_cons (Primrec.const _) pr_nil)))))
  have l := Primrec.list_map (f := fun z : VL × ℕ => List.range z.1.1.2.2.2.1)
    (g := fun z i => ([(0, z.1.2.1.2.2.2.1.getD i 0, 0), (4, 0, 0),
      (0, z.1.2.1.1, 0), (2, 0, 0), (0, act z.1.1 z.2 i, 0), (3, 0, 0)] : List MTok))
    (Primrec.list_range.comp (vl_k.comp Primrec.fst)) term
  have hs := Primrec.comp (f := sumTerms) sumTerms_primrec l
  have hc : Primrec fun z : VL × ℕ => cdimV z.1.1 z.1.2.1.2.2.2.2 z.2 :=
    Primrec.comp (f := fun y : (ShapeView × List (ℕ × ℕ)) × ℕ => cdimV y.1.1 y.1.2 y.2)
      (g := fun z : VL × ℕ => ((z.1.1, z.1.2.1.2.2.2.2), z.2)) cdimV_primrec
      (Primrec.pair (Primrec.pair (vl_v.comp Primrec.fst) (vl_L.comp Primrec.fst)) Primrec.snd)
  exact Primrec.pair hs (pr_cons (pr_tok (Primrec.const 1) hc (Primrec.const 0)) pr_nil)

/-- The unit identities are the left and right unit terms at the reference and at every letter. -/
theorem unitReq_eq (v : ShapeView) (lay : RowsLayout) : unitReq v lay =
    (0 :: lay.1.2.2.2.2.map fun x => x.1).flatMap fun c =>
      [unitTerm vActL (v, lay) c, unitTerm vActR (v, lay) c] := rfl

/-- The function `unitReq` is primitive recursive. -/
theorem unitReq_primrec : Primrec₂ unitReq := by
  have codes : Primrec fun y : VL => 0 :: y.2.1.2.2.2.2.map fun x => x.1 :=
    pr_cons (Primrec.const 0) (Primrec.list_map vl_L (Primrec.fst.comp Primrec.snd).to₂)
  have body : Primrec₂ fun (y : VL) (c : ℕ) => [unitTerm vActL y c, unitTerm vActR y c] :=
    pr_cons (unitTerm_primrec vActL_primrec) (pr_cons (unitTerm_primrec vActR_primrec) pr_nil)
  have h := Primrec.list_flatMap codes body
  exact h.of_eq fun y => (unitReq_eq y.1 y.2).symm

/-- The two clauses (I) of an image. -/
def intwTerm (y : VL) (g : Image) : Ids :=
  [([(0, g.1, 0)] ++ (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 g.2.2.1).1.1 ++ [(2, 0, 0)],
      (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 g.2.2.2).1.1 ++ [(0, g.2.1, 0), (2, 0, 0)]),
    ([(0, g.1, 0), (4, 0, 0)] ++ (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 g.2.2.2).1.1 ++ [(2, 0, 0)],
      (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 g.2.2.1).1.1 ++ [(0, g.2.1, 0), (4, 0, 0), (2, 0, 0)])]

/-- The function `intwTerm` is primitive recursive. -/
theorem intwTerm_primrec : Primrec₂ intwTerm := by
  have JX : Primrec fun z : VL × Image => (encOf z.1.1 z.1.2.1.2.2.2.2 z.1.2.1.1 z.2.2.2.1).1.1 :=
    Primrec.comp (f := fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).1.1)
      (g := fun z : VL × Image => (z.1, z.2.2.2.1)) encJ_primrec
      (Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have JY : Primrec fun z : VL × Image => (encOf z.1.1 z.1.2.1.2.2.2.2 z.1.2.1.1 z.2.2.2.2).1.1 :=
    Primrec.comp (f := fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).1.1)
      (g := fun z : VL × Image => (z.1, z.2.2.2.2)) encJ_primrec
      (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have gs : Primrec fun z : VL × Image => z.2.1 := Primrec.fst.comp Primrec.snd
  have ts : Primrec fun z : VL × Image => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c1 := Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) gs (Primrec.const 0)) pr_nil) JX) (Primrec.const [((2, 0, 0) : MTok)]))
    (Primrec.list_append.comp JY (pr_cons (pr_tok (Primrec.const 0) ts (Primrec.const 0))
      (pr_cons (Primrec.const ((2, 0, 0) : MTok)) pr_nil)))
  have c2 := Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) gs (Primrec.const 0)) (pr_cons (Primrec.const ((4, 0, 0) : MTok)) pr_nil))
      JY) (Primrec.const [((2, 0, 0) : MTok)]))
    (Primrec.list_append.comp JX (pr_cons (pr_tok (Primrec.const 0) ts (Primrec.const 0))
      (pr_cons (Primrec.const ((4, 0, 0) : MTok)) (pr_cons (Primrec.const ((2, 0, 0) : MTok)) pr_nil))))
  have h := pr_cons c1 (pr_cons c2 pr_nil)
  exact h.of_eq fun z => rfl

/-- The function `intwReq` is primitive recursive. -/
theorem intwReq_primrec : Primrec₂ intwReq := by
  have h := Primrec.list_flatMap (f := fun y : VL => y.2.2.2.2.2.1) (g := intwTerm)
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    intwTerm_primrec
  exact h.of_eq fun y => rfl

/-- The clause (T) of a leaf. -/
def leafTerm (y : VL) (x : ℕ × ℕ × List ℕ) : List MTok × List MTok :=
  ([(0, x.2.1, 0)], (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 x.2.2).1.1 ++ [(0, x.1, 0), (2, 0, 0)])

/-- The clause (T) of the decoding slot. -/
def decTerm (y : VL) : List MTok × List MTok :=
  ([(0, y.2.1.2.1, 0)] ++ (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 y.2.2.2.1).1.1 ++ [(2, 0, 0)],
    [(1, (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 y.2.2.2.1).2.1.2.2, 0)])

/-- The function `leafTerm` is primitive recursive. -/
theorem leafTerm_primrec : Primrec₂ leafTerm := by
  have J : Primrec fun z : VL × (ℕ × ℕ × List ℕ) => (encOf z.1.1 z.1.2.1.2.2.2.2 z.1.2.1.1 z.2.2.2).1.1 :=
    Primrec.comp (f := fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).1.1)
      (g := fun z : VL × (ℕ × ℕ × List ℕ) => (z.1, z.2.2.2)) encJ_primrec
      (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.pair (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 0)) pr_nil)
    (Primrec.list_append.comp J (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (pr_cons (Primrec.const ((2, 0, 0) : MTok)) pr_nil)))

/-- The function `decTerm` is primitive recursive. -/
theorem decTerm_primrec : Primrec decTerm := by
  have tgt : Primrec fun y : VL => y.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have J : Primrec fun y : VL => (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 y.2.2.2.1).1.1 :=
    Primrec.comp (f := fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).1.1)
      (g := fun y : VL => (y, y.2.2.2.1)) encJ_primrec (Primrec.pair Primrec.id tgt)
  have N : Primrec fun y : VL => (encOf y.1 y.2.1.2.2.2.2 y.2.1.1 y.2.2.2.1).2.1.2.2 :=
    Primrec.comp (f := fun y : VL × List ℕ => (encOf y.1.1 y.1.2.1.2.2.2.2 y.1.2.1.1 y.2).2.1.2.2)
      (g := fun y : VL => (y, y.2.2.2.1)) encN_primrec (Primrec.pair Primrec.id tgt)
  exact Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) vl_dec (Primrec.const 0)) pr_nil) J) (Primrec.const [((2, 0, 0) : MTok)]))
    (pr_cons (pr_tok (Primrec.const 1) N (Primrec.const 0)) pr_nil)

/-- The function `testReq` is primitive recursive. -/
theorem testReq_primrec : Primrec₂ testReq := by
  have h := pr_cons decTerm_primrec (Primrec.list_map (f := fun y : VL => y.2.2.1) (g := leafTerm)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) leafTerm_primrec)
  exact h.of_eq fun y => rfl

/-- The function `encReq` is primitive recursive. -/
theorem encReq_primrec : Primrec₂ encReq :=
  Primrec.list_append.comp (Primrec.list_append.comp unitReq_primrec intwReq_primrec) testReq_primrec

/-- The function `unitCol` is primitive recursive. -/
theorem unitCol_primrec : Primrec₂ unitCol := by
  have e : Primrec fun z : (ℕ × ℕ) × ℕ =>
      [if z.2 = z.1.2 then NumC.ofCP (CP.int 1) else NumC.ofCP (CP.int 0)] :=
    pr_cons (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)) (Primrec.const _)
      (Primrec.const _)) pr_nil
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) e.to₂

/-- The function `basisOK` is primitive recursive. -/
theorem basisOK_primrec : Primrec₂ basisOK := by
  have h1 : Primrec fun y : VL => decide (y.2.1.2.2.2.1.length = y.1.2.2.2.1) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp vl_basis) vl_k
  have lit : Primrec fun z : VL × ℕ => decide (Encodable.encode ((z.1.1.1.getD (z.1.2.1.2.2.2.1.getD z.2 0)
      (0, 0, none)).2.2) = Encodable.encode (some (unitCol z.1.1.2.2.2.1 z.2))) :=
    Primrec.eq.decide.comp (Primrec.encode.comp (vLit_primrec.comp (Primrec.pair (vl_v.comp Primrec.fst)
        (Primrec.list_getD 0 |>.comp (vl_basis.comp Primrec.fst) Primrec.snd))))
      (Primrec.encode.comp (Primrec.option_some.comp (unitCol_primrec.comp (vl_k.comp Primrec.fst) Primrec.snd)))
  have h2 := primrec_all (f := fun y : VL => List.range y.1.2.2.2.1)
    (q := fun y i => decide (Encodable.encode ((y.1.1.getD (y.2.1.2.2.2.1.getD i 0) (0, 0, none)).2.2) =
      Encodable.encode (some (unitCol y.1.2.2.2.1 i)))) (Primrec.list_range.comp vl_k) lit.to₂
  exact Primrec.and.comp h1 h2

/-- `layoutOK` is primitive recursive as a function of the tuple of its arguments. -/
theorem layoutOK_primrec : Primrec fun x : Pal × VL => layoutOK x.1 x.2.1 x.2.2 := by
  have hv : Primrec fun x : Pal × VL => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : Pal × VL => x.2.2 := Primrec.snd.comp Primrec.snd
  have h3 : Primrec fun x : Pal × VL => (encReq x.2.1 x.2.2).all fun e => memE e x.2.1.2.1 :=
    Primrec.comp (f := fun y : ShapeView × Ids => y.2.all fun e => memE e y.1.2.1)
      (g := fun x : Pal × VL => (x.2.1, encReq x.2.1 x.2.2)) allMem_primrec
      (Primrec.pair hv (encReq_primrec.comp hv hl))
  exact Primrec.and.comp (Primrec.and.comp rowsCore_primrec (basisOK_primrec.comp hv hl)) h3

/-- Reading the field `nsym` of a shape is primitive recursive. -/
theorem Shape.nsym_primrec : Primrec fun s : Shape => s.nsym := by
  unfold Shape.nsym
  exact Primrec.fst.comp Primrec.snd

end CompSpec

/-! ### Computability of the block tokens -/

section TokComp

/-- Reading the field `cdim` of a shape is primitive recursive. -/
theorem Shape.cdim_primrec : Primrec₂ fun (s : Shape) (d : ℕ) => s.cdim d :=
  (Primrec.ite (c := fun x : Shape × ℕ => x.2 = 0) (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Shape.kdim_primrec.comp Primrec.fst)
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.pred.comp Primrec.snd))).of_eq
    fun x => by simp [Shape.cdim, Shape.dim, Shape.dims, Nat.pred_eq_sub_one]

/-- `actLIdx` is primitive recursive as a function of the tuple of its arguments. -/
theorem Shape.actLIdx_primrec : Primrec fun x : Shape × ℕ × ℕ => x.1.actLIdx x.2.1 x.2.2 :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (Shape.actL_primrec.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

/-- `actRIdx` is primitive recursive as a function of the tuple of its arguments. -/
theorem Shape.actRIdx_primrec : Primrec fun x : Shape × ℕ × ℕ => x.1.actRIdx x.2.1 x.2.2 :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (Shape.actR_primrec.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

/-- `sizeId` is primitive recursive as a function of the tuple of its arguments. -/
theorem sizeId_primrec : Primrec fun x : ℕ × ℕ × ℕ => sizeId x.1 x.2.1 x.2.2 :=
  Primrec.pair (pr_cons (pr_tok (Primrec.const 0) Primrec.fst (Primrec.const 0)) pr_nil)
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 1) (Primrec.fst.comp Primrec.snd) (Primrec.const 0)) pr_nil)
      (pr_cons (pr_tok (Primrec.const 0) Primrec.fst (Primrec.const 0)) pr_nil))
      (Primrec.const [((2, 0, 0) : MTok)]))
      (pr_cons (pr_tok (Primrec.const 1) (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) pr_nil))
      (Primrec.const [((2, 0, 0) : MTok)]))

/-- The function `colId` is primitive recursive. -/
theorem colId_primrec : Primrec₂ colId :=
  Primrec.pair (pr_cons (pr_tok (Primrec.const 0) Primrec.fst (Primrec.const 0)) pr_nil)
    (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) Primrec.fst (Primrec.const 0)) pr_nil)
      (pr_cons (pr_tok (Primrec.const 1) Primrec.snd (Primrec.const 0)) pr_nil))
      (Primrec.const [((2, 0, 0) : MTok)]))

/-- The function `actIds` is primitive recursive. -/
theorem actIds_primrec : Primrec₂ actIds := by
  have hcd : Primrec fun z : (Shape × ℕ) × ℕ => z.1.1.cdim z.1.2 :=
    Shape.cdim_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_flatMap (Primrec.list_range.comp (Shape.kdim_primrec.comp Primrec.fst))
    (pr_cons (sizeId_primrec.comp (Primrec.pair (Shape.actLIdx_primrec.comp (Primrec.pair
        (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (Primrec.pair hcd hcd)))
      (pr_cons (sizeId_primrec.comp (Primrec.pair (Shape.actRIdx_primrec.comp (Primrec.pair
        (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (Primrec.pair hcd hcd))) pr_nil)).to₂

/-- `csz` is primitive recursive as a function of the tuple of its arguments. -/
theorem csz_primrec : Primrec fun x : Shape × List ℕ => x.1.csz x.2 := by
  have h := Primrec.list_foldr (f := fun x : Shape × List ℕ => x.2) (g := fun _ => 1)
    (h := fun x p => x.1.cdim p.1 * p.2) Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Shape.cdim_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun x => by rw [Shape.csz, Prog.szL_foldr']

/-- One step of the right fold computing the flat projection: `(tokens, size of the tail, first letter,
nonempty)`. -/
def fpStep (s : Shape) (c : ℕ) (st : List MTok × ℕ × ℕ × Bool) : List MTok × ℕ × ℕ × Bool :=
  bif st.2.2.2 then
    ((projTok s.view c st.2.2.1 ++ [(1, st.2.1, 0)] ++ [(3, 0, 0)]) ++ ([(1, s.cdim c, 0)] ++ st.1 ++ [(3, 0, 0)]) ++
      [(2, 0, 0)], s.cdim st.2.2.1 * st.2.1, c, true)
  else ([(1, s.cdim c, 0)], 1, c, true)

/-- The right fold of the projection step gives the projection program with its sizes. -/
theorem tFP_foldr (s : Shape) : ∀ l : List ℕ,
    l.foldr (fpStep s) ([(1, 1, 0)], 1, 0, false) = (tFP s l, s.csz l.tail, l.headD 0, !l.isEmpty)
  | [] => rfl
  | [c] => by simp [fpStep, tFP, Shape.csz, szL]
  | c :: d :: l => by
    rw [List.foldr_cons, tFP_foldr s (d :: l)]
    simp [fpStep, tFP, Shape.csz, szL]

set_option maxHeartbeats 1000000 in
/-- `tFP` is primitive recursive as a function of the tuple of its arguments. -/
theorem tFP_primrec : Primrec fun x : Shape × List ℕ => tFP x.1 x.2 := by
  have pv : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.1.1.view :=
    view_primrec.comp (Primrec.fst.comp Primrec.fst)
  have pc : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.2.1 := Primrec.fst.comp Primrec.snd
  have pT : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pt : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ph : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have pn : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have pcd : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.1.1.cdim z.2.1 :=
    Shape.cdim_primrec.comp (Primrec.fst.comp Primrec.fst) pc
  have phd : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => z.1.1.cdim z.2.2.2.2.1 :=
    Shape.cdim_primrec.comp (Primrec.fst.comp Primrec.fst) ph
  have pP : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) =>
      projTok z.1.1.view z.2.1 z.2.2.2.2.1 :=
    Primrec.comp (f := fun y : ShapeView × ℕ × ℕ => projTok y.1 y.2.1 y.2.2)
      (g := fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) => (z.1.1.view, z.2.1, z.2.2.2.2.1))
      projTok_primrec (Primrec.pair pv (Primrec.pair pc ph))
  have e1 : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) =>
      ((projTok z.1.1.view z.2.1 z.2.2.2.2.1 ++ [(1, z.2.2.2.1, 0)] ++ [(3, 0, 0)]) ++
        ([(1, z.1.1.cdim z.2.1, 0)] ++ z.2.2.1 ++ [(3, 0, 0)]) ++ [((2, 0, 0) : MTok)]) :=
    Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp pP
        (pr_cons (pr_tok (Primrec.const 1) pt (Primrec.const 0)) pr_nil)) (Primrec.const [((3, 0, 0) : MTok)]))
      (Primrec.list_append.comp (Primrec.list_append.comp
        (pr_cons (pr_tok (Primrec.const 1) pcd (Primrec.const 0)) pr_nil) pT)
        (Primrec.const [((3, 0, 0) : MTok)])))
      (Primrec.const [((2, 0, 0) : MTok)])
  have e2 : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) =>
      (z.1.1.cdim z.2.2.2.2.1 * z.2.2.2.1, z.2.1, true) :=
    Primrec.pair (Primrec.nat_mul.comp phd pt) (Primrec.pair pc (Primrec.const true))
  have e3 : Primrec fun z : (Shape × List ℕ) × ℕ × (List MTok × ℕ × ℕ × Bool) =>
      (([(1, z.1.1.cdim z.2.1, 0)] : List MTok), 1, z.2.1, true) :=
    Primrec.pair (pr_cons (pr_tok (Primrec.const 1) pcd (Primrec.const 0)) pr_nil)
      (Primrec.pair (Primrec.const 1) (Primrec.pair pc (Primrec.const true)))
  have hs : Primrec₂ fun (x : Shape × List ℕ) (p : ℕ × (List MTok × ℕ × ℕ × Bool)) => fpStep x.1 p.1 p.2 :=
    (Primrec.cond pn (Primrec.pair e1 e2) e3).to₂
  have h := Primrec.list_foldr (f := fun x : Shape × List ℕ => x.2) (g := fun _ => (([(1, 1, 0)], 1, 0, false) :
    List MTok × ℕ × ℕ × Bool)) (h := fun x p => fpStep x.1 p.1 p.2) Primrec.snd (Primrec.const _) hs
  refine (Primrec.fst.comp h).of_eq fun x => ?_
  show (x.2.foldr (fpStep x.1) _).1 = _
  rw [tFP_foldr]

/-- One step of the right fold computing the right action on the last letter. -/
def raStep (s : Shape) (i c : ℕ) (st : List MTok × Bool) : List MTok × Bool :=
  bif st.2 then ([(1, s.cdim c, 0)] ++ st.1 ++ [(3, 0, 0)], true) else ([(0, s.actRIdx c i, 0)], true)

/-- The right fold of the right action step gives the right action program. -/
theorem tRact_foldr (s : Shape) (i : ℕ) : ∀ l : List ℕ,
    l.foldr (raStep s i) ([(1, 1, 0)], false) = (tRact s l i, !l.isEmpty)
  | [] => rfl
  | [c] => rfl
  | c :: d :: l => by
    rw [List.foldr_cons, tRact_foldr s i (d :: l)]
    rfl

set_option maxHeartbeats 2000000 in
/-- `tRact` is primitive recursive as a function of the tuple of its arguments. -/
theorem tRact_primrec : Primrec fun x : Shape × List ℕ × ℕ => tRact x.1 x.2.1 x.2.2 := by
  have hs : Primrec₂ fun (x : Shape × List ℕ × ℕ) (p : ℕ × (List MTok × Bool)) => raStep x.1 x.2.2 p.1 p.2 := by
    refine (Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp
          (pr_cons (pr_tok (Primrec.const 1) (Shape.cdim_primrec.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)) pr_nil)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const [((3, 0, 0) : MTok)]))
        (Primrec.const true))
      (Primrec.pair (pr_cons (pr_tok (Primrec.const 0) (Shape.actRIdx_primrec.comp (Primrec.pair
          (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) (Primrec.const 0)) pr_nil)
        (Primrec.const true))).to₂.of_eq fun x p => ?_
    rfl
  have h := Primrec.list_foldr (f := fun x : Shape × List ℕ × ℕ => x.2.1) (g := fun _ => (([(1, 1, 0)], false) :
    List MTok × Bool)) (h := fun x p => raStep x.1 x.2.2 p.1 p.2) (Primrec.fst.comp Primrec.snd) (Primrec.const _) hs
  exact (Primrec.fst.comp h).of_eq fun x => by
    show (x.2.1.foldr (raStep x.1 x.2.2) _).1 = _
    rw [tRact_foldr]

/-- The left action program by cases on the length of the list. -/
theorem tLact_eq (s : Shape) (l : List ℕ) (i : ℕ) : tLact s l i =
    bif decide (l = []) then [(1, 1, 0)] else bif decide (l.tail = []) then [(0, s.actLIdx (l.getD 0 0) i, 0)]
      else [(0, s.actLIdx (l.getD 0 0) i, 0)] ++ [(1, s.csz l.tail, 0)] ++ [(3, 0, 0)] := by
  rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩ <;> rfl

set_option maxHeartbeats 1000000 in
/-- `tLact` is primitive recursive as a function of the tuple of its arguments. -/
theorem tLact_primrec : Primrec fun x : Shape × List ℕ × ℕ => tLact x.1 x.2.1 x.2.2 := by
  have hl : Primrec fun x : Shape × List ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hA : Primrec fun x : Shape × List ℕ × ℕ => x.1.actLIdx (x.2.1.getD 0 0) x.2.2 :=
    Primrec.comp (f := fun y : Shape × ℕ × ℕ => y.1.actLIdx y.2.1 y.2.2)
      (g := fun x : Shape × List ℕ × ℕ => (x.1, x.2.1.getD 0 0, x.2.2)) Shape.actLIdx_primrec
      (Primrec.pair Primrec.fst (Primrec.pair ((Primrec.list_getD 0).comp hl (Primrec.const 0))
        (Primrec.snd.comp Primrec.snd)))
  have hz : Primrec fun x : Shape × List ℕ × ℕ => x.1.csz x.2.1.tail :=
    Primrec.comp (f := fun y : Shape × List ℕ => y.1.csz y.2) (g := fun x : Shape × List ℕ × ℕ => (x.1, x.2.1.tail))
      csz_primrec (Primrec.pair Primrec.fst (Primrec.list_tail.comp hl))
  have h1 : Primrec fun x : Shape × List ℕ × ℕ => ([(0, x.1.actLIdx (x.2.1.getD 0 0) x.2.2, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hA (Primrec.const 0)) pr_nil
  have h2 : Primrec fun x : Shape × List ℕ × ℕ => ([(0, x.1.actLIdx (x.2.1.getD 0 0) x.2.2, 0)] ++
      [(1, x.1.csz x.2.1.tail, 0)] ++ [(3, 0, 0)] : List MTok) :=
    Primrec.list_append.comp (Primrec.list_append.comp h1
      (pr_cons (pr_tok (Primrec.const 1) hz (Primrec.const 0)) pr_nil)) (Primrec.const [((3, 0, 0) : MTok)])
  refine (Primrec.cond (Primrec.eq.decide.comp hl (Primrec.const [])) (Primrec.const [((1, 1, 0) : MTok)])
    (Primrec.cond (Primrec.eq.decide.comp (Primrec.list_tail.comp hl) (Primrec.const [])) h1 h2)).of_eq fun x => ?_
  rw [tLact_eq]

/-- `tLu` is primitive recursive as a function of the tuple of its arguments. -/
theorem tLu_primrec : Primrec fun x : Shape × List ℕ × List ℕ => tLu x.1 x.2.1 x.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × List ℕ => x.1 := Primrec.fst
  have hb : Primrec fun x : Shape × List ℕ × List ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : Shape × List ℕ × List ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have term : Primrec₂ fun (x : Shape × List ℕ × List ℕ) (i : ℕ) => [(0, x.2.1.getD i 0, 0), (4, 0, 0)] ++
      (tLact x.1 x.2.2 i ++ tFP x.1 x.2.2 ++ [(2, 0, 0)]) ++ [((3, 0, 0) : MTok)] :=
    (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) ((Primrec.list_getD 0).comp (hb.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
        (pr_cons (Primrec.const _) pr_nil))
      (Primrec.list_append.comp (Primrec.list_append.comp
        (tLact_primrec.comp (Primrec.pair (hs.comp Primrec.fst) (Primrec.pair (hl.comp Primrec.fst) Primrec.snd)))
        (tFP_primrec.comp (Primrec.pair (hs.comp Primrec.fst) (hl.comp Primrec.fst))))
        (Primrec.const [((2, 0, 0) : MTok)]))) (Primrec.const [((3, 0, 0) : MTok)])).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (sumTerms_primrec.comp
    (Primrec.list_map (Primrec.list_range.comp (Shape.kdim_primrec.comp hs)) term))
    (tFP_primrec.comp (Primrec.pair hs (pr_cons (Primrec.const 0) hl)))) (Primrec.const [((2, 0, 0) : MTok)])

/-- `tRu` is primitive recursive as a function of the tuple of its arguments. -/
theorem tRu_primrec : Primrec fun x : Shape × List ℕ × List ℕ => tRu x.1 x.2.1 x.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × List ℕ => x.1 := Primrec.fst
  have hb : Primrec fun x : Shape × List ℕ × List ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : Shape × List ℕ × List ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have term : Primrec₂ fun (x : Shape × List ℕ × List ℕ) (i : ℕ) => (tRact x.1 x.2.2 i ++ tFP x.1 x.2.2 ++
      [(2, 0, 0)]) ++ ([(0, x.2.1.getD i 0, 0)] ++ [(4, 0, 0)]) ++ [((3, 0, 0) : MTok)] :=
    (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp
        (tRact_primrec.comp (Primrec.pair (hs.comp Primrec.fst) (Primrec.pair (hl.comp Primrec.fst) Primrec.snd)))
        (tFP_primrec.comp (Primrec.pair (hs.comp Primrec.fst) (hl.comp Primrec.fst))))
        (Primrec.const [((2, 0, 0) : MTok)]))
      (Primrec.list_append.comp
        (pr_cons (pr_tok (Primrec.const 0) ((Primrec.list_getD 0).comp (hb.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0)) pr_nil) (Primrec.const [((4, 0, 0) : MTok)])))
      (Primrec.const [((3, 0, 0) : MTok)])).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (sumTerms_primrec.comp
    (Primrec.list_map (Primrec.list_range.comp (Shape.kdim_primrec.comp hs)) term))
    (tFP_primrec.comp (Primrec.pair hs (Primrec.list_append.comp hl (Primrec.const [0])))))
    (Primrec.const [((2, 0, 0) : MTok)])

/-- `tWl` is primitive recursive as a function of the tuple of its arguments. -/
theorem tWl_primrec : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => tWl x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.1 := Primrec.fst
  have hX : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.2.1 := Primrec.fst.comp Primrec.snd
  have hZ : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (tFP_primrec.comp (Primrec.pair hs (Primrec.list_append.comp hX hZ)))
    (Primrec.list_append.comp (Primrec.list_append.comp (tFP_primrec.comp (Primrec.pair hs hX)) hg)
      (Primrec.const [((3, 0, 0) : MTok)]))) (Primrec.const [((2, 0, 0) : MTok)])

/-- `tWr` is primitive recursive as a function of the tuple of its arguments. -/
theorem tWr_primrec : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => tWr x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.1 := Primrec.fst
  have hY : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.2.1 := Primrec.fst.comp Primrec.snd
  have hZ : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec fun x : Shape × List ℕ × List ℕ × List MTok => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (tFP_primrec.comp (Primrec.pair hs (Primrec.list_append.comp hY hZ)))
    (Primrec.list_append.comp (Primrec.list_append.comp hf (tFP_primrec.comp (Primrec.pair hs hZ)))
      (Primrec.const [((3, 0, 0) : MTok)]))) (Primrec.const [((2, 0, 0) : MTok)])

/-- The function `tComp` is primitive recursive. -/
theorem tComp_primrec : Primrec₂ tComp :=
  Primrec.list_append.comp (Primrec.list_append.comp Primrec.snd Primrec.fst) (Primrec.const [((2, 0, 0) : MTok)])

/-- The function `tAdj` is primitive recursive. -/
theorem tAdj_primrec : Primrec tAdj := Primrec.list_append.comp Primrec.id (Primrec.const [((4, 0, 0) : MTok)])

/-- `startT` is primitive recursive as a function of the tuple of its arguments. -/
theorem startT_primrec : Primrec fun x : Shape × List ℕ × List ℕ => startT x.1 x.2.1 x.2.2 :=
  tComp_primrec.comp (tAdj_primrec.comp tLu_primrec)
    (tWr_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.const [0, 0])
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (tAdj_primrec.comp (tRu_primrec.comp
        (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const [0])))))))))

end TokComp


/-! ### Computability of the block checks -/

section CompList

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

/-- A left fold with a computable step is computable. -/
theorem comp_foldl {f : α → List β} {g : α → σ} {h : α → β × σ → σ} (hf : Computable f) (hg : Computable g)
    (hh : Computable₂ h) : Computable fun a => (f a).foldl (fun acc x => h a (x, acc)) (g a) := by
  have hp := SymPlGH.Algorithm.Language.partrec_pfoldl (h := fun a p => Part.some (h a p)) hf hg hh.partrec₂
  exact hp.of_eq fun a => SymPlGH.Algorithm.Language.Expr.pfoldl_some _ (fun x acc => h a (x, acc)) (fun _ _ => rfl) _ _

/-- A left fold appending images is the flat map appended to the start. -/
alias foldl_append_flatMap := SymPlGH.Decision.RealTest.Prog.foldl_append_eq

/-- `List.flatMap` is computable in its arguments. -/
theorem comp_flatMap {f : α → List β} {g : α → β → List σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).flatMap (g a) :=
  (comp_foldl (h := fun a p => p.2 ++ g a p.1) hf (Computable.const [])
    (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a => by
    rw [foldl_append_flatMap]; rfl

/-- `List.map` is computable in its arguments. -/
theorem comp_map {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) :=
  (comp_flatMap hf (Computable.list_cons.comp hg (Computable.const [])).to₂).of_eq fun a => by
    show List.flatMap (fun b => [g a b]) (f a) = _
    induction f a with
    | nil => rfl
    | cons x l ih => simp [ih]

/-- `List.all` is computable in its arguments. -/
theorem comp_all {f : α → List β} {q : α → β → Bool} (hf : Computable f) (hq : Computable₂ q) :
    Computable fun a => (f a).all (q a) :=
  (comp_foldl (h := fun a p => p.2 && q a p.1) hf (Computable.const true)
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hq.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a => by
    rw [SymPlGH.Algorithm.Language.Expr.foldl_and]; simp

end CompList


section BlkComp

/-- Reading the field `dims` of a shape is primitive recursive. -/
theorem Shape.dims_primrec : Primrec fun s : Shape => s.dims := by unfold Shape.dims; exact Primrec.fst
/-- Reading the field `swaps` of a shape is primitive recursive. -/
theorem Shape.swaps_primrec : Primrec fun s : Shape => s.swaps := by
  unfold Shape.swaps; exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
/-- Reading the field `remPass` of a shape is primitive recursive. -/
theorem Shape.remPass_primrec : Primrec fun s : Shape => s.remPass := by
  unfold Shape.remPass; exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
/-- Reading the field `bmaps` of a shape is primitive recursive. -/
theorem Shape.bmaps_primrec : Primrec fun s : Shape => s.bmaps := by
  unfold Shape.bmaps
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
/-- Reading the field `eblocks` of a shape is primitive recursive. -/
theorem Shape.eblocks_primrec : Primrec fun s : Shape => s.eblocks := by
  unfold Shape.eblocks
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp Primrec.snd)))))
/-- Reading the field `queries` of a shape is primitive recursive. -/
theorem Shape.queries_primrec : Primrec fun s : Shape => s.queries := by
  unfold Shape.queries
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))))

/-- Reading the field `nrem` of a shape is primitive recursive. -/
theorem Shape.nrem_primrec : Primrec fun s : Shape => s.nrem :=
  (Primrec.nat_sub.comp (Primrec.list_length.comp Shape.dims_primrec) Shape.nsym_primrec).of_eq fun _ => rfl

/-- The slot list `rl` of the decoded index `odec k` of a shape is primitive recursive in the shape
    and `k`. -/
theorem rlOd_primrec : Primrec fun x : Shape × ℕ => x.1.rl (x.1.odec x.2) := by
  have hc : PrimrecPred fun x : Shape × ℕ => x.2 ≠ 0 ∧ x.2 - 1 < x.1.nrem :=
    PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.nat_lt.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Shape.nrem_primrec.comp Primrec.fst))
  exact (Primrec.ite hc (pr_cons (Primrec.nat_add.comp (Shape.nsym_primrec.comp Primrec.fst) Primrec.snd) pr_nil)
    (Primrec.const [0])).of_eq fun x => (Prog.rl_odec x.1 x.2).symm

/-- `ocode` is primitive recursive as a function of the tuple of its arguments. -/
theorem ocOd_primrec : Primrec fun x : Shape × ℕ => x.1.ocode (x.1.odec x.2) := by
  have hc : PrimrecPred fun x : Shape × ℕ => x.2 ≠ 0 ∧ x.2 - 1 < x.1.nrem :=
    PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.nat_lt.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Shape.nrem_primrec.comp Primrec.fst))
  exact (Primrec.ite hc Primrec.snd (Primrec.const 0)).of_eq fun x => (Prog.ocode_odec' x.1 x.2).symm

/-- The slot list `sl` of the canonical form of a list is computable from the shape and the list. -/
theorem slC_computable : Computable fun x : Shape × List ℕ => x.1.sl (x.1.canonS x.2) := Prog.slT_computable

/-- `Prog.nrm` is computable as a function of the tuple of its arguments. -/
theorem nrmC_computable : Computable fun x : Shape × List ℕ => Prog.nrm x.1 x.2 := Prog.nrm_computable

/-- `blkNl` is computable as a function of the tuple of its arguments. -/
theorem blkNl_computable : Computable fun x : Shape × ℕ × List ℕ => blkNl x.1 x.2.1 x.2.2 := by
  have h1 : Computable fun x : Shape × ℕ × List ℕ => x.1.rl (x.1.odec x.2.1) :=
    Computable.comp (f := fun y : Shape × ℕ => y.1.rl (y.1.odec y.2)) (g := fun x : Shape × ℕ × List ℕ => (x.1, x.2.1))
      rlOd_primrec.to_comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
  have h2 : Computable fun x : Shape × ℕ × List ℕ => x.1.sl (x.1.canonS x.2.2) :=
    Computable.comp (f := fun y : Shape × List ℕ => y.1.sl (y.1.canonS y.2))
      (g := fun x : Shape × ℕ × List ℕ => (x.1, x.2.2)) slC_computable
      (Computable.pair Computable.fst (Computable.snd.comp Computable.snd))
  exact Computable.list_append.comp h1 h2

/-- `Prog.lidxN` is primitive recursive as a function of the tuple of its arguments. -/
theorem lidxN_primrec : Primrec fun x : Shape × ℕ × ℕ => Prog.lidxN x.1 x.2.1 x.2.2 := by
  have hs : Primrec fun x : Shape × ℕ × ℕ => x.1 := Primrec.fst
  have hn : Primrec fun x : Shape × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hc : Primrec fun x : Shape × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  refine (Primrec.ite (Primrec.nat_lt.comp hn (Shape.nsym_primrec.comp hs))
    ((Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (Shape.swaps_primrec.comp hs) hc) hn)
    ((Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (Shape.remPass_primrec.comp hs) hc)
      (Primrec.nat_sub.comp hn (Shape.nsym_primrec.comp hs)))).of_eq fun x => ?_
  simp only [Prog.lidxN, Shape.swapIdx, Shape.passIdx]

/-- `blkCab0` is primitive recursive as a function of the tuple of its arguments. -/
theorem blkCab0_primrec : Primrec fun x : Shape × List ℕ × List ℕ => blkCab0 x.1 x.2.1 x.2.2 :=
  Primrec.pair (Primrec.const [0]) (tComp_primrec.comp tLu_primrec (tAdj_primrec.comp tRu_primrec))

/-- `blkCabNd` is primitive recursive as a function of the tuple of its arguments. -/
theorem blkCabNd_primrec : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) =>
    blkCabNd x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) => x.1 := Primrec.fst
  have hX : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have p1 : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) => x.2.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have p2 : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) => x.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have q1 : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have q2 : Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) × (List ℕ × List MTok) => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have fp : ∀ {l : _ → List ℕ}, Primrec l → Primrec fun x : Shape × List ℕ × (List ℕ × List MTok) ×
      (List ℕ × List MTok) => tFP x.1 (l x) := fun hl => tFP_primrec.comp (Primrec.pair hs hl)
  have ap := @Primrec.list_append
  exact Primrec.pair (ap.comp p1 q1)
    (tComp_primrec.comp (fp (ap.comp p1 (ap.comp q1 hX)))
      (tComp_primrec.comp (tWl_primrec.comp (Primrec.pair hs (Primrec.pair p1 (Primrec.pair (ap.comp hX q1) q2))))
        (tComp_primrec.comp (tAdj_primrec.comp (fp (ap.comp p1 (ap.comp hX q1))))
          (tComp_primrec.comp (tWr_primrec.comp (Primrec.pair hs (Primrec.pair (ap.comp hX p1) (Primrec.pair q1 p2))))
            (fp (ap.comp hX (ap.comp p1 q1)))))))

/-- `blkCabLeaf` is primitive recursive as a function of the tuple of its arguments. -/
theorem blkCabLeaf_primrec : Primrec fun x : (Shape × List ℕ × ℕ) × ℕ =>
    blkCabLeaf x.1.1 x.1.2.1 [x.1.2.2 + 1] (fun c => [(0, Prog.lidxN x.1.1 x.1.2.2 c, 0)]) x.2 := by
  have hs : Primrec fun x : (Shape × List ℕ × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun x : (Shape × List ℕ × ℕ) × ℕ => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun x : (Shape × List ℕ × ℕ) × ℕ => x.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun x : (Shape × List ℕ × ℕ) × ℕ => x.2 := Primrec.snd
  exact (Primrec.ite (Primrec.nat_lt.comp hc (Shape.nsym_primrec.comp hs))
    (Primrec.pair (pr_cons (Primrec.succ.comp hc) pr_nil)
      (pr_cons (pr_tok (Primrec.const 0) (lidxN_primrec.comp (Primrec.pair hs (Primrec.pair hn hc))) (Primrec.const 0))
        pr_nil))
    (blkCab0_primrec.comp (Primrec.pair hs (Primrec.pair hb (pr_cons (Primrec.succ.comp hn) pr_nil))))).of_eq
    fun x => rfl

/-- `blkPl` is computable as a function of the tuple of its arguments. -/
theorem blkPl_computable : Computable fun x : (Shape × List ℕ × ℕ) × List ℕ => blkPl x.1.1 x.1.2.1 x.2 x.1.2.2 := by
  have h := Prog.acata_computable (P := .prod Prog.shapeT (.prod (.list .nat) .nat))
    (B := .prod (.list .nat) (.list Prog.mtokT))
    (fun x : (Shape × List ℕ × ℕ) => blkCab0 x.1 x.2.1 [x.2.2 + 1])
    (blkCab0_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (pr_cons (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) pr_nil)))).to_comp
    (fun x : (Shape × List ℕ × ℕ) × ℕ =>
      blkCabLeaf x.1.1 x.1.2.1 [x.1.2.2 + 1] (fun c => [(0, Prog.lidxN x.1.1 x.1.2.2 c, 0)]) x.2)
    blkCabLeaf_primrec.to_comp
    (fun x : (Shape × List ℕ × ℕ) × (List ℕ × List MTok) × (List ℕ × List MTok) =>
      blkCabNd x.1.1 [x.1.2.2 + 1] x.2.1 x.2.2)
    (blkCabNd_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
      (pr_cons (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) pr_nil) Primrec.snd))).to_comp
  exact (Computable.snd.comp h).of_eq fun x => rfl

/-- `Prog.glLeaf` is primitive recursive as a function of the tuple of its arguments. -/
theorem glLeaf_primrec : Primrec fun x : Shape × ℕ => Prog.glLeaf x.1 x.2 := by
  have hs : Primrec fun x : Shape × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : Shape × ℕ => x.2 := Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const [0])
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) (Shape.nsym_primrec.comp hs))
      (pr_cons hc pr_nil)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hc (Primrec.const 1))
          (Shape.nsym_primrec.comp hs)) (Shape.nrem_primrec.comp hs)) (pr_cons hc pr_nil) (Primrec.const [0])))).of_eq
    fun x => rfl

/-- `gl'` is primitive recursive as a function of the tuple of its arguments. -/
theorem glG_primrec : Primrec fun x : Shape × List ℕ => x.1.gl' (x.1.canonG x.2) := by
  refine (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) (Primrec.const [0])
    (Primrec.list_flatMap Primrec.snd (glLeaf_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
    fun x => (Prog.gl_canonG x.1 x.2).symm

end BlkComp

section BlkComp2

/-- The leaf blocks by cases on the code: the reference, a symmetric letter or a remainder letter. -/
theorem blkLeaf_eq (s : Shape) (bas : List ℕ) (c k : ℕ) (u : List ℕ) : blkLeaf s bas c k u =
    bif decide (c = 0) then [(k, Prog.nrm s u, tRu s bas (blkNl s k u))]
    else bif decide (c - 1 < s.nsym) then
      [(k, [c - 1 + 2] ++ Prog.nrm s u ++ [1],
        tComp (tFP s (s.rl (s.odec k) ++ (s.sl (s.canonS u) ++ [c])))
          (tWl s (s.rl (s.odec k)) ([c] ++ s.sl (s.canonS u)) (blkPl s bas u (c - 1))))]
    else bif decide (c - 1 - s.nsym < s.nrem) then
      (s.eblk (s.ocode (s.odec k)) (c - 1 - s.nsym)).map fun e =>
        (e.1, Prog.nrm s e.2.1 ++ Prog.nrm s u ++ [1],
          tComp (tFP s (s.rl (s.odec k) ++ (s.sl (s.canonS u) ++ [c])))
            (tComp (tWl s (s.rl (s.odec k)) ([c] ++ s.sl (s.canonS u)) (blkPl s bas u (c - 1)))
              (tComp (tAdj (tFP s (s.rl (s.odec k) ++ ([c] ++ s.sl (s.canonS u)))))
                (tComp (tWr s (blkNl s e.1 e.2.1) (s.sl (s.canonS u)) [(0, e.2.2, 0)])
                  (tFP s (s.rl (s.odec e.1) ++ (s.sl (s.canonS e.2.1) ++ s.sl (s.canonS u))))))))
    else [(k, Prog.nrm s u, tRu s bas (blkNl s k u))] := by
  unfold blkLeaf
  by_cases h0 : c = 0
  · simp [h0]
  · by_cases h1 : c - 1 < s.nsym
    · simp [h0, h1]
    · by_cases h2 : c - 1 - s.nsym < s.nrem <;> simp [h0, h1, h2]

/-- The argument of the block length computation. -/
abbrev BlkLArg := (Shape × List ℕ) × ℕ × ℕ × List ℕ

set_option maxHeartbeats 2000000 in
/-- `blkLeaf` is computable as a function of the tuple of its arguments. -/
theorem blkLeaf_computable : Computable fun x : BlkLArg => blkLeaf x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Computable fun x : BlkLArg => x.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun x : BlkLArg => x.1.2 := Computable.snd.comp Computable.fst
  have hc : Computable fun x : BlkLArg => x.2.1 := Computable.fst.comp Computable.snd
  have hk : Computable fun x : BlkLArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hu : Computable fun x : BlkLArg => x.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hnu := nrmC_computable.comp (Computable.pair hs hu)
  have hnl := blkNl_computable.comp (Computable.pair hs (Computable.pair hk hu))
  have hA := Computable.list_cons.comp (Computable.pair hk (Computable.pair hnu
    (tRu_primrec.to_comp.comp (Computable.pair hs (Computable.pair hb hnl))))) (Computable.const [])
  have hrl := rlOd_primrec.to_comp.comp (Computable.pair hs hk)
  have hsl := slC_computable.comp (Computable.pair hs hu)
  have hc1 := Primrec.nat_sub.to_comp.comp hc (Computable.const 1)
  have hcl : Computable fun x : BlkLArg => [x.2.1] := Computable.list_cons.comp hc (Computable.const [])
  have hpl := blkPl_computable.comp (Computable.pair (Computable.pair hs (Computable.pair hb hc1)) hu)
  have hfp1 := tFP_primrec.to_comp.comp (Computable.pair hs (Computable.list_append.comp hrl
    (Computable.list_append.comp hsl hcl)))
  have hwl := tWl_primrec.to_comp.comp (Computable.pair hs (Computable.pair hrl (Computable.pair
    (Computable.list_append.comp hcl hsl) hpl)))
  have hB := Computable.list_cons.comp (Computable.pair hk (Computable.pair
    (Computable.list_append.comp (Computable.list_append.comp
      (Computable.list_cons.comp (Primrec.nat_add.to_comp.comp hc1 (Computable.const 2)) (Computable.const []))
      hnu) (Computable.const [1]))
    (tComp_primrec.to_comp.comp hfp1 hwl))) (Computable.const [])
  have hfp2 := tFP_primrec.to_comp.comp (Computable.pair hs (Computable.list_append.comp hrl
    (Computable.list_append.comp hcl hsl)))
  have heb := (Primrec.list_getD []).to_comp.comp ((Primrec.list_getD []).to_comp.comp
    (Shape.eblocks_primrec.to_comp.comp hs) (ocOd_primrec.to_comp.comp (Computable.pair hs hk)))
    (Primrec.nat_sub.to_comp.comp hc1 (Shape.nsym_primrec.to_comp.comp hs))
  -- the body over a block `e`
  have es : Computable fun z : BlkLArg × (ℕ × List ℕ × ℕ) => z.1.1.1 := hs.comp Computable.fst
  have eu : Computable fun z : BlkLArg × (ℕ × List ℕ × ℕ) => z.1.2.2.2 := hu.comp Computable.fst
  have e1 : Computable fun z : BlkLArg × (ℕ × List ℕ × ℕ) => z.2.1 := Computable.fst.comp Computable.snd
  have e2 : Computable fun z : BlkLArg × (ℕ × List ℕ × ℕ) => z.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have e3 : Computable fun z : BlkLArg × (ℕ × List ℕ × ℕ) => z.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have ene := nrmC_computable.comp (Computable.pair es e2)
  have enl := blkNl_computable.comp (Computable.pair es (Computable.pair e1 e2))
  have ewr := tWr_primrec.to_comp.comp (Computable.pair es (Computable.pair enl (Computable.pair (hsl.comp Computable.fst)
    (Computable.list_cons.comp (Computable.pair (Computable.const 0) (Computable.pair e3 (Computable.const 0)))
      (Computable.const [])))))
  have efp := tFP_primrec.to_comp.comp (Computable.pair es (Computable.list_append.comp
    (rlOd_primrec.to_comp.comp (Computable.pair es e1))
    (Computable.list_append.comp (slC_computable.comp (Computable.pair es e2)) (hsl.comp Computable.fst))))
  have ebody := Computable.pair e1 (Computable.pair
    (Computable.list_append.comp (Computable.list_append.comp ene (hnu.comp Computable.fst)) (Computable.const [1]))
    (tComp_primrec.to_comp.comp (hfp1.comp Computable.fst) (tComp_primrec.to_comp.comp (hwl.comp Computable.fst)
      (tComp_primrec.to_comp.comp (tAdj_primrec.to_comp.comp (hfp2.comp Computable.fst))
        (tComp_primrec.to_comp.comp ewr efp)))))
  have hC := comp_map heb ebody.to₂
  have c0 := (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).to_comp.comp hc
  have c1 := Primrec.nat_lt.decide.to_comp.comp hc1 (Shape.nsym_primrec.to_comp.comp hs)
  have c2 := Primrec.nat_lt.decide.to_comp.comp (Primrec.nat_sub.to_comp.comp hc1 (Shape.nsym_primrec.to_comp.comp hs))
    (Shape.nrem_primrec.to_comp.comp hs)
  have h := Computable.cond c0 hA (Computable.cond c1 hB (Computable.cond c2 hC hA))
  exact h.of_eq fun x => (blkLeaf_eq _ _ _ _ _).symm

end BlkComp2

section BlkComp3

/-- The argument of the block step computation. -/
abbrev BlkSArg := ((Shape × List ℕ) × ℕ × List ℕ) × BlkD

set_option maxHeartbeats 1000000 in
/-- `blkStep` is computable as a function of the tuple of its arguments. -/
theorem blkStep_computable : Computable fun x : BlkSArg => blkStep x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2 := by
  have hs : Computable fun x : BlkSArg => x.1.1.1 := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hb : Computable fun x : BlkSArg => x.1.1.2 := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hc : Computable fun x : BlkSArg => x.1.2.1 := Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hr : Computable fun x : BlkSArg => x.1.2.2 := Computable.snd.comp (Computable.snd.comp Computable.fst)
  have t1 : Computable fun x : BlkSArg => x.2.1 := Computable.fst.comp Computable.snd
  have t2 : Computable fun x : BlkSArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have t3 : Computable fun x : BlkSArg => x.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hL := blkLeaf_computable.comp (Computable.pair (Computable.pair hs hb) (Computable.pair hc (Computable.pair t1 t2)))
  have hg := glG_primrec.to_comp.comp (Computable.pair hs hr)
  have hgl := glLeaf_primrec.to_comp.comp (Computable.pair hs hc)
  have hnt := blkNl_computable.comp (Computable.pair hs (Computable.pair t1 t2))
  have hfp := tAdj_primrec.to_comp.comp (tFP_primrec.to_comp.comp (Computable.pair hs
    (Computable.list_append.comp hnt (Computable.list_append.comp hgl hg))))
  have p1 : Computable fun z : BlkSArg × BlkD => z.2.1 := Computable.fst.comp Computable.snd
  have p2 : Computable fun z : BlkSArg × BlkD => z.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have p3 : Computable fun z : BlkSArg × BlkD => z.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have pnl := blkNl_computable.comp (Computable.pair (hs.comp Computable.fst) (Computable.pair p1 p2))
  have pwr := tWr_primrec.to_comp.comp (Computable.pair (hs.comp Computable.fst) (Computable.pair pnl
    (Computable.pair (hg.comp Computable.fst) p3)))
  have body := Computable.pair p1 (Computable.pair p2
    (Computable.list_append.comp (Computable.list_append.comp (Computable.list_append.comp
      (Computable.list_append.comp pwr (Computable.const [((2, 0, 0) : MTok)])) (hfp.comp Computable.fst))
      (Computable.const [((2, 0, 0) : MTok)])) (t3.comp Computable.fst)))
  exact (comp_map hL body.to₂).of_eq fun x => rfl

/-- The argument of the final block computation. -/
abbrev BlkFArg := ((Shape × List ℕ) × ℕ) × BlkD

/-- `blkFinal` is computable as a function of the tuple of its arguments. -/
theorem blkFinal_computable : Computable fun x : BlkFArg => blkFinal x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  have hs : Computable fun x : BlkFArg => x.1.1.1 := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hb : Computable fun x : BlkFArg => x.1.1.2 := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hc : Computable fun x : BlkFArg => x.1.2 := Computable.snd.comp Computable.fst
  have t1 : Computable fun x : BlkFArg => x.2.1 := Computable.fst.comp Computable.snd
  have t2 : Computable fun x : BlkFArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have t3 : Computable fun x : BlkFArg => x.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hL := blkLeaf_computable.comp (Computable.pair (Computable.pair hs hb) (Computable.pair hc (Computable.pair t1 t2)))
  have body := Computable.pair (Computable.fst.comp (Computable.snd : Computable fun z : BlkFArg × BlkD => z.2))
    (Computable.pair (Computable.fst.comp (Computable.snd.comp (Computable.snd : Computable fun z : BlkFArg × BlkD => z.2)))
      (Computable.list_append.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.snd : Computable fun z : BlkFArg × BlkD => z.2))) (t3.comp Computable.fst)))
  exact (comp_map hL body.to₂).of_eq fun x => rfl

/-- The forward pass of the encoding blocks of a nonempty list is the fold of the steps over its
    initial pairs followed by the final step. -/
theorem blkPass_fold (s : Shape) (bas : List ℕ) : ∀ (l : List ℕ) (ts : List BlkD), l ≠ [] →
    blkPass s bas l ts = ((Prog.pairsInit l).foldl (fun ts p => ts.flatMap (blkStep s bas p.1 p.2)) ts).flatMap
      (blkFinal s bas (Prog.lastL l))
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | c :: d :: l, ts, _ => by
    rw [blkPass, blkPass_fold s bas (d :: l) _ (by simp), Prog.pairsInit, List.foldl_cons]
    rfl

/-- The function `Prog.pairsInit` is primitive recursive. -/
theorem pairsInit_primrec : Primrec Prog.pairsInit := by
  have h := Primrec.list_foldr (f := fun l : List ℕ => l) (g := fun _ => (([], []) : List ℕ × List (ℕ × List ℕ)))
    (h := fun _ p => (p.1 :: p.2.1, if p.2.1 = [] then p.2.2 else (p.1, p.2.1) :: p.2.2)) Primrec.id (Primrec.const _)
    (Primrec.pair (pr_cons (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (pr_cons (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  exact (Primrec.snd.comp h).of_eq fun l => congrArg Prod.snd (Prog.foldr_pairsInit l)

/-- The function `Prog.lastL` is primitive recursive. -/
theorem lastL_primrec : Primrec Prog.lastL :=
  (Primrec.list_foldl (f := fun l : List ℕ => l) (g := fun _ => 0) (h := fun _ p => p.2) Primrec.id
    (Primrec.const 0) (Primrec.snd.comp Primrec.snd).to₂).of_eq fun _ => rfl

/-- The argument of the block pass computation. -/
abbrev BlkPArg := (Shape × List ℕ) × List ℕ × List BlkD

set_option maxHeartbeats 1000000 in
/-- `blkPass` is computable as a function of the tuple of its arguments. -/
theorem blkPass_computable : Computable fun x : BlkPArg => blkPass x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hs : Computable fun x : BlkPArg => x.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun x : BlkPArg => x.1.2 := Computable.snd.comp Computable.fst
  have hl : Computable fun x : BlkPArg => x.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun x : BlkPArg => x.2.2 := Computable.snd.comp Computable.snd
  -- the base case
  have b1 : Computable fun z : BlkPArg × BlkD => z.2.1 := Computable.fst.comp Computable.snd
  have b2 : Computable fun z : BlkPArg × BlkD => z.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have b3 : Computable fun z : BlkPArg × BlkD => z.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have bbody := Computable.pair b1 (Computable.pair (nrmC_computable.comp (Computable.pair (hs.comp Computable.fst) b2))
    (Computable.list_append.comp (tRu_primrec.to_comp.comp (Computable.pair (hs.comp Computable.fst)
      (Computable.pair (hb.comp Computable.fst)
        (blkNl_computable.comp (Computable.pair (hs.comp Computable.fst) (Computable.pair b1 b2)))))) b3))
  have hbase := comp_map ht bbody.to₂
  -- the steps
  have sstep : Computable₂ fun (x : BlkPArg) (q : (ℕ × List ℕ) × List BlkD) =>
      q.2.flatMap (blkStep x.1.1 x.1.2 q.1.1 q.1.2) := by
    have hq2 : Computable fun z : BlkPArg × ((ℕ × List ℕ) × List BlkD) => z.2.2 := Computable.snd.comp Computable.snd
    have zx : Computable fun w : (BlkPArg × ((ℕ × List ℕ) × List BlkD)) × BlkD => w.1.1 :=
      Computable.fst.comp Computable.fst
    have zq : Computable fun w : (BlkPArg × ((ℕ × List ℕ) × List BlkD)) × BlkD => w.1.2 :=
      Computable.snd.comp Computable.fst
    have zt : Computable fun w : (BlkPArg × ((ℕ × List ℕ) × List BlkD)) × BlkD => w.2 := Computable.snd
    have sb := blkStep_computable.comp (Computable.pair (Computable.pair
      (Computable.pair (hs.comp zx) (hb.comp zx))
      (Computable.pair (Computable.fst.comp (Computable.fst.comp zq)) (Computable.snd.comp (Computable.fst.comp zq)))) zt)
    exact (comp_flatMap hq2 sb.to₂).to₂
  have hfold := comp_foldl (pairsInit_primrec.to_comp.comp hl) ht sstep
  have hfin := blkFinal_computable.comp (Computable.pair (Computable.pair
    (Computable.pair (hs.comp Computable.fst) (hb.comp Computable.fst))
    (lastL_primrec.to_comp.comp (hl.comp Computable.fst))) Computable.snd)
  have hrest := comp_flatMap hfold hfin.to₂
  have h := Computable.cond ((Primrec.eq.decide.comp Primrec.id (Primrec.const [])).to_comp.comp hl) hbase hrest
  refine h.of_eq fun x => ?_
  obtain ⟨⟨s, b⟩, l, ts⟩ := x
  rcases l with _ | ⟨c, l⟩
  · rfl
  · rw [blkPass_fold _ _ _ _ (List.cons_ne_nil _ _)]
    rfl

set_option maxHeartbeats 1000000 in
/-- `encBlocks` is computable as a function of the tuple of its arguments. -/
theorem encBlocks_computable : Computable fun x : (Shape × List ℕ) × List ℕ => encBlocks x.1.1 x.1.2 x.2 := by
  have hs : Computable fun x : (Shape × List ℕ) × List ℕ => x.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun x : (Shape × List ℕ) × List ℕ => x.1.2 := Computable.snd.comp Computable.fst
  have hl : Computable fun x : (Shape × List ℕ) × List ℕ => x.2 := Computable.snd
  have hp := blkPass_computable.comp (Computable.pair (Computable.pair hs hb)
    (Computable.pair hl (Computable.const ([(0, [0], [])] : List BlkD))))
  have hst := startT_primrec.to_comp.comp (Computable.pair hs (Computable.pair hb
    (glG_primrec.to_comp.comp (Computable.pair hs hl))))
  have body := Computable.pair (Computable.fst.comp (Computable.snd : Computable fun z : ((Shape × List ℕ) × List ℕ) ×
      BlkD => z.2))
    (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (tComp_primrec.to_comp.comp (hst.comp Computable.fst) (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  exact (comp_map hp body.to₂).of_eq fun x => rfl

end BlkComp3

section BlkComp4

/-- A left fold that indexes the entries gives the indexed list. -/
theorem zipIdx_foldl {γ : Type} : ∀ (l : List γ) (acc : List (γ × ℕ)) (n : ℕ),
    l.foldl (fun a x => (a.1 ++ [(x, a.2)], a.2 + 1)) (acc, n) = (acc ++ l.zipIdx n, n + l.length)
  | [], acc, n => by simp
  | x :: l, acc, n => by
    rw [List.foldl_cons, zipIdx_foldl l, List.zipIdx_cons, List.length_cons]
    simp only [List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
    omega

/-- `List.zipIdx` is computable in its arguments. -/
theorem comp_zipIdx {α γ : Type} [Primcodable α] [Primcodable γ] {f : α → List γ} (hf : Computable f) :
    Computable fun a => (f a).zipIdx := by
  have z1 : Computable fun z : α × (γ × (List (γ × ℕ) × ℕ)) => z.2.1 := Computable.fst.comp Computable.snd
  have z2 : Computable fun z : α × (γ × (List (γ × ℕ) × ℕ)) => z.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have z3 : Computable fun z : α × (γ × (List (γ × ℕ) × ℕ)) => z.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hh := Computable.pair (Computable.list_append.comp z2
    (Computable.list_cons.comp (Computable.pair z1 z3) (Computable.const [])))
    (Primrec.succ.to_comp.comp z3)
  have h := comp_foldl hf (Computable.const (([], 0) : List (γ × ℕ) × ℕ)) hh.to₂
  refine (Computable.fst.comp h).of_eq fun a => ?_
  show ((f a).foldl (fun a x => (a.1 ++ [(x, a.2)], a.2 + 1)) ([], 0)).1 = _
  rw [zipIdx_foldl]; simp

/-- Taking the component `.1.2.2.2.1` of a tuple is primitive recursive. -/
theorem lay_basis : Primrec fun lay : RowsLayout => lay.1.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
/-- Taking the component `.1.2.1` of a tuple is primitive recursive. -/
theorem lay_dec : Primrec fun lay : RowsLayout => lay.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
/-- Taking the component `.2.2.1` of a tuple is primitive recursive. -/
theorem lay_word : Primrec fun lay : RowsLayout => lay.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

set_option maxHeartbeats 1000000 in
/-- `blkReq` is computable as a function of the tuple of its arguments. -/
theorem blkReq_computable : Computable fun x : Shape × RowsLayout => blkReq x.1 x.2 := by
  have hs : Computable fun x : Shape × RowsLayout => x.1 := Computable.fst
  have hb := lay_basis.to_comp.comp (Computable.snd : Computable fun x : Shape × RowsLayout => x.2)
  have hd := lay_dec.to_comp.comp (Computable.snd : Computable fun x : Shape × RowsLayout => x.2)
  have hw := lay_word.to_comp.comp (Computable.snd : Computable fun x : Shape × RowsLayout => x.2)
  have hlv := lay_leaves.to_comp.comp (Computable.snd : Computable fun x : Shape × RowsLayout => x.2)
  -- the leaves
  have yz : Computable fun z : (Shape × RowsLayout) × (ℕ × ℕ × List ℕ) => z.2 := Computable.snd
  have yb := encBlocks_computable.comp (Computable.pair (Computable.pair (hs.comp Computable.fst) (hb.comp Computable.fst))
    (Computable.snd.comp (Computable.snd.comp yz)))
  have yzi := comp_zipIdx yb
  have pb : Computable fun w : ((Shape × RowsLayout) × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ) =>
      (([(0, w.1.2.2.1 + 1 + w.2.2, 0)] : List MTok), tComp [(0, w.1.2.2.1, 0)] w.2.1.2.2) := by
    have r := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.fst : Computable fun w : ((Shape × RowsLayout) × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ) => w.1)))
    have j := Computable.snd.comp (Computable.snd :
      Computable fun w : ((Shape × RowsLayout) × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ) => w.2)
    have T := Computable.snd.comp (Computable.snd.comp (Computable.fst.comp (Computable.snd :
      Computable fun w : ((Shape × RowsLayout) × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ) => w.2)))
    exact Computable.pair (Computable.list_cons.comp (Computable.pair (Computable.const 0)
        (Computable.pair (Primrec.nat_add.to_comp.comp (Primrec.succ.to_comp.comp r) j) (Computable.const 0)))
        (Computable.const []))
      (tComp_primrec.to_comp.comp
        (Computable.list_cons.comp (Computable.pair (Computable.const 0) (Computable.pair r (Computable.const 0)))
          (Computable.const [])) T)
  have ysz := sizeId_primrec.to_comp.comp (Computable.pair (Computable.fst.comp (Computable.snd.comp yz))
    (Computable.pair (csz_primrec.to_comp.comp (Computable.pair (hs.comp Computable.fst)
      (glG_primrec.to_comp.comp (Computable.pair (hs.comp Computable.fst) (Computable.snd.comp (Computable.snd.comp yz))))))
      (Computable.const 1)))
  have part1 := comp_flatMap hlv (Computable.list_cons.comp ysz (comp_map yzi pb.to₂)).to₂
  -- the tested word
  have qb := encBlocks_computable.comp (Computable.pair (Computable.pair hs hb) hw)
  have qzi := comp_zipIdx qb
  have qq : Computable fun w : (Shape × RowsLayout) × (BlkD × ℕ) =>
      (([(0, w.1.2.1.2.1 + 1 + w.2.2, 0)] : List MTok), tComp (tAdj w.2.1.2.2) [(0, w.1.2.1.2.1, 0)]) := by
    have l := hd.comp (Computable.fst : Computable fun w : (Shape × RowsLayout) × (BlkD × ℕ) => w.1)
    have k := Computable.snd.comp (Computable.snd : Computable fun w : (Shape × RowsLayout) × (BlkD × ℕ) => w.2)
    have T := Computable.snd.comp (Computable.snd.comp (Computable.fst.comp
      (Computable.snd : Computable fun w : (Shape × RowsLayout) × (BlkD × ℕ) => w.2)))
    exact Computable.pair (Computable.list_cons.comp (Computable.pair (Computable.const 0)
        (Computable.pair (Primrec.nat_add.to_comp.comp (Primrec.succ.to_comp.comp l) k) (Computable.const 0)))
        (Computable.const []))
      (tComp_primrec.to_comp.comp (tAdj_primrec.to_comp.comp T)
        (Computable.list_cons.comp (Computable.pair (Computable.const 0) (Computable.pair l (Computable.const 0)))
          (Computable.const [])))
  have qcol := colId_primrec.to_comp.comp hd (csz_primrec.to_comp.comp (Computable.pair hs
    (glG_primrec.to_comp.comp (Computable.pair hs hw))))
  have part2 := Computable.list_cons.comp qcol (comp_map qzi qq.to₂)
  exact (Computable.list_append.comp part1 part2).of_eq fun x => rfl

/-- `sizeReq` is primitive recursive as a function of the tuple of its arguments. -/
theorem sizeReq_primrec : Primrec fun x : Shape × RowsLayout => sizeReq x.1 x.2 := by
  have hs : Primrec fun x : Shape × RowsLayout => x.1 := Primrec.fst
  have hb := lay_basis.comp (Primrec.snd : Primrec fun x : Shape × RowsLayout => x.2)
  exact Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp (Shape.kdim_primrec.comp hs))
      (sizeId_primrec.comp (Primrec.pair ((Primrec.list_getD 0).comp (hb.comp Primrec.fst) Primrec.snd)
        (Primrec.pair (Shape.kdim_primrec.comp (hs.comp Primrec.fst)) (Primrec.const 1)))).to₂)
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Shape.dims_primrec.comp hs)))) (actIds_primrec.comp (hs.comp Primrec.fst) Primrec.snd).to₂)

/-- The argument of the block table computation. -/
abbrev BlkTArg := (Shape × RowsLayout) × List ((ℕ × ℕ) × (ℕ × ℕ))

set_option maxHeartbeats 1000000 in
/-- `testsAtFn` is computable as a function of the tuple of its arguments. -/
theorem testsAtFn_computable : Computable fun x : BlkTArg => testsAtFn x.1.1 x.1.2 x.2 := by
  have hs : Computable fun x : BlkTArg => x.1.1 := Computable.fst.comp Computable.fst
  have hl : Computable fun x : BlkTArg => x.1.2 := Computable.snd.comp Computable.fst
  have hb := lay_basis.to_comp.comp hl
  have hd := lay_dec.to_comp.comp hl
  have hw := lay_word.to_comp.comp hl
  have hlv := lay_leaves.to_comp.comp hl
  have qzi := comp_zipIdx (encBlocks_computable.comp (Computable.pair (Computable.pair hs hb) hw))
  -- inner: over (x, y), p, q
  have yb := encBlocks_computable.comp (Computable.pair (Computable.pair
    (hs.comp (Computable.fst : Computable fun z : BlkTArg × (ℕ × ℕ × List ℕ) => z.1))
    (hb.comp (Computable.fst : Computable fun z : BlkTArg × (ℕ × ℕ × List ℕ) => z.1)))
    (Computable.snd.comp (Computable.snd.comp (Computable.snd : Computable fun z : BlkTArg × (ℕ × ℕ × List ℕ) => z.2))))
  have yzi := comp_zipIdx yb
  have body : Computable fun w : ((BlkTArg × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ)) × (BlkD × ℕ) =>
      ((((w.1.2.1.1, w.1.2.1.2.1), (w.2.1.1, w.2.1.2.1)), (w.1.1.2.2.1 + 1 + w.1.2.2,
        w.1.1.1.1.2.1.2.1 + 1 + w.2.2), ((1, 1), w.1.1.1.2)) : TestSpec) := by
    have P := Computable.snd.comp (Computable.fst :
      Computable fun w : ((BlkTArg × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ)) × (BlkD × ℕ) => w.1)
    have Q := (Computable.snd : Computable fun w : ((BlkTArg × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ)) × (BlkD × ℕ) => w.2)
    have Y := Computable.snd.comp (Computable.fst.comp (Computable.fst :
      Computable fun w : ((BlkTArg × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ)) × (BlkD × ℕ) => w.1))
    have X := Computable.fst.comp (Computable.fst.comp (Computable.fst :
      Computable fun w : ((BlkTArg × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ)) × (BlkD × ℕ) => w.1))
    exact Computable.pair (Computable.pair
        (Computable.pair (Computable.fst.comp (Computable.fst.comp P))
          (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp P))))
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Q))
          (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Q)))))
      (Computable.pair (Computable.pair
          (Primrec.nat_add.to_comp.comp (Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp Y)))
            (Computable.snd.comp P))
          (Primrec.nat_add.to_comp.comp (Primrec.succ.to_comp.comp (hd.comp X)) (Computable.snd.comp Q)))
        (Computable.pair (Computable.const (1, 1)) (Computable.snd.comp X)))
  have inner := comp_map (qzi.comp (Computable.fst.comp (Computable.fst :
    Computable fun w : (BlkTArg × (ℕ × ℕ × List ℕ)) × (BlkD × ℕ) => w.1))) body.to₂
  have mid := comp_flatMap yzi inner.to₂
  exact (comp_flatMap hlv mid.to₂).of_eq fun x => rfl

/-- `qHas` is computable as a function of the tuple of its arguments. -/
theorem qHas_computable : Computable fun x : Shape × List ℕ × List ℕ => qHas x.1 x.2.1 x.2.2 := by
  have hs : Computable fun x : Shape × List ℕ × List ℕ => x.1 := Computable.fst
  have zs : Computable fun z : (Shape × List ℕ × List ℕ) × (List ℕ × List ℕ × List (List ℕ)) => z.1.1 :=
    Computable.fst.comp Computable.fst
  have zu : Computable fun z : (Shape × List ℕ × List ℕ) × (List ℕ × List ℕ × List (List ℕ)) => z.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have zv : Computable fun z : (Shape × List ℕ × List ℕ) × (List ℕ × List ℕ × List (List ℕ)) => z.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have ze1 : Computable fun z : (Shape × List ℕ × List ℕ) × (List ℕ × List ℕ × List (List ℕ)) => z.2.1 :=
    Computable.fst.comp Computable.snd
  have ze2 : Computable fun z : (Shape × List ℕ × List ℕ) × (List ℕ × List ℕ × List (List ℕ)) => z.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have a1 := nrmC_computable.comp (Computable.pair zs ze1)
  have a2 := nrmC_computable.comp (Computable.pair zs zu)
  have a3 := nrmC_computable.comp (Computable.pair zs ze2)
  have q := Primrec.not.to_comp.comp (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp a1 a2)
    (Primrec.eq.decide.to_comp.comp a3 zv))
  have h := Primrec.not.to_comp.comp (comp_all (Shape.queries_primrec.to_comp.comp hs) q.to₂)
  refine h.of_eq fun x => ?_
  simp [qHas, List.all_eq_not_any_not]

/-- `ocN` is primitive recursive as a function of the tuple of its arguments. -/
theorem ocN_primrec : Primrec fun x : Shape × ℕ => ocN x.1 x.2 := by
  have hc : PrimrecPred fun x : Shape × ℕ => x.2 ≠ 0 ∧ x.2 - 1 < x.1.nrem :=
    PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.nat_lt.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Shape.nrem_primrec.comp Primrec.fst))
  exact (Primrec.ite hc Primrec.snd (Primrec.const 0)).of_eq fun x => rfl

/-- The argument of the block word computation. -/
abbrev BlkWArg := Shape × (ℕ × List ℕ) × (ℕ × List ℕ)

/-- `queriesPresent` is computable as a function of the tuple of its arguments. -/
theorem queriesPresent_computable : Computable fun x : BlkWArg => queriesPresent x.1 x.2 := by
  have hs : Computable fun x : BlkWArg => x.1 := Computable.fst
  have k1 : Computable fun x : BlkWArg => x.2.1.1 := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have u1 : Computable fun x : BlkWArg => x.2.1.2 := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have k2 : Computable fun x : BlkWArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have u2 : Computable fun x : BlkWArg => x.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have o1 := ocN_primrec.to_comp.comp (Computable.pair hs k1)
  have o2 := ocN_primrec.to_comp.comp (Computable.pair hs k2)
  have n2 := nrmC_computable.comp (Computable.pair hs u2)
  have zx : Computable fun z : BlkWArg × (ℕ × ℕ × List ℕ × ℕ) => z.1 := Computable.fst
  have zb1 : Computable fun z : BlkWArg × (ℕ × ℕ × List ℕ × ℕ) => z.2.1 := Computable.fst.comp Computable.snd
  have zb2 : Computable fun z : BlkWArg × (ℕ × ℕ × List ℕ × ℕ) => z.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have zb3 : Computable fun z : BlkWArg × (ℕ × ℕ × List ℕ × ℕ) => z.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have bn := nrmC_computable.comp (Computable.pair (hs.comp zx) zb3)
  have bv := Computable.list_append.comp (Computable.list_append.comp bn (n2.comp zx)) (Computable.const [1])
  have bh := qHas_computable.comp (Computable.pair (hs.comp zx) (Computable.pair (u1.comp zx) bv))
  have bc := Primrec.not.to_comp.comp (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp zb1 (o1.comp zx))
    (Primrec.eq.decide.to_comp.comp zb2 (o2.comp zx)))
  have bq := Primrec.or.to_comp.comp bc bh
  have h1 := comp_all (Shape.bmaps_primrec.to_comp.comp hs) bq.to₂
  have v2 := Computable.list_append.comp (Computable.list_append.comp (Computable.const [0]) n2) (Computable.const [1])
  have h2 := Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp o1 o2))
    (qHas_computable.comp (Computable.pair hs (Computable.pair u1 v2)))
  exact (Primrec.and.to_comp.comp h1 h2).of_eq fun x => rfl

set_option maxHeartbeats 1000000 in
/-- The function `blkOK` is computable. -/
theorem blkOK_computable : Computable₂ blkOK := by
  have hs : Computable fun x : Shape × RowsLayout => x.1 := Computable.fst
  have hl : Computable fun x : Shape × RowsLayout => x.2 := Computable.snd
  have c1 := Shape.univB_computable.comp hs
  have c2 := (Prog.symOKb_computable : Computable Shape.symOKb).comp hs
  have c3 := (Primrec.nat_lt.decide.comp (Primrec.const 0) (Shape.kdim_primrec.comp Primrec.fst)).to_comp
    (α := Shape × RowsLayout)
  have c4 := (Primrec.nat_le.decide.comp (Shape.nsym_primrec.comp Primrec.fst)
    (Primrec.list_length.comp (Shape.dims_primrec.comp Primrec.fst))).to_comp (α := Shape × RowsLayout)
  have hreq := Computable.list_append.comp blkReq_computable sizeReq_primrec.to_comp
  have c5 := comp_all hreq (primrec_memE Primrec.snd (Shape.extra_primrec.comp (Primrec.fst.comp Primrec.fst))).to_comp.to₂
  have ht := testsAtFn_computable.comp (Computable.pair (Computable.pair hs hl) (Computable.const []))
  have c6 := comp_all ht (queriesPresent_computable.comp (Computable.pair (hs.comp Computable.fst)
    (Computable.fst.comp Computable.snd))).to₂
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp c1 c2) c3) c4) c5) c6).of_eq fun x => rfl

end BlkComp4


/-! ### Computability of the validity and the tests -/

section ValidComp

/-- `rowsValidAt` is computable as a function of the tuple of its arguments. -/
theorem rowsValidAt_computable (D : RowsData) : Computable fun x : (SheetCode × Shape) × RowsLayout =>
    rowsValidAt D x.1.1 x.1.2 x.2 := by
  have hcore : Computable fun x : (SheetCode × Shape) × RowsLayout => layoutOK (D.pal x.1.1) x.1.2.view x.2 :=
    Computable.comp (f := fun y : Pal × VL => layoutOK y.1 y.2.1 y.2.2)
      (g := fun x : (SheetCode × Shape) × RowsLayout => (D.pal x.1.1, x.1.2.view, x.2)) layoutOK_primrec.to_comp
      (Computable.pair (D.pal_computable.comp (Computable.fst.comp Computable.fst))
        (Computable.pair (view_primrec.to_comp.comp (Computable.snd.comp Computable.fst)) Computable.snd))
  have hm : Computable fun x : (SheetCode × Shape) × RowsLayout => D.more x.1.1 x.1.2 x.2 :=
    Computable.comp (f := fun y : SheetCode × Shape × RowsLayout => D.more y.1 y.2.1 y.2.2)
      (g := fun x : (SheetCode × Shape) × RowsLayout => (x.1.1, x.1.2, x.2)) D.more_computable
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
  have hall : Computable fun x : (SheetCode × Shape) × RowsLayout =>
      (D.more x.1.1 x.1.2 x.2).all fun e => memE e x.1.2.view.2.1 :=
    Computable.comp (f := fun y : ShapeView × Ids => y.2.all fun e => memE e y.1.2.1)
      (g := fun x : (SheetCode × Shape) × RowsLayout => (x.1.2.view, D.more x.1.1 x.1.2 x.2))
      allMem_primrec.to_comp (Computable.pair (view_primrec.to_comp.comp (Computable.snd.comp Computable.fst)) hm)
  have hblk : Computable fun x : (SheetCode × Shape) × RowsLayout => blkOK x.1.2 x.2 :=
    blkOK_computable.comp (Computable.snd.comp Computable.fst) Computable.snd
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hcore hblk) hall

/-- **The validity test is computable.** -/
theorem rowsValid_computable (D : RowsData) : Computable₂ (rowsValid D) := by
  have h := Computable.option_casesOn ((Shape.layout_computable RowsLayout).comp Computable.snd)
    (Computable.const false) (rowsValidAt_computable D).to₂
  refine h.of_eq fun x => ?_
  unfold rowsValid
  rcases x.2.layout RowsLayout <;> rfl

/-- `rowsTests` is computable as a function of the tuple of its arguments. -/
theorem rowsTests_computable (D : RowsData) : Computable₂ (rowsTests D) := by
  have hat : Computable fun x : (SheetCode × Shape) × RowsLayout => rowsTestsAt D x.1.1 x.1.2 x.2 :=
    Computable.comp (f := fun y : (Shape × RowsLayout) × List ((ℕ × ℕ) × (ℕ × ℕ)) => testsAtFn y.1.1 y.1.2 y.2)
      (g := fun x : (SheetCode × Shape) × RowsLayout => ((x.1.2, x.2), D.pairs x.1.1)) testsAtFn_computable
      (Computable.pair (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
        (D.pairs_computable.comp (Computable.fst.comp Computable.fst)))
  have h := Computable.option_casesOn ((Shape.layout_computable RowsLayout).comp Computable.snd)
    (Computable.const ([] : List TestSpec)) hat.to₂
  refine h.of_eq fun x => ?_
  unfold rowsTests
  rcases x.2.layout RowsLayout <;> rfl

end ValidComp

/-- **The branch data in row form.** -/
def rowsSpec (D : RowsData) : BranchSpec where
  valid := rowsValid D
  valid_computable := rowsValid_computable D
  tests := rowsTests D
  tests_computable := rowsTests_computable D

/-! ### The ordinary branch with a nonzero odd moment -/

/-- **The data of the ordinary branch** (for Theorem 43.4): the replica palette of Section 43 computed from the code
(`pal`), the coordinate pairs of the tests at `A A` computed from the code (`pairs`: those of the mixed tests of
Theorem 41.3 in the replica), and further identities. -/
def ordOddData (pal : SheetCode → Pal) (hpal : Computable pal) (pairs : SheetCode → List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hpairs : Computable pairs) (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2) : RowsData where
  pal := pal
  pal_computable := hpal
  pairs := pairs
  pairs_computable := hpairs
  more := more
  more_computable := hmore

end SymPlGH.Decision.Compile.Bal
