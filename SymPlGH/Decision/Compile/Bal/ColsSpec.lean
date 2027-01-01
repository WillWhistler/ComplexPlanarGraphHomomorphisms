module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMoreComp

/-!
# Certificates in column form

Section 43 with the opening before the rows (Theorem 44.2: the column checks are used on the two carriers
and their opened words. The containment argument of Section 43 applies to the
extended alphabet, with the columns on the opened words themselves. There is no literal preimage requirement on
a representative or a coefficient. A literal state enters through `j` in the leaf test), Theorem 43.9 and Section 43.

The literal letters (the sorts of a branch) are placed on words of the shape: a literal letter of index `i` has
the word with the letter codes `sortW L i` and an encoding slot `j_i = sortJ L i` from its literal coordinates into
that word. A literal word is a list of indices of literal letters; its word in the shape has the concatenated codes
(`litCodes`), and its encoding is `J_∅ = η̂`, `J_x = j_x`, `J_{x X} = P (j_x ⊗ J_X)` (`encLit`).

A certificate in column form is a shape whose layout (`ColsLayout`, read by `Shape.layout` from the header)
names:

* the slot `η̂` of the unit of the reference, the decoding slot `ℓ` of the tested word, the cups of the literal
  letters (slot, index of the letter, index of its dual), the literal basis columns `e_i` of the reference and, for
  every literal letter, the letter codes of its word and its encoding slot;
* the columns `r_a ∈ F(T_a)` (Section 43, one arbitrary column `r_a ∈ F(T_a)` per entry): a slot and the letter
  codes of `T_a`;
* the tested literal word;
* the images of literal slots among the generators of the whole category, between literal words;
* the rows (`v = Σ B r`): a left side, the letter codes of its word and the terms `(B, r)` of `Σ_a B_a r_a`, with
  `B` a generator of the whole category and `r` a column.

The left sides are computed from the layout as token expressions of the three tests of Section 43: `emptyLhsC`
(`j(∅) = η`), `joinLhsC` (`r_b ⋆ r_c`, read on the word of the concatenated codes, through the unitor when a word
is empty) and `bendLhsC` (`Σ_i j(e_i) ⋆ r_c ⋆ j(e_i^∨) = (J_Y ⋆ r_c ⋆ J_{Y^∨}) cup`, on the word of the codes of
`Y`, of the column and of `Y^∨`). The leaf rows `J_X σ` (`leafLhsC`) at the primitive states, given as token
expressions with their literal words, and the cups of the literal letters, are checked by the branch
(`ColsData.check`, with `leafOKC`).

The validity test (`colsCore`) checks: the palette first as literal constants (`palOK`); the letter codes of the
columns and of the words of the literal letters are codes of letters, and these words are nonempty; the empty, join
and bend rows are listed; the terms are typed (`B` a listed generator from the word of the column to the word of the
row, the words compared through the letter codes of their objects, `olc`, which write the empty word `[]` of a layout
as `[0]`); the cups have images and the images are listed generators between the words of their literal words; the
basis columns; and the identities: the rows `lhs = Σ B r` (`colReq`), the intertwining of the images with their
literal slots through the encodings (`intwReqW`), the decoding identity `ℓ J_X Π = 1` with the pull back `Π` of the
branch (`decReqC`; the decoded span, decoding by `(η^*/‖η‖² ⊗ ι_β^*)`), the columns are fixed by the projections of
their words (`colFixReq`), the unit laws of the projections at the reference and at the letters of the columns
(`unitPReq`), and for every literal letter its encoding fixed by the projection of its word and the decoded unitor
identities of its encoding (`sortReq`). The
block checks and the tests are those of `RowsSpec` at the layout with the columns as decoded inputs and the word of
the tested literal word (`ColsLayout.toRows`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.Cols

open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal RowsEnc

/-! ### Layouts -/

/-- A row in column form: its left side, the letter codes of its word and its terms `(B, r)`. -/
abbrev ColRow := List MTok × List ℕ × List (ℕ × ℕ)

/-- **An encoding layout in column form**: the literal basis columns `e_i` of the reference and, for every
literal letter, the letter codes of its word and its encoding slot. -/
abbrev EncLayoutW := List ℕ × List (List ℕ × ℕ)

/-- **The layout of a certificate in column form**: `((η̂, ℓ, cups (slot, letter, dual letter), encoding),
columns (r_a, letter codes of T_a), tested literal word, images, rows)`; an image is a generator slot, a literal
slot and its source and target literal words. -/
abbrev ColsLayout :=
  (ℕ × ℕ × List (ℕ × ℕ × ℕ) × EncLayoutW) × List (ℕ × List ℕ) × List ℕ × List Image × List ColRow

instance (priority := high) instPrimcodableColsLayout : Primcodable ColsLayout :=
  inferInstanceAs (Primcodable ((ℕ × ℕ × List (ℕ × ℕ × ℕ) × (List ℕ × List (List ℕ × ℕ))) × List (ℕ × List ℕ) ×
    List ℕ × List Image × List (List MTok × List ℕ × List (ℕ × ℕ))))

/-! ### Literal letters and words -/

/-- The letter codes of the word of the literal letter of index `i`. -/
def sortW (L : List (List ℕ × ℕ)) (i : ℕ) : List ℕ := (L.getD i ([], 0)).1

/-- The encoding slot of the literal letter of index `i`. -/
def sortJ (L : List (List ℕ × ℕ)) (i : ℕ) : ℕ := (L.getD i ([], 0)).2

/-- **The letter codes of the word of a literal word**: the codes of the words of its letters, concatenated. -/
def litCodes (L : List (List ℕ × ℕ)) (X : List ℕ) : List ℕ := X.flatMap (sortW L)

/-- **The layout in row form with the same encoding data**: the basis, the columns as decoded inputs and the
word of the tested literal word. -/
def ColsLayout.toRows (lay : ColsLayout) : RowsLayout :=
  ((lay.1.1, lay.1.2.1, [], lay.1.2.2.2.1, []), lay.2.1.map (fun y => (0, y.1, y.2)),
    litCodes lay.1.2.2.2.2 lay.2.2.1, [], [], [])

/-! ### The left sides of the rows -/

/-- **The balanced product** `a ⋆ b = P_{l l'} (a ⊗ b)` of two token expressions on objects with the letter
codes `l`, `l'`. -/
def starTok (s : Shape) (l l' : List ℕ) (a b : List MTok) : List MTok :=
  tFP s (l ++ l') ++ (a ++ b ++ [(3, 0, 0)]) ++ [(2, 0, 0)]

/-- **The left side of the join row** of two columns `(r_a, T_a)`, `(r_b, T_b)`: `r_a ⋆ r_b` on the word of the
concatenated codes, through the left unitor if `T_a` is empty and the right unitor if `T_b` is empty. -/
def joinLhsC (s : Shape) (bas : List ℕ) (a b : ℕ × List ℕ) : List MTok :=
  if a.2 = [] then tComp (starTok s [0] (olc b.2) [(0, a.1, 0)] [(0, b.1, 0)]) (tLu s bas (olc b.2))
  else if b.2 = [] then tComp (starTok s a.2 [0] [(0, a.1, 0)] [(0, b.1, 0)]) (tRu s bas a.2)
  else starTok s a.2 b.2 [(0, a.1, 0)] [(0, b.1, 0)]

/-- **The left side of the bend row** of a column `(r_c, T_c)` at a cup `(slot, y, y^∨)` of literal letters:
`(j_y ⋆ (r_c ⋆ j_{y^∨})) cup` on the word of the codes of `y`, `T_c` and `y^∨`, through the left unitor of the word
of `y^∨` if `T_c` is empty. -/
def bendLhsC (s : Shape) (bas : List ℕ) (L : List (List ℕ × ℕ)) (cu : ℕ × ℕ × ℕ) (a : ℕ × List ℕ) : List MTok :=
  if a.2 = [] then
    tComp (starTok s (sortW L cu.2.1) ([0] ++ sortW L cu.2.2) [(0, sortJ L cu.2.1, 0)]
        (starTok s [0] (sortW L cu.2.2) [(0, a.1, 0)] [(0, sortJ L cu.2.2, 0)]) ++ [(0, cu.1, 0), (2, 0, 0)])
      (tWl s (sortW L cu.2.1) (sortW L cu.2.2) (tLu s bas (sortW L cu.2.2)))
  else
    starTok s (sortW L cu.2.1) (a.2 ++ sortW L cu.2.2) [(0, sortJ L cu.2.1, 0)]
        (starTok s a.2 (sortW L cu.2.2) [(0, a.1, 0)] [(0, sortJ L cu.2.2, 0)]) ++ [(0, cu.1, 0), (2, 0, 0)]

/-- The left side of the empty row: `η̂`. -/
def emptyLhsC (eta : ℕ) : List MTok := [(0, eta, 0)]

/-- One literal letter in front of the encoding of a literal word, with the codes of the word of the literal word
and whether it is nonempty: `J_{x X} = P (j_x ⊗ J_X)` on the concatenated codes, `J_x = j_x`. -/
def encLitStep (s : Shape) (L : List (List ℕ × ℕ)) (i : ℕ) (st : List MTok × List ℕ × Bool) :
    List MTok × List ℕ × Bool :=
  (if st.2.2 then starTok s (sortW L i) st.2.1 [(0, sortJ L i, 0)] st.1 else [(0, sortJ L i, 0)],
    sortW L i ++ st.2.1, true)

/-- **The encoding `J_X` of a literal word** (tokens): `J_∅ = η̂`. -/
def encLit (s : Shape) (L : List (List ℕ × ℕ)) (eta : ℕ) (X : List ℕ) : List MTok :=
  (X.foldr (encLitStep s L) ([(0, eta, 0)], [], false)).1

/-- **The left side of the leaf row** of a primitive state with the tokens `σ` on the literal word `X`: `J_X σ`. -/
def leafLhsC (s : Shape) (L : List (List ℕ × ℕ)) (eta : ℕ) (σ : List MTok) (X : List ℕ) : List MTok :=
  encLit s L eta X ++ σ ++ [(2, 0, 0)]

/-! ### The checks -/

section Checks

variable (s : Shape) (lay : ColsLayout)

/-- A row with a given left side on the word with codes `w` is listed. -/
def hasRowC (lhs : List MTok) (w : List ℕ) : Bool :=
  lay.2.2.2.2.any fun r => decide (r.1 = lhs) && decide (r.2.1 = w)

/-- The letter codes of the columns and of the words of the literal letters are codes of letters, and the words
of the literal letters are nonempty. -/
def codesOKC : Bool :=
  (lay.2.1.flatMap (fun a => a.2) ++ lay.1.2.2.2.2.flatMap (fun x => x.1)).all
      (fun c => decide (c ≠ 0) && decide (c ≤ s.dims.length)) &&
    lay.1.2.2.2.2.all fun x => !decide (x.1 = [])

/-- **The rows required** (Section 43): the empty row, a join row for every ordered pair of columns and a bend row
for every cup and column. -/
def rowsOKC : Bool :=
  hasRowC lay (emptyLhsC lay.1.1) [] &&
    lay.2.1.all (fun a => lay.2.1.all fun b => hasRowC lay (joinLhsC s lay.1.2.2.2.1 a b) (a.2 ++ b.2)) &&
    lay.1.2.2.1.all fun cu => lay.2.1.all fun a =>
      hasRowC lay (bendLhsC s lay.1.2.2.2.1 lay.1.2.2.2.2 cu a)
        (sortW lay.1.2.2.2.2 cu.2.1 ++ (a.2 ++ sortW lay.1.2.2.2.2 cu.2.2))

/-- **The terms of the rows are typed**: in a term `(B, r)` the slot `r` is a column and `B` is a listed
generator from the word of the column to the word of the row (the words up to `olc`). -/
def termsOKC : Bool :=
  lay.2.2.2.2.all fun r => r.2.2.all fun t => lay.2.1.any fun a => decide (a.1 = t.2) &&
    s.catGens.any fun e => decide (e.2.2 = t.1) && decide (olc e.1 = olc a.2) && decide (olc e.2.1 = olc r.2.1)

/-- **The cups have images and the images are listed generators** between the words of their literal words (up
to `olc`). -/
def gensOKC : Bool :=
  lay.2.2.2.1.all (fun g => s.catGens.any fun e => decide (e.2.2 = g.1) &&
    decide (olc e.1 = olc (litCodes lay.1.2.2.2.2 g.2.2.1)) &&
    decide (olc e.2.1 = olc (litCodes lay.1.2.2.2.2 g.2.2.2))) &&
  lay.1.2.2.1.all fun cu => lay.2.2.2.1.any fun g => decide (g.2.1 = cu.1) && decide (g.2.2.1 = []) &&
    decide (g.2.2.2 = [cu.2.1, cu.2.2])

/-- **The leaf rows** (Section 43, the first test at the primitive states): for every primitive state with the tokens
`σ` and its literal word `X` in the list `lw`, the row `J_X σ` on the word of `X` is listed. -/
def leafOKC (lw : List (List MTok × List ℕ)) : Bool :=
  lw.all fun kw => hasRowC lay (leafLhsC s lay.1.2.2.2.2 lay.1.1 kw.1 kw.2) (litCodes lay.1.2.2.2.2 kw.2)

/-- **The rows in the form `Σ B r`** (the row tests). -/
def colReq : Ids := lay.2.2.2.2.map fun r => (r.1, sumForm r.2.2)

/-- **The columns are fixed by the projections of their words**: `P_{T_a} r_a = r_a`. -/
def colFixReq : Ids :=
  lay.2.1.map fun a => (tFP s (olc a.2) ++ [(0, a.1, 0), (2, 0, 0)], [(0, a.1, 0)])

/-- **The unit laws of the projection of the letter of code `c`**: `λ (η̂ ⋆ 1_c) = 1_c` and
`ρ (1_c ⋆ η̂) = 1_c`, with the flat actions of the basis `bas`. -/
def unitPIds (bas : List ℕ) (eta c : ℕ) : Ids :=
  [(lactTok s.view bas c ++ projTok s.view 0 c ++ [(2, 0, 0)] ++
      ([(0, eta, 0)] ++ [(1, s.cdim c, 0)] ++ [(3, 0, 0)]) ++ [(2, 0, 0)], [(1, s.cdim c, 0)]),
    (ractTok s.view bas c ++ projTok s.view c 0 ++ [(2, 0, 0)] ++
      ([(1, s.cdim c, 0)] ++ [(0, eta, 0)] ++ [(3, 0, 0)]) ++ [(2, 0, 0)], [(1, s.cdim c, 0)])]

/-- The unit laws of the projections at the reference and at the letters of the columns. -/
def unitPReq : Ids :=
  (0 :: lay.2.1.flatMap fun a => a.2).flatMap (unitPIds s lay.1.2.2.2.1 lay.1.1)

/-- **The decoding identity** with the pull back `pb = (Π, n)` (the decoded span, decoding by `(η^*/‖η‖² ⊗ ι_β^*)`):
the decoding slot is a left inverse of the encoding of the tested literal word followed by `Π`, `ℓ J_X Π = 1_n`. -/
def decReqC (pb : List MTok × ℕ) : Ids :=
  [([(0, lay.1.2.1, 0)] ++ encLit s lay.1.2.2.2.2 lay.1.1 lay.2.2.1 ++ [(2, 0, 0)] ++ pb.1 ++ [(2, 0, 0)],
    [(1, pb.2, 0)])]

/-- The two intertwining identities of an image `(g, t, X, Y)`: `g J_X = J_Y t` and `g^† J_Y = J_X t^†`. -/
def intwIdsW (g : Image) : Ids :=
  [([(0, g.1, 0)] ++ encLit s lay.1.2.2.2.2 lay.1.1 g.2.2.1 ++ [(2, 0, 0)],
      encLit s lay.1.2.2.2.2 lay.1.1 g.2.2.2 ++ [(0, g.2.1, 0), (2, 0, 0)]),
    ([(0, g.1, 0), (4, 0, 0)] ++ encLit s lay.1.2.2.2.2 lay.1.1 g.2.2.2 ++ [(2, 0, 0)],
      encLit s lay.1.2.2.2.2 lay.1.1 g.2.2.1 ++ [(0, g.2.1, 0), (4, 0, 0), (2, 0, 0)])]

/-- **(I)**: every image intertwines with its literal slot through the encodings of its literal words. -/
def intwReqW : Ids := lay.2.2.2.1.flatMap (intwIdsW s lay)

/-- **The identities of a literal letter** with the codes `x.1` of its word and the encoding slot `x.2`: the
encoding is fixed by the projection of the word, `P_w j = j`, and the decoded unitor identities
`λ (η̂ ⋆ j) = j`, `ρ (j ⋆ η̂) = j`. -/
def sortIds (bas : List ℕ) (eta : ℕ) (x : List ℕ × ℕ) : Ids :=
  [(tFP s x.1 ++ [(0, x.2, 0), (2, 0, 0)], [(0, x.2, 0)]),
    (tComp (starTok s [0] x.1 [(0, eta, 0)] [(0, x.2, 0)]) (tLu s bas x.1), [(0, x.2, 0)]),
    (tComp (starTok s x.1 [0] [(0, x.2, 0)] [(0, eta, 0)]) (tRu s bas x.1), [(0, x.2, 0)])]

/-- The identities of the literal letters of the layout. -/
def sortReq : Ids := lay.1.2.2.2.2.flatMap (sortIds s lay.1.2.2.2.1 lay.1.1)

/-- **The identities of a certificate in column form** with the pull back `pb` of the tested word. -/
def colIds (pb : List MTok × ℕ) : Ids :=
  colReq lay ++ intwReqW s lay ++ decReqC s lay pb ++ colFixReq s lay ++ unitPReq s lay ++ sortReq s lay

/-- **The validity test of a certificate in column form at a layout**, without the identities of the data. -/
def colsCore (P : Pal) (pb : List MTok × ℕ) : Bool :=
  palOK P s.view && codesOKC s lay && rowsOKC s lay && termsOKC s lay && gensOKC s lay &&
    basisOK s.view lay.toRows && (colIds s lay pb).all fun e => memE e s.extra

end Checks

/-! ### The branch data -/

/-- **The data of a branch in column form**: the literal palette, the pull back of the tested word and the
coordinate pairs of the linear tests computed from the code, the checks of the branch on a layout (among them the
leaf rows of the primitive states, `leafOKC`, and the cups of its literal letters), and further identities of a
layout. -/
structure ColsData where
  pal : SheetCode → Pal
  pal_computable : Computable pal
  pull : SheetCode → List MTok × ℕ
  pull_computable : Computable pull
  pairs : SheetCode → List ((ℕ × ℕ) × (ℕ × ℕ))
  pairs_computable : Computable pairs
  check : SheetCode → Shape → ColsLayout → Bool
  check_computable : Computable fun x : SheetCode × Shape × ColsLayout => check x.1 x.2.1 x.2.2
  more : SheetCode → Shape → ColsLayout → Ids
  more_computable : Computable fun x : SheetCode × Shape × ColsLayout => more x.1 x.2.1 x.2.2

/-! ### Computability -/

section Comp

/-- Taking the component `.1.1` of a tuple is primitive recursive. -/
theorem cl_eta : Primrec fun lay : ColsLayout => lay.1.1 := Primrec.fst.comp Primrec.fst
/-- Reading the decomposition component of a column layout is primitive recursive. -/
theorem cl_dec : Primrec fun lay : ColsLayout => lay.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
/-- Taking the component `.1.2.2.1` of a tuple is primitive recursive. -/
theorem cl_cups : Primrec fun lay : ColsLayout => lay.1.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
/-- Reading the basis component of a column layout is primitive recursive. -/
theorem cl_bas : Primrec fun lay : ColsLayout => lay.1.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
/-- Reading the literal component of a column layout is primitive recursive. -/
theorem cl_L : Primrec fun lay : ColsLayout => lay.1.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
/-- Reading the columns of a column layout is primitive recursive. -/
theorem cl_cols : Primrec fun lay : ColsLayout => lay.2.1 := Primrec.fst.comp Primrec.snd
/-- Taking the component `.2.2.1` of a tuple is primitive recursive. -/
theorem cl_tested : Primrec fun lay : ColsLayout => lay.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
/-- Reading the images of a column layout is primitive recursive. -/
theorem cl_images : Primrec fun lay : ColsLayout => lay.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
/-- Reading the rows of a column layout is primitive recursive. -/
theorem cl_rows : Primrec fun lay : ColsLayout => lay.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

/-- The sort word `sortW` is primitive recursive. -/
theorem sortW_primrec : Primrec₂ sortW :=
  Primrec.fst.comp (Primrec.list_getD ([], 0))

/-- The function `sortJ` is primitive recursive. -/
theorem sortJ_primrec : Primrec₂ sortJ :=
  Primrec.snd.comp (Primrec.list_getD ([], 0))

/-- The literal codes `litCodes` are primitive recursive. -/
theorem litCodes_primrec : Primrec₂ litCodes :=
  Primrec.list_flatMap Primrec.snd (sortW_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

/-- Converting a column layout to a row layout is primitive recursive. -/
theorem toRows_primrec : Primrec ColsLayout.toRows :=
  Primrec.pair (Primrec.pair cl_eta (Primrec.pair cl_dec (Primrec.pair (Primrec.const [])
      (Primrec.pair cl_bas (Primrec.const [])))))
    (Primrec.pair (Primrec.list_map cl_cols (Primrec.pair (Primrec.const 0) (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂)
    (Primrec.pair (litCodes_primrec.comp cl_L cl_tested) (Primrec.pair (Primrec.const [])
      (Primrec.pair (Primrec.const []) (Primrec.const [])))))

/-- `starTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem starTok_primrec : Primrec fun x : Shape × List ℕ × List ℕ × List MTok × List MTok =>
    starTok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × List ℕ × List MTok × List MTok => x.1 := Primrec.fst
  have hl : Primrec fun x : Shape × List ℕ × List ℕ × List MTok × List MTok => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hl' : Primrec fun x : Shape × List ℕ × List ℕ × List MTok × List MTok => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec fun x : Shape × List ℕ × List ℕ × List MTok × List MTok => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec fun x : Shape × List ℕ × List ℕ × List MTok × List MTok => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (tFP_primrec.comp (Primrec.pair hs (Primrec.list_append.comp hl hl')))
    (Primrec.list_append.comp (Primrec.list_append.comp ha hb) (Primrec.const [((3, 0, 0) : MTok)])))
    (Primrec.const [((2, 0, 0) : MTok)])

/-- The one-token list `[(0, f x, 0)]` is primitive recursive in `x` when `f` is. -/
theorem pr_slot {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun x => ([(0, f x, 0)] : List MTok) :=
  pr_cons (pr_tok (Primrec.const 0) hf (Primrec.const 0)) pr_nil

/-- The arguments of a step of the encoding of a literal word. -/
abbrev EncLitStepArg := (Shape × List (List ℕ × ℕ)) × ℕ × (List MTok × List ℕ × Bool)

/-- `encLitStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem encLitStep_primrec : Primrec fun z : EncLitStepArg => encLitStep z.1.1 z.1.2 z.2.1 z.2.2 := by
  have hs : Primrec fun z : EncLitStepArg => z.1.1 := Primrec.fst.comp Primrec.fst
  have hL : Primrec fun z : EncLitStepArg => z.1.2 := Primrec.snd.comp Primrec.fst
  have hi : Primrec fun z : EncLitStepArg => z.2.1 := Primrec.fst.comp Primrec.snd
  have hT : Primrec fun z : EncLitStepArg => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec fun z : EncLitStepArg => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec fun z : EncLitStepArg => z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hw := sortW_primrec.comp hL hi
  have hj := pr_slot (sortJ_primrec.comp hL hi)
  have hst : Primrec fun z : EncLitStepArg => starTok z.1.1 (sortW z.1.2 z.2.1) z.2.2.2.1
      [(0, sortJ z.1.2 z.2.1, 0)] z.2.2.1 :=
    starTok_primrec.comp (Primrec.pair hs (Primrec.pair hw (Primrec.pair hc (Primrec.pair hj hT))))
  refine (Primrec.pair (Primrec.cond hb hst hj) (Primrec.pair (Primrec.list_append.comp hw hc)
    (Primrec.const true))).of_eq fun z => ?_
  unfold encLitStep
  cases z.2.2.2.2 <;> rfl

/-- The arguments of the encoding of a literal word. -/
abbrev EncLitArg := (Shape × List (List ℕ × ℕ) × ℕ) × List ℕ

/-- The literal encoding `encLit` is primitive recursive. -/
theorem encLit_primrec : Primrec fun x : EncLitArg => encLit x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  have h := Primrec.list_foldr (f := fun x : EncLitArg => x.2)
    (g := fun x => (([(0, x.1.2.2, 0)], [], false) : List MTok × List ℕ × Bool))
    (h := fun x q => encLitStep x.1.1 x.1.2.1 q.1 q.2) Primrec.snd
    (Primrec.pair (pr_slot (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const _))
    (Primrec.comp (f := fun z : EncLitStepArg => encLitStep z.1.1 z.1.2 z.2.1 z.2.2)
      (g := fun p : EncLitArg × ℕ × (List MTok × List ℕ × Bool) => ((p.1.1.1, p.1.1.2.1), p.2.1, p.2.2))
      encLitStep_primrec (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.fst.comp h).of_eq fun x => rfl

/-- The arguments of the join tokens. -/
abbrev JArg := (Shape × List ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ)

/-- The left-hand side of a join in column form is primitive recursive. -/
theorem joinLhsC_primrec : Primrec fun x : JArg => joinLhsC x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hs : Primrec fun x : JArg => x.1.1 := Primrec.fst.comp Primrec.fst
  have hbas : Primrec fun x : JArg => x.1.2 := Primrec.snd.comp Primrec.fst
  have ha1 : Primrec fun x : JArg => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ha2 : Primrec fun x : JArg => x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hb1 : Primrec fun x : JArg => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb2 : Primrec fun x : JArg => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have st : ∀ {l l' : JArg → List ℕ}, Primrec l → Primrec l' →
      Primrec fun x => starTok x.1.1 (l x) (l' x) [(0, x.2.1.1, 0)] [(0, x.2.2.1, 0)] :=
    fun hl hl' => starTok_primrec.comp (Primrec.pair hs (Primrec.pair hl (Primrec.pair hl'
      (Primrec.pair (pr_slot ha1) (pr_slot hb1)))))
  have e1 := tComp_primrec.comp (st (Primrec.const [0]) (olc_primrec.comp hb2))
    (tLu_primrec.comp (Primrec.pair hs (Primrec.pair hbas (olc_primrec.comp hb2))))
  have e2 := tComp_primrec.comp (st ha2 (Primrec.const [0]))
    (tRu_primrec.comp (Primrec.pair hs (Primrec.pair hbas ha2)))
  exact (Primrec.ite (Primrec.eq.comp ha2 (Primrec.const [])) e1
    (Primrec.ite (Primrec.eq.comp hb2 (Primrec.const [])) e2 (st ha2 hb2))).of_eq fun _ => rfl

/-- The arguments of the bend tokens. -/
abbrev BArg := (Shape × List ℕ × List (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) × (ℕ × List ℕ)

/-- The left-hand side of a bend in column form is primitive recursive. -/
theorem bendLhsC_primrec : Primrec fun x : BArg => bendLhsC x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  have hs : Primrec fun x : BArg => x.1.1 := Primrec.fst.comp Primrec.fst
  have hbas : Primrec fun x : BArg => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hL : Primrec fun x : BArg => x.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hcu : Primrec fun x : BArg => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hy : Primrec fun x : BArg => x.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hy' : Primrec fun x : BArg => x.2.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have ha1 : Primrec fun x : BArg => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha2 : Primrec fun x : BArg => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun x : BArg => sortJ x.1.2.2 x.2.1.2.1 := sortJ_primrec.comp hL hy
  have hj' : Primrec fun x : BArg => sortJ x.1.2.2 x.2.1.2.2 := sortJ_primrec.comp hL hy'
  have st : ∀ {l l' : BArg → List ℕ} {a b : BArg → List MTok}, Primrec l → Primrec l' → Primrec a →
      Primrec b → Primrec fun x => starTok x.1.1 (l x) (l' x) (a x) (b x) :=
    fun hl hl' ha hb => starTok_primrec.comp (Primrec.pair hs (Primrec.pair hl (Primrec.pair hl'
      (Primrec.pair ha hb))))
  have hy1 : Primrec fun x : BArg => sortW x.1.2.2 x.2.1.2.1 := sortW_primrec.comp hL hy
  have hy'1 : Primrec fun x : BArg => sortW x.1.2.2 x.2.1.2.2 := sortW_primrec.comp hL hy'
  have cupT : Primrec fun x : BArg => ([(0, x.2.1.1, 0), (2, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hcu (Primrec.const 0)) (Primrec.const _)
  have e1 := tComp_primrec.comp (Primrec.list_append.comp
      (st hy1 (Primrec.list_append.comp (Primrec.const [0]) hy'1) (pr_slot hj)
        (st (Primrec.const [0]) hy'1 (pr_slot ha1) (pr_slot hj'))) cupT)
    (tWl_primrec.comp (Primrec.pair hs (Primrec.pair hy1 (Primrec.pair hy'1
      (tLu_primrec.comp (Primrec.pair hs (Primrec.pair hbas hy'1)))))))
  have e2 := Primrec.list_append.comp
    (st hy1 (Primrec.list_append.comp ha2 hy'1) (pr_slot hj) (st ha2 hy'1 (pr_slot ha1) (pr_slot hj'))) cupT
  exact (Primrec.ite (Primrec.eq.comp ha2 (Primrec.const [])) e1 e2).of_eq fun _ => rfl

/-- `hasRowC` is primitive recursive as a function of the tuple of its arguments. -/
theorem hasRowC_primrec : Primrec fun x : ColsLayout × List MTok × List ℕ => hasRowC x.1 x.2.1 x.2.2 :=
  primrec_any (cl_rows.comp Primrec.fst)
    (Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂

/-- The function `codesOKC` is primitive recursive. -/
theorem codesOKC_primrec : Primrec₂ codesOKC := by
  have hlay : Primrec fun x : Shape × ColsLayout => x.2 := Primrec.snd
  have hl : Primrec fun x : Shape × ColsLayout => x.2.2.1.flatMap (fun a => a.2) ++
      x.2.1.2.2.2.2.flatMap (fun y => y.1) :=
    Primrec.list_append.comp (Primrec.list_flatMap (cl_cols.comp hlay) (Primrec.snd.comp Primrec.snd).to₂)
      (Primrec.list_flatMap (cl_L.comp hlay) (Primrec.fst.comp Primrec.snd).to₂)
  have hq : Primrec fun p : (Shape × ColsLayout) × ℕ => decide (p.2 ≠ 0) && decide (p.2 ≤ p.1.1.dims.length) :=
    (Primrec.and.comp (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0)))
      (Primrec.nat_le.decide.comp Primrec.snd
        (Primrec.list_length.comp (Shape.dims_primrec.comp (Primrec.fst.comp Primrec.fst))))).of_eq
      fun p => by simp
  have hne : Primrec fun x : Shape × ColsLayout => x.2.1.2.2.2.2.all fun y => !decide (y.1 = []) :=
    primrec_all (cl_L.comp hlay)
      (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))).to₂
  exact (Primrec.and.comp (primrec_all hl hq.to₂) hne).of_eq fun _ => rfl

set_option maxHeartbeats 1000000 in
/-- The function `rowsOKC` is primitive recursive. -/
theorem rowsOKC_primrec : Primrec₂ rowsOKC := by
  have hs : Primrec fun x : Shape × ColsLayout => x.1 := Primrec.fst
  have hlay : Primrec fun x : Shape × ColsLayout => x.2 := Primrec.snd
  have e1 : Primrec fun x : Shape × ColsLayout => hasRowC x.2 (emptyLhsC x.2.1.1) [] :=
    hasRowC_primrec.comp (Primrec.pair hlay (Primrec.pair (pr_slot (cl_eta.comp hlay)) (Primrec.const [])))
  have jIn : Primrec fun y : ((Shape × ColsLayout) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
      hasRowC y.1.1.2 (joinLhsC y.1.1.1 y.1.1.2.1.2.2.2.1 y.1.2 y.2) (y.1.2.2 ++ y.2.2) :=
    hasRowC_primrec.comp (Primrec.pair (hlay.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
      (joinLhsC_primrec.comp (Primrec.pair (Primrec.pair (hs.comp (Primrec.fst.comp Primrec.fst))
        (cl_bas.comp (hlay.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.pair (Primrec.snd.comp Primrec.fst)
          Primrec.snd)))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))))
  have jOut : Primrec fun y : (Shape × ColsLayout) × (ℕ × List ℕ) =>
      y.1.2.2.1.all fun b => hasRowC y.1.2 (joinLhsC y.1.1 y.1.2.1.2.2.2.1 y.2 b) (y.2.2 ++ b.2) :=
    primrec_all (cl_cols.comp (hlay.comp Primrec.fst)) jIn.to₂
  have e2 : Primrec fun x : Shape × ColsLayout => x.2.2.1.all fun a => x.2.2.1.all fun b =>
      hasRowC x.2 (joinLhsC x.1 x.2.1.2.2.2.1 a b) (a.2 ++ b.2) :=
    primrec_all (cl_cols.comp hlay) jOut.to₂
  have bIn : Primrec fun y : ((Shape × ColsLayout) × (ℕ × ℕ × ℕ)) × (ℕ × List ℕ) =>
      hasRowC y.1.1.2 (bendLhsC y.1.1.1 y.1.1.2.1.2.2.2.1 y.1.1.2.1.2.2.2.2 y.1.2 y.2)
        (sortW y.1.1.2.1.2.2.2.2 y.1.2.2.1 ++ (y.2.2 ++ sortW y.1.1.2.1.2.2.2.2 y.1.2.2.2)) :=
    hasRowC_primrec.comp (Primrec.pair (hlay.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
      (bendLhsC_primrec.comp (Primrec.pair (Primrec.pair (hs.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (cl_bas.comp (hlay.comp (Primrec.fst.comp Primrec.fst)))
          (cl_L.comp (hlay.comp (Primrec.fst.comp Primrec.fst)))))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
      (Primrec.list_append.comp (sortW_primrec.comp (cl_L.comp (hlay.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
          (sortW_primrec.comp (cl_L.comp (hlay.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))))
  have bOut : Primrec fun y : (Shape × ColsLayout) × (ℕ × ℕ × ℕ) =>
      y.1.2.2.1.all fun a => hasRowC y.1.2 (bendLhsC y.1.1 y.1.2.1.2.2.2.1 y.1.2.1.2.2.2.2 y.2 a)
        (sortW y.1.2.1.2.2.2.2 y.2.2.1 ++ (a.2 ++ sortW y.1.2.1.2.2.2.2 y.2.2.2)) :=
    primrec_all (cl_cols.comp (hlay.comp Primrec.fst)) bIn.to₂
  have e3 : Primrec fun x : Shape × ColsLayout => x.2.1.2.2.1.all fun cu => x.2.2.1.all fun a =>
      hasRowC x.2 (bendLhsC x.1 x.2.1.2.2.2.1 x.2.1.2.2.2.2 cu a)
        (sortW x.2.1.2.2.2.2 cu.2.1 ++ (a.2 ++ sortW x.2.1.2.2.2.2 cu.2.2)) :=
    primrec_all (cl_cups.comp hlay) bOut.to₂
  exact (Primrec.and.comp (Primrec.and.comp e1 e2) e3).of_eq fun _ => rfl

/-- The function `termsOKC` is primitive recursive. -/
theorem termsOKC_primrec : Primrec₂ termsOKC := by
  have hs : Primrec fun x : Shape × ColsLayout => x.1 := Primrec.fst
  have hlay : Primrec fun x : Shape × ColsLayout => x.2 := Primrec.snd
  -- the innermost test on a generator `e`, at a row `r`, a term `t` and a column `a`
  have hE : Primrec fun z : ((((Shape × ColsLayout) × ColRow) × (ℕ × ℕ)) × (ℕ × List ℕ)) ×
      (List ℕ × List ℕ × ℕ) => decide (z.2.2.2 = z.1.1.2.1) && decide (olc z.2.1 = olc z.1.2.2) &&
        decide (olc z.2.2.1 = olc z.1.1.1.2.2.1) :=
    Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.eq.decide.comp (olc_primrec.comp (Primrec.fst.comp Primrec.snd))
        (olc_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.eq.decide.comp (olc_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (olc_primrec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
          (Primrec.fst.comp Primrec.fst)))))))
  have hA : Primrec fun w : (((Shape × ColsLayout) × ColRow) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
      decide (w.2.1 = w.1.2.2) && w.1.1.1.1.catGens.any fun e => decide (e.2.2 = w.1.2.1) &&
        decide (olc e.1 = olc w.2.2) && decide (olc e.2.1 = olc w.1.1.2.2.1) :=
    Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_any (Shape.catGens_primrec.comp (hs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        hE.to₂)
  have hT : Primrec fun u : ((Shape × ColsLayout) × ColRow) × (ℕ × ℕ) =>
      u.1.1.2.2.1.any fun a => decide (a.1 = u.2.2) && u.1.1.1.catGens.any fun e => decide (e.2.2 = u.2.1) &&
        decide (olc e.1 = olc a.2) && decide (olc e.2.1 = olc u.1.2.2.1) :=
    primrec_any (cl_cols.comp (hlay.comp (Primrec.fst.comp Primrec.fst))) hA.to₂
  have hR : Primrec fun y : (Shape × ColsLayout) × ColRow => y.2.2.2.all fun t =>
      y.1.2.2.1.any fun a => decide (a.1 = t.2) && y.1.1.catGens.any fun e => decide (e.2.2 = t.1) &&
        decide (olc e.1 = olc a.2) && decide (olc e.2.1 = olc y.2.2.1) :=
    primrec_all (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hT.to₂
  exact (primrec_all (cl_rows.comp hlay) hR.to₂).of_eq fun _ => rfl

/-- The function `gensOKC` is primitive recursive. -/
theorem gensOKC_primrec : Primrec₂ gensOKC := by
  have hs : Primrec fun x : Shape × ColsLayout => x.1 := Primrec.fst
  have hlay : Primrec fun x : Shape × ColsLayout => x.2 := Primrec.snd
  have hLc : ∀ {f : ((Shape × ColsLayout) × Image) × (List ℕ × List ℕ × ℕ) → List ℕ}, Primrec f →
      Primrec fun z : ((Shape × ColsLayout) × Image) × (List ℕ × List ℕ × ℕ) =>
        olc (litCodes z.1.1.2.1.2.2.2.2 (f z)) :=
    fun hf => olc_primrec.comp (litCodes_primrec.comp (cl_L.comp (hlay.comp (Primrec.fst.comp Primrec.fst))) hf)
  have hG : Primrec fun y : (Shape × ColsLayout) × Image => y.1.1.catGens.any fun e => decide (e.2.2 = y.2.1) &&
      decide (olc e.1 = olc (litCodes y.1.2.1.2.2.2.2 y.2.2.2.1)) &&
      decide (olc e.2.1 = olc (litCodes y.1.2.1.2.2.2.2 y.2.2.2.2)) :=
    primrec_any (Shape.catGens_primrec.comp (hs.comp Primrec.fst))
      (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.eq.decide.comp (olc_primrec.comp (Primrec.fst.comp Primrec.snd))
          (hLc (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))
        (Primrec.eq.decide.comp (olc_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hLc (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).to₂
  have hC : Primrec fun y : (Shape × ColsLayout) × (ℕ × ℕ × ℕ) => y.1.2.2.2.2.1.any fun g =>
      decide (g.2.1 = y.2.1) && decide (g.2.2.1 = []) && decide (g.2.2.2 = [y.2.2.1, y.2.2.2]) :=
    primrec_any (cl_images.comp (hlay.comp Primrec.fst))
      (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.const [])))
        (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (pr_cons (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (pr_cons (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) pr_nil)))).to₂
  exact (Primrec.and.comp (primrec_all (cl_images.comp hlay) hG.to₂)
    (primrec_all (cl_cups.comp hlay) hC.to₂)).of_eq fun _ => rfl

/-- The arguments of the leaf check. -/
abbrev LeafArg := ((Shape × ColsLayout) × List (List MTok × List ℕ)) × (List MTok × List ℕ)

/-- The leaf check in column form is primitive recursive. -/
theorem leafOKC_primrec :
    Primrec fun x : (Shape × ColsLayout) × List (List MTok × List ℕ) => leafOKC x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun y : LeafArg => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hlay : Primrec fun y : LeafArg => y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec fun y : LeafArg => y.2.1 := Primrec.fst.comp Primrec.snd
  have hw : Primrec fun y : LeafArg => y.2.2 := Primrec.snd.comp Primrec.snd
  have henc : Primrec fun y : LeafArg => encLit y.1.1.1 y.1.1.2.1.2.2.2.2 y.1.1.2.1.1 y.2.2 :=
    Primrec.comp (f := fun z : EncLitArg => encLit z.1.1 z.1.2.1 z.1.2.2 z.2)
      (g := fun y : LeafArg => ((y.1.1.1, y.1.1.2.1.2.2.2.2, y.1.1.2.1.1), y.2.2)) encLit_primrec
      (Primrec.pair (Primrec.pair hs (Primrec.pair (cl_L.comp hlay) (cl_eta.comp hlay))) hw)
  have hl : Primrec fun y : LeafArg => leafLhsC y.1.1.1 y.1.1.2.1.2.2.2.2 y.1.1.2.1.1 y.2.1 y.2.2 :=
    (Primrec.list_append.comp (Primrec.list_append.comp henc hk)
      (Primrec.const [((2, 0, 0) : MTok)])).of_eq fun _ => rfl
  exact (primrec_all Primrec.snd (hasRowC_primrec.comp (Primrec.pair hlay (Primrec.pair hl
    (litCodes_primrec.comp (cl_L.comp hlay) hw)))).to₂).of_eq fun _ => rfl

/-- The function `colReq` is primitive recursive. -/
theorem colReq_primrec : Primrec colReq :=
  Primrec.list_map cl_rows
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (sumForm_primrec.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))).to₂

/-- The function `colFixReq` is primitive recursive. -/
theorem colFixReq_primrec : Primrec₂ colFixReq := by
  have hs : Primrec fun x : Shape × ColsLayout => x.1 := Primrec.fst
  exact Primrec.list_map (cl_cols.comp Primrec.snd) (Primrec.pair
    (Primrec.list_append.comp (tFP_primrec.comp (Primrec.pair (hs.comp Primrec.fst)
      (olc_primrec.comp (Primrec.snd.comp Primrec.snd))))
      (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
        (Primrec.const [((2, 0, 0) : MTok)])))
    (pr_slot (Primrec.fst.comp Primrec.snd))).to₂

set_option maxHeartbeats 1000000 in
/-- `unitPIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem unitPIds_primrec : Primrec fun x : Shape × List ℕ × ℕ × ℕ => unitPIds x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Primrec fun x : Shape × List ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hv : Primrec fun x : Shape × List ℕ × ℕ × ℕ => x.1.view := view_primrec.comp hs
  have hb : Primrec fun x : Shape × List ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have he : Primrec fun x : Shape × List ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec fun x : Shape × List ℕ × ℕ × ℕ => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec fun x : Shape × List ℕ × ℕ × ℕ => x.1.cdim x.2.2.2 := Shape.cdim_primrec.comp hs hc
  have hid : Primrec fun x : Shape × List ℕ × ℕ × ℕ => ([(1, x.1.cdim x.2.2.2, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 1) hd (Primrec.const 0)) pr_nil
  have l1 := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (OrdPal.lactTok_primrec.comp (Primrec.pair hv (Primrec.pair hb hc)))
        (projTok_primrec.comp (Primrec.pair hv (Primrec.pair (Primrec.const 0) hc))))
      (Primrec.const [((2, 0, 0) : MTok)]))
      (Primrec.list_append.comp (Primrec.list_append.comp (pr_slot he) hid) (Primrec.const [((3, 0, 0) : MTok)])))
    (Primrec.const [((2, 0, 0) : MTok)])
  have l2 := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (OrdPal.ractTok_primrec.comp (Primrec.pair hv (Primrec.pair hb hc)))
        (projTok_primrec.comp (Primrec.pair hv (Primrec.pair hc (Primrec.const 0)))))
      (Primrec.const [((2, 0, 0) : MTok)]))
      (Primrec.list_append.comp (Primrec.list_append.comp hid (pr_slot he)) (Primrec.const [((3, 0, 0) : MTok)])))
    (Primrec.const [((2, 0, 0) : MTok)])
  exact pr_cons (Primrec.pair l1 hid) (pr_cons (Primrec.pair l2 hid) pr_nil)

/-- The function `unitPReq` is primitive recursive. -/
theorem unitPReq_primrec : Primrec₂ unitPReq := by
  have hs : Primrec fun x : Shape × ColsLayout => x.1 := Primrec.fst
  have hlay : Primrec fun x : Shape × ColsLayout => x.2 := Primrec.snd
  exact Primrec.list_flatMap (pr_cons (Primrec.const 0)
      (Primrec.list_flatMap (cl_cols.comp hlay) (Primrec.snd.comp Primrec.snd).to₂))
    (unitPIds_primrec.comp (Primrec.pair (hs.comp Primrec.fst) (Primrec.pair
      (cl_bas.comp (hlay.comp Primrec.fst)) (Primrec.pair (cl_eta.comp (hlay.comp Primrec.fst))
        Primrec.snd)))).to₂

/-- The encoding tokens of a literal word of a layout. -/
theorem encLit_lay {α : Type} [Primcodable α] {s : α → Shape} {lay : α → ColsLayout} {X : α → List ℕ}
    (hs : Primrec s) (hlay : Primrec lay) (hX : Primrec X) :
    Primrec fun a => encLit (s a) (lay a).1.2.2.2.2 (lay a).1.1 (X a) :=
  Primrec.comp (f := fun y : EncLitArg => encLit y.1.1 y.1.2.1 y.1.2.2 y.2)
    (g := fun a => ((s a, (lay a).1.2.2.2.2, (lay a).1.1), X a)) encLit_primrec
    (Primrec.pair (Primrec.pair hs (Primrec.pair (cl_L.comp hlay) (cl_eta.comp hlay))) hX)

/-- `decReqC` is primitive recursive as a function of the tuple of its arguments. -/
theorem decReqC_primrec :
    Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => decReqC x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have hlay : Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have hpb : Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have hn : Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  exact pr_cons (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (pr_slot (cl_dec.comp hlay)) (encLit_lay hs hlay (cl_tested.comp hlay)))
      (Primrec.const [((2, 0, 0) : MTok)])) hpb) (Primrec.const [((2, 0, 0) : MTok)]))
    (pr_cons (pr_tok (Primrec.const 1) hn (Primrec.const 0)) pr_nil)) pr_nil

/-- The function `intwReqW` is primitive recursive. -/
theorem intwReqW_primrec : Primrec₂ intwReqW := by
  have hs : Primrec fun z : (Shape × ColsLayout) × Image => z.1.1 := Primrec.fst.comp Primrec.fst
  have hlay : Primrec fun z : (Shape × ColsLayout) × Image => z.1.2 := Primrec.snd.comp Primrec.fst
  have hg1 : Primrec fun z : (Shape × ColsLayout) × Image => z.2.1 := Primrec.fst.comp Primrec.snd
  have hg2 : Primrec fun z : (Shape × ColsLayout) × Image => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have JX := encLit_lay hs hlay (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have JY := encLit_lay hs hlay (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hg1a : Primrec fun z : (Shape × ColsLayout) × Image => ([(0, z.2.1, 0), (4, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hg1 (Primrec.const 0)) (Primrec.const _)
  have ht : Primrec fun z : (Shape × ColsLayout) × Image => ([(0, z.2.2.1, 0), (2, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hg2 (Primrec.const 0)) (Primrec.const _)
  have hta : Primrec fun z : (Shape × ColsLayout) × Image =>
      ([(0, z.2.2.1, 0), (4, 0, 0), (2, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hg2 (Primrec.const 0)) (Primrec.const _)
  have hterm : Primrec₂ fun (x : Shape × ColsLayout) (g : Image) => intwIdsW x.1 x.2 g :=
    (pr_cons (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp (pr_slot hg1) JX)
        (Primrec.const [((2, 0, 0) : MTok)])) (Primrec.list_append.comp JY ht))
      (pr_cons (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp hg1a JY)
        (Primrec.const [((2, 0, 0) : MTok)])) (Primrec.list_append.comp JX hta)) pr_nil)).to₂
  exact Primrec.list_flatMap (cl_images.comp Primrec.snd) hterm

/-- The function `sortReq` is primitive recursive. -/
theorem sortReq_primrec : Primrec₂ sortReq := by
  have hs : Primrec fun z : (Shape × ColsLayout) × (List ℕ × ℕ) => z.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun z : (Shape × ColsLayout) × (List ℕ × ℕ) => z.1.2.1.2.2.2.1 :=
    cl_bas.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec fun z : (Shape × ColsLayout) × (List ℕ × ℕ) => z.1.2.1.1 :=
    cl_eta.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec fun z : (Shape × ColsLayout) × (List ℕ × ℕ) => z.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun z : (Shape × ColsLayout) × (List ℕ × ℕ) => z.2.2 := Primrec.snd.comp Primrec.snd
  have st : ∀ {l l' : (Shape × ColsLayout) × (List ℕ × ℕ) → List ℕ}
      {a b : (Shape × ColsLayout) × (List ℕ × ℕ) → List MTok}, Primrec l → Primrec l' → Primrec a →
      Primrec b → Primrec fun z => starTok z.1.1 (l z) (l' z) (a z) (b z) :=
    fun hl hl' ha hb' => starTok_primrec.comp (Primrec.pair hs (Primrec.pair hl (Primrec.pair hl'
      (Primrec.pair ha hb'))))
  have hterm : Primrec₂ fun (x : Shape × ColsLayout) (y : List ℕ × ℕ) => sortIds x.1 x.2.1.2.2.2.1 x.2.1.1 y :=
    (pr_cons (Primrec.pair (Primrec.list_append.comp (tFP_primrec.comp (Primrec.pair hs hw))
        (pr_cons (pr_tok (Primrec.const 0) hj (Primrec.const 0)) (Primrec.const [((2, 0, 0) : MTok)])))
        (pr_slot hj))
      (pr_cons (Primrec.pair (tComp_primrec.comp (st (Primrec.const [0]) hw (pr_slot he) (pr_slot hj))
          (tLu_primrec.comp (Primrec.pair hs (Primrec.pair hb hw)))) (pr_slot hj))
        (pr_cons (Primrec.pair (tComp_primrec.comp (st hw (Primrec.const [0]) (pr_slot hj) (pr_slot he))
            (tRu_primrec.comp (Primrec.pair hs (Primrec.pair hb hw)))) (pr_slot hj)) pr_nil))).to₂
  exact Primrec.list_flatMap (cl_L.comp Primrec.snd) hterm

/-- The column identities `colIds` are primitive recursive. -/
theorem colIds_primrec :
    Primrec₂ fun (x : Shape × ColsLayout) (pb : List MTok × ℕ) => colIds x.1 x.2 pb := by
  have hs : Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have hlay : Primrec fun x : (Shape × ColsLayout) × (List MTok × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (colReq_primrec.comp hlay) (intwReqW_primrec.comp hs hlay)) decReqC_primrec)
    (colFixReq_primrec.comp hs hlay)) (unitPReq_primrec.comp hs hlay)) (sortReq_primrec.comp hs hlay)

/-- The core column check `colsCore` is primitive recursive. -/
theorem colsCore_primrec :
    Primrec₂ fun (p : Pal × (List MTok × ℕ)) (x : Shape × ColsLayout) => colsCore x.1 x.2 p.1 p.2 := by
  have hp : Primrec fun z : (Pal × (List MTok × ℕ)) × (Shape × ColsLayout) => z.1.1 := Primrec.fst.comp Primrec.fst
  have hpb : Primrec fun z : (Pal × (List MTok × ℕ)) × (Shape × ColsLayout) => z.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hx : Primrec fun z : (Pal × (List MTok × ℕ)) × (Shape × ColsLayout) => z.2 := Primrec.snd
  have hs : Primrec fun z : (Pal × (List MTok × ℕ)) × (Shape × ColsLayout) => z.2.1 := Primrec.fst.comp hx
  have hl : Primrec fun z : (Pal × (List MTok × ℕ)) × (Shape × ColsLayout) => z.2.2 := Primrec.snd.comp hx
  have hv : Primrec fun z : (Pal × (List MTok × ℕ)) × (Shape × ColsLayout) => z.2.1.view := view_primrec.comp hs
  have hids := colIds_primrec.comp hx hpb
  have hall := Primrec.comp (f := fun y : ShapeView × Ids => y.2.all fun e => memE e y.1.2.1) allMem_primrec
    (Primrec.pair hv hids)
  have h1 := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (palOK_primrec.comp hp hv) (codesOKC_primrec.comp hs hl)) (rowsOKC_primrec.comp hs hl))
    (termsOKC_primrec.comp hs hl)) (gensOKC_primrec.comp hs hl)) (basisOK_primrec.comp hv (toRows_primrec.comp hl))
  have h := Primrec.and.comp h1 hall
  exact h.of_eq fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.Cols
