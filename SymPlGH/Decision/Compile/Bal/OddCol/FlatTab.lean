module

public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs
public import SymPlGH.Decision.Compile.Bal.ColEval

/-!
# The column table of the odd branch in a flat reading

Section 43 with Theorem 44.2, completeness direction. The column part of a certificate of the
sorted odd branch with bridges is read in a flat reading `r` of a monoidal dagger category (at the completion: the
balanced word category of the letters of the shape and the outer letters, `extBal`). Its values depend only on the
letter lists of the words:

* `starOn`: the balanced product `J ⋆ J'` of flat matrices on two letter lists;
* `luL`, `ruL`: the readings of the unitors of a letter list; `wlL`: the reading of a left whiskering;
* `encL`: the encoding `J_T` of a carrier word `T` from the encodings `j_b` of the carriers and the flat unit `η̂`;
* `joinL`, `bendL`: the values of the join and the bend rows of columns (the left sides `joinLhsC`, `bendLhsC`);
* `termsL`: the value `Σ_t B_t r_t` of the terms of a row.

`FlatTab` is a column table in the flat reading (Section 43 at the carriers `V`, `Vᵛ` of
Theorem 44.2): the encodings of the
carriers at their codes `cL`, the images of the carrier cups, the columns, a fixed number `M` of terms
(coefficient, column) for every row, the empty row, the join row of two columns, the bend row of a column at the cup
of a carrier and the leaf row of every leaf of the column form (`OddLeafRow`), and the decoding of the tested word
`V^{2h}`; the laws are the identities of the column form at these values: the cups intertwine the encodings with the
literal cups, the columns are fixed by the projections of their words, every row has typed terms whose
value is its left side, and the decoding is a left inverse of the encoding of the tested word followed by
the pull back `ι_{L,0} ⊗ ι_{L,0}`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch

universe u v

/-! ### Values on letter lists -/

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- **The balanced product** `J ⋆ J' = P_{l l'} (J ⊗ J')` of flat matrices on the letter lists `l`, `l'` with
`n`, `n'` columns. -/
def starOn (l l' : List ℕ) (n n' : ℕ) (J J' : FM) : FM :=
  fmul (szL r.dim (l ++ l')) (szL r.dim (l ++ l')) (n * n') (r.fP (l ++ l'))
    (fkron (szL r.dim l) n (szL r.dim l') n' J J')

/-- **The reading of the left unitor** of a letter list. -/
def luL (l : List ℕ) : FM :=
  mL r.dim (r.u :: l) (r.u :: l) l
    (fActL (r.dim r.u) (szL r.dim l) fun i => mL r.dim l l l (r.lact l i) (r.fP l)) (r.fP (r.u :: l))

/-- **The reading of the right unitor** of a letter list. -/
def ruL (l : List ℕ) : FM :=
  mL r.dim (l ++ [r.u]) (l ++ [r.u]) l
    (fActR (r.dim r.u) (szL r.dim l) fun i => mL r.dim l l l (r.ract l i) (r.fP l)) (r.fP (l ++ [r.u]))

/-- **The reading of a left whiskering** `X ◁ g` of a matrix `g` from `lY` to `lZ` by the letter list `lX`. -/
def wlL (lX lY lZ : List ℕ) (g : FM) : FM :=
  mL r.dim (lX ++ lY) (lX ++ lZ) (lX ++ lZ) (r.fP (lX ++ lZ)) (kL r.dim lX lX lY lZ (r.fP lX) g)

/-- The tensor encoding of two encodings is the star form `starOn` on the letter lists of the
    objects. -/
theorem tensorEnc_eq_starOn {X X' : C} (n n' : ℕ) (J J' : FM) :
    tensorEnc r X X' n n' J J' = starOn r (r.ol X) (r.ol X') n n' J J' := by
  simp only [tensorEnc, starOn, FlatCat.osz, r.ol_tensor]

/-- The reading of the left unitor of `X` is the left unit form of the letter list of `X`. -/
theorem read_leftUnitor_eq (X : C) : r.read (λ_ X).hom = luL r (r.ol X) := r.read_leftUnitor X

/-- The reading of the right unitor of `X` is the right unit form of the letter list of `X`. -/
theorem read_rightUnitor_eq (X : C) : r.read (ρ_ X).hom = ruL r (r.ol X) := r.read_rightUnitor X

/-- The reading of `X ◁ g` is the whiskering form of the letter lists applied to the reading of
    `g`. -/
theorem read_whiskerLeft_eq (X : C) {Y Z : C} (g : Y ⟶ Z) :
    r.read (X ◁ g) = wlL r (r.ol X) (r.ol Y) (r.ol Z) (r.read g) := r.read_whiskerLeft X g

variable (cL : Bool → ℕ) (j : Bool → FM) (q : ℕ) (eta : FM)

/-- **The encoding of a carrier word** (the value of `encLit`): `η̂` on the empty word, `j_b` on a letter and
`j_b ⋆ J_T` on `b :: T`, with `q` literal coordinates on every carrier. -/
def encL : List Bool → FM
  | [] => eta
  | [b] => j b
  | b :: b' :: T => starOn r [cL b] ((b' :: T).map cL) q (q ^ (T.length + 1)) (j b) (encL (b' :: T))

/-- **The value of the join row** of two columns (codes, column), `r_a ⋆ r_b`, through the left unitor when the
word of `r_a` is empty and the right unitor when that of `r_b` is (`joinLhsC`). -/
def joinL (a b : List ℕ × FM) : FM :=
  if a.1 = [] then
    fmul (szL r.dim (olc b.1)) (szL r.dim (r.u :: olc b.1)) 1 (luL r (olc b.1)) (starOn r [r.u] (olc b.1) 1 1 a.2 b.2)
  else if b.1 = [] then
    fmul (szL r.dim a.1) (szL r.dim (a.1 ++ [r.u])) 1 (ruL r a.1) (starOn r a.1 [r.u] 1 1 a.2 b.2)
  else starOn r a.1 b.1 1 1 a.2 b.2

/-- **The value of the bend row** of a column (codes, column) at the cup `t` of a carrier of code `cy` with dual
of code `cy'` and encodings `jy`, `jy'`: `(j_y ⋆ (r ⋆ j_{y'})) t`, through the left unitor of the dual when the word
of the column is empty (`bendLhsC`). -/
def bendL (cy cy' : ℕ) (jy jy' t : FM) (a : List ℕ × FM) : FM :=
  if a.1 = [] then
    fmul (szL r.dim [cy, cy']) (szL r.dim [cy, r.u, cy']) 1 (wlL r [cy] [r.u, cy'] [cy'] (luL r [cy']))
      (fmul (szL r.dim [cy, r.u, cy']) (q * (1 * q)) 1
        (starOn r [cy] [r.u, cy'] q (1 * q) jy (starOn r [r.u] [cy'] 1 q a.2 jy')) t)
  else
    fmul (szL r.dim (cy :: (a.1 ++ [cy']))) (q * (1 * q)) 1
      (starOn r [cy] (a.1 ++ [cy']) q (1 * q) jy (starOn r a.1 [cy'] 1 q a.2 jy')) t

/-- **The value of the terms of a row** on the word with codes `w`: `Σ_{t < M} B_t r_{c_t}` for the terms
`(B_t, c_t)` and the columns `cols` (codes, column). -/
def termsL (cols : List (List ℕ × FM)) (M : ℕ) (w : List ℕ) (t : ℕ → FM × ℕ) : FM :=
  ∑ i ∈ Finset.range M, fmul (szL r.dim (olc w)) (szL r.dim (olc (cols.getD (t i).2 ([], 0)).1)) 1 (t i).1
    (cols.getD (t i).2 ([], 0)).2

/-- **Typed terms** on the word with codes `w`: every term is a column of the table and a coefficient between the
words of the column and of the row. -/
def TermsTyped (cols : List (List ℕ × FM)) (M : ℕ) (w : List ℕ) (t : ℕ → FM × ℕ) : Prop :=
  ∀ i < M, (t i).2 < cols.length ∧
    Boxed (szL r.dim (olc w)) (szL r.dim (olc (cols.getD (t i).2 ([], 0)).1)) (t i).1

end Values

/-! ### The column table -/

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C}

/-- **A column table of the odd branch in a flat reading** (Section 43 with Theorem 44.2) at the flat unit `eta` of the
reference, for the cyclic datum `cc`, the codes `cL` of the carriers `V` (`false`) and `Vᵛ` (`true`) and the
encodings `iota` of the sorts: the encodings of the carriers, the images of their cups, the columns, `M` terms
(coefficient, column) for every row (the empty row, the join row of two columns, the bend row of a column at the cup
of a carrier, the leaf row of every leaf of the column form) and the decoding of the tested word `V^{2h}`, with the
identities of the column form at these values. -/
structure FlatTab (r : FlatCat d) (eta : FM) (cc : CycCode) [NeZero cc.2.2.1] (cL : Bool → ℕ)
    (iota : OddSort (2 ^ (cc.1 + 1)) → FM) where
  /-- The number of terms of every row. -/
  M : ℕ
  M_pos : 0 < M
  /-- The encodings of the carriers. -/
  enc : Bool → FM
  /-- The images of the carrier cups. -/
  cup : Bool → FM
  /-- The columns: the codes of their words and the columns. -/
  cols : List (List ℕ × FM)
  emptyT : ℕ → FM × ℕ
  joinT : ℕ → ℕ → ℕ → FM × ℕ
  bendT : Bool → ℕ → ℕ → FM × ℕ
  leafT : OddLeafRow cc → ℕ → FM × ℕ
  /-- The decoding of the tested word. -/
  dec : FM
  enc_boxed : ∀ b, Boxed (r.dim (cL b)) (litQ cc) (enc b)
  cup_boxed : ∀ b, Boxed (szL r.dim [cL b, cL (!b)]) (r.dim r.u) (cup b)
  /-- **The cups intertwine the encodings with the literal cups** (Rows (I)): `g η̂ = J_{y y^∨} t`. -/
  cup_intw : ∀ b, fmul (szL r.dim [cL b, cL (!b)]) (r.dim r.u) 1 (cup b) eta =
    fmul (szL r.dim [cL b, cL (!b)]) (litQ cc * litQ cc) 1 (encL r cL enc (litQ cc) eta [b, !b]) (cupLit cc b)
  /-- `g^† J_{y y^∨} = η̂ t^†`. -/
  cup_intw' : ∀ b, fmul (r.dim r.u) (szL r.dim [cL b, cL (!b)]) (litQ cc * litQ cc)
      (fadj (szL r.dim [cL b, cL (!b)]) (r.dim r.u) (cup b)) (encL r cL enc (litQ cc) eta [b, !b]) =
    fmul (r.dim r.u) 1 (litQ cc * litQ cc) eta (fadj (litQ cc * litQ cc) 1 (cupLit cc b))
  col_boxed : ∀ a ∈ cols, Boxed (szL r.dim (olc a.1)) 1 a.2
  /-- The columns are fixed by the projections of their words. -/
  col_fix : ∀ a ∈ cols, fmul (szL r.dim (olc a.1)) (szL r.dim (olc a.1)) 1 (r.fP (olc a.1)) a.2 = a.2
  empty_typed : TermsTyped r cols M [] emptyT
  empty_rel : eta = termsL r cols M [] emptyT
  join_typed : ∀ a < cols.length, ∀ b < cols.length,
    TermsTyped r cols M ((cols.getD a ([], 0)).1 ++ (cols.getD b ([], 0)).1) (joinT a b)
  join_rel : ∀ a < cols.length, ∀ b < cols.length, joinL r (cols.getD a ([], 0)) (cols.getD b ([], 0)) =
    termsL r cols M ((cols.getD a ([], 0)).1 ++ (cols.getD b ([], 0)).1) (joinT a b)
  bend_typed : ∀ y, ∀ a < cols.length,
    TermsTyped r cols M (cL y :: ((cols.getD a ([], 0)).1 ++ [cL (!y)])) (bendT y a)
  bend_rel : ∀ y, ∀ a < cols.length,
    bendL r (litQ cc) (cL y) (cL (!y)) (enc y) (enc (!y)) (cupLit cc y) (cols.getD a ([], 0)) =
      termsL r cols M (cL y :: ((cols.getD a ([], 0)).1 ++ [cL (!y)])) (bendT y a)
  leaf_typed : ∀ ρ, TermsTyped r cols M ((leafWordD cc (some ρ)).map cL) (leafT ρ)
  leaf_rel : ∀ ρ, fmul (szL r.dim (olc ((leafWordD cc (some ρ)).map cL))) (litQ cc ^ (leafWordD cc (some ρ)).length) 1
      (encL r cL enc (litQ cc) eta (leafWordD cc (some ρ))) (leafLit cc iota (some ρ)) =
    termsL r cols M ((leafWordD cc (some ρ)).map cL) (leafT ρ)
  dec_boxed : Boxed (litQ cc * litQ cc) (szL r.dim (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false))) dec
  /-- **The decoding is a left inverse** of the encoding of `V^{2h}` followed by `ι_{L,0} ⊗ ι_{L,0}`
  (the decoded span). -/
  dec_left : fmul (litQ cc * litQ cc) (szL r.dim (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false)))
      (litQ cc * litQ cc) dec
      (fmul (szL r.dim (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false))) (litQ cc ^ (2 * 2 ^ (cc.1 + 1)))
        (litQ cc * litQ cc) (encL r cL enc (litQ cc) eta (List.replicate (2 * 2 ^ (cc.1 + 1)) false))
        (testedPull cc iota)) = fid (litQ cc * litQ cc)

end Table

end SymPlGH.Decision.Compile.Bal.OddCol
