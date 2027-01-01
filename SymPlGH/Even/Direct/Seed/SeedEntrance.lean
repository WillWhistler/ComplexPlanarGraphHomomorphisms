module

public import SymPlGH.Even.Direct.Seed.SeedSums
public import SymPlGH.Even.Direct.CompletedRecipe

/-!
# The entrance coupons of the replay table

See Lemmas 14.13, 14.20 and 14.21, with Lemma 14.3. After the source-one entrance
(Lemma 14.20) and the reader entrance (Section 14) the old part of the network of an input is built from
finitely many coupons fixed with the datum. Read in the coordinates of the replay table, they are:

* the **strings** `str s j` (`1 ≤ j ≤ N`): the word that carries the carry `W_(s,-j)` after
  Lemma 14.21, with the coordinates `vec s j x` of the class vector `v_(C(x))^(-j)` of a colour
  `x` (for the shore L through the square comparison, Lemmas 14.13 and 14.21); `str s 1` is the
  letter `W` dropped on an edge of `E_-`;
* the **matched identity** of the own passage on a string (Lemmas 14.3, 14.13 and 14.21):
  the strand of colour `i` crosses the string carrying `v_(C(i))` without changing colour;
* the **junctions** `jn s j`: the split `μ^W*` of Lemma 14.21 on strings, completed as owners, `W_(-j) → W_(-1) ⊗
  W_(-(j-1))` (the grade read modulo `N`);
* the **vertex states**: for every normalized state `f` of a shore and every grade `j`, the
  decoder `k'_f` of Lemma 14.21 and the completed old state on `str s j ++ Z_f` (Lemma 14.20), whose
  contraction is `c · f(a) · γ(a)^j · v_(C(a))^(-j) ⊗ e_a` (the moment `β_v` of Lemma 14.13);
* the **edge coupon** `k` of Lemma 14.21 on `W_R ⊗ W_L`, with `γ_L(x) γ_R(y) κ(x, y) = e · H_(xy)^2`
  (Lemma 14.13).

Every label is a coupon of the table read as a state on its port word; the old labels are
natural for both physical passages by the laws of the table (`ReplayTable.couponNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The predecessor grade on strings: `W_(-j) = W_(-1) ⊗ W_(-(j-1))`, the grade read in
`{1, …, N}` (`W_(-1) ⊗ W_(0)` at `j = 1`, the grade `0` written `N`). -/
def predGrade (N j : ℕ) : ℕ := if j = 1 then N else j - 1

/-- The grade `j ∈ {1, …, N}` of `r ≥ 1` remaining letters. -/
def gradeOf (N r : ℕ) : ℕ := (r - 1) % N + 1

/-- **The entrance coupons** (Lemmas 14.20 and 14.13), in the coordinates of the replay table
`T` over `K'`, for the datum with the field `Fld` and the block `block` (an extension
`ι : Fld → K'`). `field s n` are the normalized vertex states of the shore `s`
(`true` the shore R). -/
structure EntranceCoupons {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
    {Fld : Type} [Field Fld] (ι : Fld →+* K') (block : ℕ → ℕ → Fld) (field : Bool → ℕ → ℕ → Fld) where
  N : ℕ
  N_pos : 0 < N
  /-- The padded strings (for Lemma 14.13): `W_1 … W_j` with the pad of the identity current
  back to the source one. -/
  str : Bool → ℕ → Word
  strOld : ∀ s j, ∀ a ∈ str s j, a.1 ∈ T.oldLetters
  /-- Every string is an H-packet word, based at the source one. -/
  strBased : ∀ s j, 1 ≤ j → j ≤ N → PathChain T.letterPath 1 (str s j)
  vec : Bool → ℕ → ℕ → List ℕ → K'
  /-- The matched identity of the own passage on a string (for Lemma 14.13), in the costate form:
  the vector `vec s j i` is read on the output index of the block, `Σ_y vec(y) h^Y_{k i}(y, y') = [k = i] vec(y')`
  (the seed tail strip contracts `vec` at its port `Y in`, the output of the passage, Theorem 14.1). -/
  matched : ∀ s j, 1 ≤ j → j ≤ N → ∀ i k, i < T.q → k < T.q → ∀ y', Valid T.alphabet.dim (str s j) y' →
    sumOver T.alphabet.dim (str s j) (fun y => vec s j i y * wordBlock T.q (T.pass s) (str s j) k i y y') =
      if k = i then vec s j i y' else 0
  /-- The word program of the fixed recipes of the entrance, the prefix of the word program of the
  seed. -/
  fixedWords : WordProgram
  /-- The words of the prefix are words of old letters. -/
  fixedOld : ∀ w < fixedWords.length, ∀ a ∈ fixedWords.word w, a.1 ∈ T.oldLetters
  /-- The completed junctions `J_T(ω_B ⊗ ω_A)` (for Lemma 14.13) as owner
  recipes over the prefix, in the normal form 18.7.a. -/
  jn : Bool → ℕ → Expr
  jnWithin : ∀ s j, (jn s j).Within fixedWords.length
  jnLabels : ∀ s j, ∀ l ∈ (jn s j).labels, l ∈ T.oldLabels
  jnNormal : ∀ s j, T.OwnerNormalForm fixedWords (jn s j)
  jnValue : ∀ s j, 1 ≤ j → j ≤ N → ∀ x, x < T.q → ∀ w y'', Valid T.alphabet.dim (str s 1) w →
    Valid T.alphabet.dim (str s (predGrade N j)) y'' →
    sumOver T.alphabet.dim (str s j) (fun y =>
      (jn s j).eval T.alphabet fixedWords (y ++ (w.reverse ++ y''.reverse)) [] * vec s j x y) =
      vec s 1 x w * vec s (predGrade N j) x y''
  /-- The number of normalized vertex states of each shore. -/
  fieldCount : Bool → ℕ
  /-- The grade of a normalized state: the grade `m` modulo `N` fixed by its charge `-2m`
  (Lemmas 14.3 and 14.13). -/
  grade : Bool → ℕ → ℕ
  grade_pos : ∀ s n, 1 ≤ grade s n
  grade_le : ∀ s n, grade s n ≤ N
  /-- The decoder `k'_f` (for Lemma 14.13) of the state `n` at its grade and its input word `Z_f`. -/
  dec : Bool → ℕ → ℕ
  decMem : ∀ s n, dec s n ∈ T.decoders s
  zword : Bool → ℕ → Word
  zOld : ∀ s n, ∀ a ∈ zword s n, a.1 ∈ T.oldLetters
  /-- The input word of a decoder is an H-packet word, based at the source one (for Lemma 14.13). -/
  zBased : ∀ s n, n < fieldCount s → PathChain T.letterPath 1 (zword s n)
  /-- The input word of a decoder is not empty (Lemma 14.13: it holds the letter `Y_f`). -/
  zwordNe : ∀ s n, n < fieldCount s → zword s n ≠ []
  /-- The completed vertex state `J_T(ω_B ⊗ ω_A)` (Lemma 14.20) as an owner recipe over the
  prefix, in the normal form 18.7.a. -/
  vnode : Bool → ℕ → Expr
  vnodeWithin : ∀ s n, (vnode s n).Within fixedWords.length
  vnodeLabels : ∀ s n, ∀ l ∈ (vnode s n).labels, l ∈ T.oldLabels
  vnodeNormal : ∀ s n, T.OwnerNormalForm fixedWords (vnode s n)
  /-- The vertex constants and the gauge `γ = β` of Lemma 14.13, a root of unity of order dividing `N`. -/
  vconst : Bool → ℕ → Fld
  vconst_ne : ∀ s n, vconst s n ≠ 0
  gauge : Bool → ℕ → K'
  gauge_pow : ∀ s x, x < T.q → gauge s x ^ N = 1
  /-- **The vertex state** (for Lemma 14.13): the completed state contracted with
  the decoder over `Z_f` is `c · f(a) · γ(a)^j · v_(C(a))^(-j)` on the string. -/
  vertexValue : ∀ s n, n < fieldCount s → ∀ a, a < T.q → ∀ t, Valid T.alphabet.dim (str s (grade s n)) t →
    sumOver T.alphabet.dim (zword s n) (fun z =>
      (vnode s n).eval T.alphabet fixedWords (t.reverse ++ z.reverse) [] *
        T.alphabet.coupon (dec s n) [] (zword s n ++ [(T.L.strand s,false)]) (z ++ [a]) []) =
      ι (vconst s n) * ι (field s n a) * gauge s a ^ grade s n * vec s (grade s n) a t
  /-- The completed edge coupon `k` on `W_R ⊗ W_L` (for Lemma 14.13) as an owner recipe. -/
  edge : Expr
  edgeWithin : edge.Within fixedWords.length
  edgeLabels : ∀ l ∈ edge.labels, l ∈ T.oldLabels
  edgeNormal : T.OwnerNormalForm fixedWords edge
  /-- The constant of the edge identity. -/
  econst : Fld
  econst_ne : econst ≠ 0
  /-- **The square source** (Lemma 14.13): `γ_L(x) γ_R(y) κ(x,y) = e · H_(xy)^2`. -/
  edgeValue : ∀ x y, x < T.q → y < T.q →
    gauge false x * gauge true y *
      sumOver T.alphabet.dim (str true 1) (fun w => sumOver T.alphabet.dim (str false 1) (fun w' =>
        vec true 1 y w * edge.eval T.alphabet fixedWords (w ++ w') [] * vec false 1 x w')) =
      ι (econst * block x y ^ 2)
  /-- The Hadamard matrix of the table is the block of the datum. -/
  hadamard : ∀ a b, a < T.q → b < T.q → natEntry T.H a b = ι (block a b)
  /-- **The owners of the entrance are completed owners** (for Lemma 14.13): the two vacua, then the completed coupon
  and the cap of the vacuum word. -/
  jnShape : ∀ s j, ∃ lb la lc e₀ xB xA xc xIn xV w, jn s j = completedOwner lb la lc e₀ xB xA xc xIn xV w
  vnodeShape : ∀ s n, ∃ lb la lc e₀ xB xA xc xIn xV w, vnode s n = completedOwner lb la lc e₀ xB xA xc xIn xV w
  edgeShape : ∃ lb la lc e₀ xB xA xc xIn xV w, edge = completedOwner lb la lc e₀ xB xA xc xIn xV w

/-- **The vertex states of the datum** (Lemma 14.13: a field state scaled so that its nonzero values
have modulus one, the scalar being recorded; Section 14: the residue law of a legal
placement). For every shore `s`, every list of field marks (indices into `fieldsOf s`) and every
half-degree `m` at which the placement is legal (`legal s marks m`), the product of the marked
fields is a nonzero multiple `λ` of a normalized state `n` of the coupons, and the grade of that
state is the grade of `m`. -/
def EntranceCoupons.VertexStates {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'}
    {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
    (E : EntranceCoupons T ι block field) (fieldsOf : Bool → List (ℕ → Fld)) (legal : Bool → List ℕ → ℕ → Prop) :
    Prop :=
  ∀ s marks m, legal s marks m → ∃ n, n < E.fieldCount s ∧ E.grade s n = gradeOf E.N m ∧ ∃ lam : Fld, lam ≠ 0 ∧
    ∀ a, a < T.q → (marks.map fun k => ((fieldsOf s).getD k fun _ => 0) a).prod = lam * field s n a

end SymPlGH.Record.Direct
