module

public import SymPlGH.Evaluation.Summation.Common

/-!
# The two numerical tasks of Theorem 15.22 as programs

Theorem 15.22: take a word of sites and two partitions of
it into blocks of bounded size, each in a given order, and on every block of each partition a homogeneous
spinor from a fixed finite list whose coordinates are algebraic in the fixed coordinates of the sites; let `a`
and `b` be the products of the spinors of the first and of the second partition, each brought to the order of
the word by graded permutations. For fixed data: (a) `b^* a` can be computed in polynomial time; (b) with `P`
the first product of densities and `Q` the second product on a subset of the sites, extended by the identity
on the remaining sites, it can be decided in polynomial time whether `Tr(P (Q ⊗ I))` vanishes.

This file states the two tasks exactly, as programs over a record field `L` with a
conjugation `conj`, on explicit inputs.

* `SiteAlphabet`: the fixed finite list of site types, with their spin dimensions and the
  parities of the spin basis vectors.
* `SpinorList`: the fixed finite list of block spinors, each with the ordered site types of
  its block and its coordinates (a function of the list of basis indices of its sites).
* `RawProductPair`: a word of site types and two block lists; a block is a spinor index and
  the list of word positions it occupies, in the order of its sites.
* `productValue`: the coordinate of the product state of a block list at an assignment of
  basis indices to the word, with the Koszul sign of the graded permutation carrying the
  concatenated blocks to the order of the word.
* `OverlapInstance`, `overlapValue`, `OverlapProgram`: task (a); both block lists cover the
  word, and the program returns `b^* a = ∑_x conj(b(x)) a(x)`.
* `ZeroTestInstance`, `blockPartialOverlap`, `ZeroTestProgram`: task (b); the first block list
  covers the word and the second covers a subset `S` of it, and the program decides whether
  every partial overlap `(b^* ⊗ I) a` vanishes, which is the vanishing of `Tr(P (Q ⊗ I))`
  (`Overlap.trace_mul_kronecker_one_eq_zero_iff`). Here `b ⊗ I` is placed on the word by
  graded permutation: `b` is read as a product state on the whole word, with the Koszul sign
  `crossExponent` of the sites of `b` against the other sites before them, so that
  `∑_w |G(w)|² = Tr(P (Q ⊗ I))` up to the fixed count of the sites of `b`
  (`Programs.ZeroTestDoubling`).

The inputs are lists of natural numbers; a basis index outside the spin dimension of its site
is never summed over. The validity conditions are part of the input type, so a program is
only asked for valid inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- The fixed finite list of site types of Theorem 15.22: the spin dimension of each type and the
parity of each spin basis vector. -/
structure SiteAlphabet where
  types : ℕ
  spin : Fin types → ℕ
  parity : Fin types → ℕ → ZMod 2

/-- The fixed finite list of homogeneous block spinors of Theorem 15.22 over the field `L`: for each
spinor the ordered site types of its block and its coordinate at each list of basis
indices of those sites. -/
structure SpinorList (L : ExactFieldPresentation) (S : SiteAlphabet) where
  size : ℕ
  sites : Fin size → List (Fin S.types)
  coeff : Fin size → List ℕ → L.K

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- A block: the index of its spinor and the word positions of its sites, in order. -/
abbrev Block (m : ℕ) := Fin m × List ℕ

/-- The raw data of a pair of product states: the word of site types and two block lists. -/
abbrev RawProductPair (S : SiteAlphabet) (m : ℕ) :=
  List (Fin S.types) × (List (Block m) × List (Block m))

/-- The positions occupied by a block list, in the concatenated order of its blocks. -/
def positions {m : ℕ} (blocks : List (Block m)) : List ℕ := blocks.flatMap Prod.snd

/-- Every block of the list sits on positions of the word whose site types are those of its
spinor, and no position is used twice. -/
def BlocksFit (spinors : SpinorList L S) (word : List (Fin S.types))
    (blocks : List (Block spinors.size)) : Prop :=
  (positions blocks).Nodup ∧
    ∀ block ∈ blocks, block.2.map (fun p => word[p]?) = (spinors.sites block.1).map some

/-- The blocks cover the whole word. -/
def BlocksCover (spinors : SpinorList L S) (word : List (Fin S.types))
    (blocks : List (Block spinors.size)) : Prop :=
  BlocksFit spinors word blocks ∧ ∀ p, p ∈ positions blocks ↔ p < word.length

/-- An assignment of spin basis indices to the positions of the word. -/
abbrev Assignment (word : List (Fin S.types)) :=
  (i : Fin word.length) → Fin (S.spin word[i])

/-- The basis index at position `p` (zero off the word). -/
def letterAt {word : List (Fin S.types)} (x : Assignment word) (p : ℕ) : ℕ :=
  if h : p < word.length then (x ⟨p, h⟩).val else 0

/-- The parity of the basis vector at position `p`. -/
def parityAt {word : List (Fin S.types)} (x : Assignment word) (p : ℕ) : ZMod 2 :=
  if h : p < word.length then S.parity word[p] (x ⟨p, h⟩).val else 0

/-- The Koszul exponent of carrying the factors, listed in the order `order`, to the order
of the word: the sum of the products of the parities over the inverted pairs. -/
def koszulExponent {word : List (Fin S.types)} (x : Assignment word) (order : List ℕ) : ZMod 2 :=
  ∑ a : Fin order.length, ∑ b : Fin order.length,
    if a < b ∧ order[b] < order[a] then parityAt x order[a] * parityAt x order[b] else 0

/-- `(-1)^e` in `L`. -/
def signOf (L : ExactFieldPresentation) (e : ZMod 2) : L.K := if e = 0 then 1 else -1

/-- **The coordinate of a product state** at the assignment `x`: the product of the spinor
coordinates of the blocks, carried to the order of the word with its Koszul sign. -/
def productValue (spinors : SpinorList L S) {word : List (Fin S.types)}
    (blocks : List (Block spinors.size)) (x : Assignment word) : L.K :=
  signOf L (koszulExponent x (positions blocks)) *
    (blocks.map fun block => spinors.coeff block.1 (block.2.map (letterAt x))).prod

/-- Valid inputs of task (a): both block lists cover the word. -/
def OverlapValid (spinors : SpinorList L S) (raw : RawProductPair S spinors.size) : Prop :=
  BlocksCover spinors raw.1 raw.2.1 ∧ BlocksCover spinors raw.1 raw.2.2

/-- Valid inputs of task (b): the first block list covers the word, the second fits it. -/
def ZeroTestValid (spinors : SpinorList L S) (raw : RawProductPair S spinors.size) : Prop :=
  BlocksCover spinors raw.1 raw.2.1 ∧ BlocksFit spinors raw.1 raw.2.2

/-- The encoding of raw pairs. -/
def rawProductPairBits (S : SiteAlphabet) (m : ℕ) : BitEncoding (RawProductPair S m) :=
  prodBitEncoding (listBitEncoding (finBitEncoding S.types))
    (prodBitEncoding
      (listBitEncoding (prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding)))
      (listBitEncoding (prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding))))

/-- The inputs of task (a). -/
abbrev OverlapInstance (spinors : SpinorList L S) := {raw // OverlapValid spinors raw}

/-- The inputs of task (b). -/
abbrev ZeroTestInstance (spinors : SpinorList L S) := {raw // ZeroTestValid spinors raw}

/-- The bit encoding of `OverlapInstance spinors`. -/
def overlapInstanceBits (spinors : SpinorList L S) : BitEncoding (OverlapInstance spinors) :=
  (rawProductPairBits S spinors.size).restrict (OverlapValid spinors)

/-- The bit encoding of `ZeroTestInstance spinors`. -/
def zeroTestInstanceBits (spinors : SpinorList L S) : BitEncoding (ZeroTestInstance spinors) :=
  (rawProductPairBits S spinors.size).restrict (ZeroTestValid spinors)

/-- **(for Theorem 15.22), the value.** `b^* a = ∑_x conj(b(x)) a(x)`. -/
def overlapValue (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (raw : RawProductPair S spinors.size) : L.K :=
  ∑ x : Assignment raw.1, conj (productValue spinors raw.2.2 x) * productValue spinors raw.2.1 x

/-- Two assignments agree off the positions of the second block list. -/
def AgreeOff {word : List (Fin S.types)} (covered : List ℕ) (x w : Assignment word) : Prop :=
  ∀ i : Fin word.length, i.val ∉ covered → x i = w i

/-- The exponent of the graded sign of `b ⊗ I` on the word: the sum of `|x_i| |x_j|` over the
positions `i < j` with `j` covered by `b` and `i` not covered. It is the Koszul exponent of the
order "positions of `b`, then the other positions increasing" beyond that of the positions of
`b` alone. -/
def crossExponent {word : List (Fin S.types)} (x : Assignment word) (covered : List ℕ) :
    ZMod 2 := by
  classical
  exact ∑ i : Fin word.length, ∑ j : Fin word.length,
    if i.val ∉ covered ∧ j.val ∈ covered ∧ i < j then parityAt x i * parityAt x j else 0

/-- **(Lemma 15.23), the partial overlap** `((b^* ⊗ I) a)` at the indices of `w` off the
sites of `b`, with `b ⊗ I` placed on the word by graded permutation: `b` is read as a product
state on the whole word, `crossExponent` being the sign of its sites against the other sites
before them. Then `∑_w |G(w)|²` is `Tr(P (Q ⊗ I))` for the densities `P = a a^*` and
`Q = b b^*`, up to the count of the sites of `b` (`Programs.ZeroTestDoubling`). -/
def blockPartialOverlap (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (raw : RawProductPair S spinors.size) (w : Assignment raw.1) : L.K := by
  classical
  exact ∑ x : Assignment raw.1,
    if AgreeOff (positions raw.2.2) x w then
      conj (signOf L (crossExponent x (positions raw.2.2)) * productValue spinors raw.2.2 x) *
        productValue spinors raw.2.1 x
    else 0

/-- **(for Theorem 15.22) as a program**: the overlap of two product states on a word, for the fixed
site and spinor lists. -/
structure OverlapProgram (spinors : SpinorList L S) (conj : L.K →+* L.K) where
  program : Program (OverlapInstance spinors) L.K (overlapInstanceBits spinors)
    L.toValueCodecPresentation.bitEncoding
  correct : ∀ inst, program.run inst = overlapValue spinors conj inst.val

/-- **(Lemma 15.23) as a program**: the zero test of `Tr(P (Q ⊗ I))`, that is of every partial
overlap, for the fixed site and spinor lists. -/
structure ZeroTestProgram (spinors : SpinorList L S) (conj : L.K →+* L.K) where
  program : Program (ZeroTestInstance spinors) Bool (zeroTestInstanceBits spinors) boolBitEncoding
  correct : ∀ inst, program.run inst = true ↔ ∀ w, blockPartialOverlap spinors conj inst.val w = 0

end SymPlGH.Evaluation.Odd.Overlap
