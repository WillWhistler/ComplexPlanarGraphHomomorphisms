module

public import SymPlGH.Evaluation.Odd.Record.Compiler

/-!
# Selected letters as partial Morita lines over the blocks of the reference

After the selection of positions every letter is a partial Morita line between typed reference algebras
(Lemma 13.23); the partial bijections of the words at their positions, and the selected letters at their blocks in
fixed unitary identifications of the simple bimodules, are as in Section 14.

For a record datum `R`:

* (i) **Wedderburn coordinates of the reference**: simple blocks `b` of positive sizes `n_b`, matrix
  units `e_(b,j,k)` multiplying as matrix units, adjoint to each other under the involution, summing
  on the diagonal to the unit, orthogonal in the Hermitian product of the coordinates with
  `‖e_(b,j,k)‖² = n_b` (Lemmas 13.19 and 13.28), with the coordinates of every element.
* (ii) **The selected letters**: for every letter `a`, reader slot `i` and pair of blocks
  `(b, c)`, a multiplicity and orthonormal families `w_(a,i,b,c,μ)(j,k)`, `j < n_b`, `k < n_c`, in
  `F(Y_a) = R ⊗ Y_a`, read by the reader `Θ_i`, on which the reference acts on both sides as on the
  matrix units of `M_(n_b × n_c)`, and which span the range of `Θ_i`: the fixed identification
  `z_b Θ_i F(Y_a) z_c ≅ M_(n_b × n_c) ⊗ ℂ^mult`. On the letters read as lines the multiplicities
  form a partial bijection of blocks with multiplicity at most one (a two-sided reader with
  rank-one fibres, Lemma 13.23); the unread rail letters of the probes (Lemma 14.37:
  `A_(bc) = ℂ^(d_b) ⊗ V_(bc) ⊗ (ℂ^(d_c))^*`) carry multiplicities.

The products over relative tensor products (Lemma 13.23) are consequences of (i)–(ii) and of the
passages of the datum; they are stated on this structure, not as further data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} (R : RecordDatum L)

namespace RecordDatum

/-- The Hermitian product on `F(Y_a) = R ⊗ Y_a`. -/
def inner {X : Type} [Fintype X] (v w : X → L.K) : L.K := ∑ p, R.conj (v p) * w p

/-- The left action of `R` on `F(Y_a)`: left multiplication on the reference factor. -/
def actLeft (a : Fin R.letters) (z : R.Reg → L.K) (v : R.Reg × Fin (R.letterDim a) → L.K) :
    R.Reg × Fin (R.letterDim a) → L.K :=
  fun p => ∑ q, R.leftMul z p.1 q * v (q,p.2)

/-- The right action of `R` on `F(Y_a)` through the passage (`rightAct`). -/
def actRight (a : Fin R.letters) (v : R.Reg × Fin (R.letterDim a) → L.K) (z : R.Reg → L.K) :
    R.Reg × Fin (R.letterDim a) → L.K :=
  fun p => ∑ q, ∑ s, R.rightAct a p (q,s) * v q * z s

end RecordDatum

/-- **The selected letters of a record datum as partial Morita lines** (Lemma 13.23). -/
structure MoritaLines (laws : R.Laws) where
  /-- (i) The simple blocks of the reference and their sizes. -/
  blocks : ℕ
  size : Fin blocks → ℕ
  /-- The matrix units `e_(b,j,k)`. -/
  unit : (b : Fin blocks) → Fin (size b) → Fin (size b) → (R.Reg → L.K)
  unit_mul : ∀ b j k b' j' k', R.prod (unit b j k) (unit b' j' k') =
    if h : b = b' then (if k = (h ▸ j') then unit b j (h ▸ k') else 0) else 0
  unit_star : ∀ b j k, R.star (unit b j k) = unit b k j
  unit_sum : ∑ b, ∑ j, unit b j j = R.unit
  /-- The coordinates of an element in the matrix units. -/
  coord : (R.Reg → L.K) → (b : Fin blocks) → Fin (size b) → Fin (size b) → L.K
  expand : ∀ z, z = ∑ b, ∑ j, ∑ k, coord z b j k • unit b j k
  coord_unit : ∀ b j k b' j' k', coord (unit b j k) b' j' k' =
    if h : b = b' then (if (h ▸ j) = j' ∧ (h ▸ k) = k' then 1 else 0) else 0
  /-- The matrix units are nonzero (no block of the reference is zero). -/
  unit_ne : ∀ b j k, unit b j k ≠ 0
  /-- Every block has positive size. -/
  size_pos : ∀ b, 0 < size b
  /-- The matrix units are orthogonal in the Hermitian product of the coordinates of `R`, with
  `‖e_(b,j,k)‖² = n_b` (Lemma 13.23: `R` is a special dagger Frobenius algebra with `‖1_R‖² = dim R`;
  Lemma 13.19). -/
  unit_inner : ∀ b j k b' j' k', R.inner (unit b j k) (unit b' j' k') =
    if h : b = b' then (if (h ▸ j) = j' ∧ (h ▸ k) = k' then (size b : L.K) else 0) else 0
  /-- (ii) The multiplicity of the selected letter `Θ_i F(Y_a)` at the pair of blocks `(b, c)`:
  `z_b Θ_i F(Y_a) z_c ≅ M_(n_b × n_c) ⊗ ℂ^(mult a i b c)`. -/
  mult : (a : Fin R.letters) → Fin (R.readerCount a) → Fin blocks → Fin blocks → ℕ
  /-- The letters read as partial Morita lines (Lemma 13.23): at every right block at most one
  left block, with multiplicity at most one. The unread rail letters of the probes are not lines. -/
  isLine : Fin R.letters → Prop
  line_partial : ∀ a, isLine a → ∀ i b b' c, 0 < mult a i b c → 0 < mult a i b' c → b = b'
  line_rankOne : ∀ a, isLine a → ∀ i b c, mult a i b c ≤ 1
  /-- The fixed identification at a pair: the image of the matrix unit `E_(j,k)` of
  `M_(n_b × n_c)` in the copy `μ`. -/
  line : (a : Fin R.letters) → (i : Fin (R.readerCount a)) → (b c : Fin blocks) →
    Fin (mult a i b c) → Fin (size b) → Fin (size c) → (R.Reg × Fin (R.letterDim a) → L.K)
  /-- The identification lies in the range of the reader. -/
  line_reader : ∀ a i b c μ j k, (R.reader a i) *ᵥ line a i b c μ j k = line a i b c μ j k
  /-- The reference acts on the left as on the matrix units of the left block. -/
  line_left : ∀ a i b c μ j k b' j' j'',
    R.actLeft a (unit b' j' j'') (line a i b c μ j k) =
      if h : b' = b then (if (h ▸ j'') = j then line a i b c μ (h ▸ j') k else 0) else 0
  /-- The reference acts on the right as on the matrix units of the right block. -/
  line_right : ∀ a i b c μ j k c' k' k'',
    R.actRight a (line a i b c μ j k) (unit c' k' k'') =
      if h : c' = c then (if (h ▸ k') = k then line a i b c μ j (h ▸ k'') else 0) else 0
  /-- The identification is unitary. -/
  line_orthonormal : ∀ a i b c μ j k b' c' μ' j' k',
    R.inner (line a i b c μ j k) (line a i b' c' μ' j' k') =
      if h : b = b' ∧ c = c' then
        (if (h.1 ▸ h.2 ▸ μ) = μ' ∧ (h.1 ▸ j) = j' ∧ (h.2 ▸ k) = k' then 1 else 0) else 0
  /-- The identifications span the range of the reader. -/
  reader_expand : ∀ a i (v : R.Reg × Fin (R.letterDim a) → L.K),
    (R.reader a i) *ᵥ v = ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k, R.inner (line a i b c μ j k) v • line a i b c μ j k

end SymPlGH.Evaluation.Odd.Record
