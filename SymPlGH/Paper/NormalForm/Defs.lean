module

public import SymPlGH.Structure.Grid.Ising
public import SymPlGH.Paper.Statement.Defs

@[expose] public section

noncomputable section

/-!
# The normal form of a block, entry by entry

A *nonbipartite block in normal form* has as colours the triples `x = (s, a, k)`
with `s ∈ 𝔽₂^e` (the bit vector), `a ∈ [m]` (the index) and `k ∈ [t]` (the twin
number), and entries

  `A(x, y) = λ · ∏_j κ_j^{[s_j ≠ s'_j]} · H(a, a') · ρ_k ρ_{k'} · θ_x θ_y`

for `x = (s, a, k)`, `y = (s', a', k')`, where `λ ≠ 0` is the scalar, the
couplings `κ_j` of the Ising bits are not `0, ±1, ±i`, the Hadamard factor `H`
is a symmetric complex Hadamard matrix with root-of-unity entries, the
magnitudes `ρ_k` are nonzero and two of them differ by a root of unity only if
they are equal, and the phases `θ_x` are roots of unity. In matrix form this is
`λ θθᵀ ∘ (W(κ_1) ⊗ ⋯ ⊗ W(κ_e) ⊗ H ⊗ ρρᵀ)`.

The phases satisfy two laws on the *profiles*. The profile of the twin class
`(s, a)` at degree `d` has one component for each magnitude `r`, the sum of
`θ_{(s,a,k)}^d` over the twins `k` with `ρ_k = r`.
* *Profile law*: at every degree the profiles of the classes with bit vector
  `0` are multiples of one vector, each by a root of unity or by zero.
* *Sign law*: at every degree there is one `b(d) ∈ 𝔽₂^e`, the same for all
  indices, with `π_{s,a}(d) = (-1)^{b(d)·s} π_{0,a}(d)`.

A *bipartite block in normal form* is a rectangular matrix of the same shape
with rows `(s, a, k)` and columns `(s', a', k')`: the bits, couplings and the
square Hadamard factor (not necessarily symmetric) are shared; the numbers of
twins, the magnitudes and the phases are separate on the two sides, and each
side satisfies the two laws.

The *Hadamard part* of a form, for multiplicities `n_k` that are positive,
depend only on the magnitude and keep every nonzero profile from cancelling,
is the matrix `D(x, y) = θ_x θ_y H(a, a')` on the colours with bit vector `0`,
the colour `(0, a, k)` taken `n_k` times.

Theorem A's criterion: every block of the support of `M` is an isolated colour
or has a normal form whose Hadamard part has finite type
(`SatisfiesCriterion`, and `CriterionHolds` for the denotation of a
presentation over the algebraic numbers).
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

/-! ### Hadamard factors, profiles and the two laws -/

/-- A complex Hadamard matrix of order `m` with root-of-unity entries: every
entry is a root of unity and `H H* = m I`, where the conjugate of a root of unity
is its inverse. -/
def IsRootHadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ a b, IsOfFinOrder (H a b)) ∧
    ∀ a b, ∑ k, H a k * (H b k)⁻¹ = if a = b then (m : K) else 0

/-- Over the algebraic numbers this is the Hadamard condition of the twinned
Hadamard matrices of Theorem C. -/
theorem isRootHadamard_iff_isButsonHadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) Qbar) :
    IsRootHadamard H ↔ SymPlGH.Paper.IsButsonHadamard H := by
  simp only [IsRootHadamard, SymPlGH.Paper.IsButsonHadamard, SymPlGH.Paper.IsRootOfUnity,
    isOfFinOrder_iff_pow_eq_one]

open Classical in
/-- **The profile** `π_{s,a}(d)` of the twin class `(s, a)` at degree `d`: its
component at `r` is the sum of `θ_{(s,a,k)}^d` over the twins `k` of magnitude
`ρ_k = r` (zero when `r` is not a magnitude). -/
noncomputable def phaseProfile {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) (r : K) : K :=
  ∑ k, if magnitude k = r then phase s a k ^ d else 0

/-- **The profile law**: at every degree `d` there is a vector `π(d)` such that
the profile of every class `(0, a)` is `ε_a(d) π(d)` with `ε_a(d)` a root of
unity or zero. -/
def ProfileLaw {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) : Prop :=
  ∀ d : ℕ, ∃ π : K → K, ∀ a : Fin m, ∃ ε : K, (IsOfFinOrder ε ∨ ε = 0) ∧
    phaseProfile phase magnitude 0 a d = ε • π

/-- **The sign law**: at every degree `d` there is one `b(d) ∈ 𝔽₂^e`, the same
for all indices, such that `π_{s,a}(d) = (-1)^{b(d)·s} π_{0,a}(d)` for every bit
vector `s` and index `a`. -/
def SignLaw {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) : Prop :=
  ∀ d : ℕ, ∃ b : Fin e → Bool, ∀ (s : Fin e → Fin 2) (a : Fin m),
    phaseProfile phase magnitude s a d = signCharacter (K := K) b s • phaseProfile
      phase magnitude 0 a d

/-- Magnitudes in general position: nonzero, and two of them differ by a root
of unity only if they are equal (positive real magnitudes are an instance). -/
def MagnitudesReduced {t : ℕ} (magnitude : Fin t → K) : Prop :=
  (∀ k, magnitude k ≠ 0) ∧ ∀ k l, IsOfFinOrder (magnitude k / magnitude l) →
    magnitude k = magnitude l

/-- **Admissible multiplicities**: positive integers `n_k` depending only on
the magnitude `ρ_k`, such that `∑_k n_k θ_{(0,a,k)}^d ≠ 0` whenever the profile
of `(0, a)` at `d` is not zero. -/
def AdmissibleMultiplicities {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) (n : Fin t → ℕ) : Prop :=
  (∀ k, 0 < n k) ∧ (∀ k l, magnitude k = magnitude l → n k = n l) ∧
    ∀ a d, phaseProfile phase magnitude 0 a d ≠ 0 → ∑ k, (n k : K) * phase 0 a k ^ d ≠ 0

/-! ### The nonbipartite normal form -/

/-- **A nonbipartite block in normal form.** The colours are the triples
`(s, a, k)` of a bit vector `s ∈ 𝔽₂^e`, an index `a ∈ [m]` and a twin number
`k ∈ [t]`, and
`A((s,a,k), (s',a',k')) = λ ∏_j κ_j^{[s_j ≠ s'_j]} H(a,a') ρ_k ρ_{k'} θ_{(s,a,k)} θ_{(s',a',k')}`
with a nonzero scalar `λ`, couplings `κ_j ∉ {0, ±1, ±i}`, a symmetric complex
Hadamard factor `H` with root-of-unity entries, reduced magnitudes `ρ` and
root-of-unity phases `θ` obeying the profile law and the sign law. -/
structure NormalForm {X : Type} (A : X → X → K) where
  /-- The number `e` of Ising bits. -/
  bits : ℕ
  /-- The order `m` of the Hadamard factor. -/
  order : ℕ
  /-- The number `t` of twins in each twin class. -/
  twins : ℕ
  order_pos : 0 < order
  twins_pos : 0 < twins
  /-- Each colour is a triple (bit vector, index, twin number). -/
  colour : X ≃ (Fin bits → Fin 2) × Fin order × Fin twins
  scale : K
  scale_ne_zero : scale ≠ 0
  coupling : Fin bits → K
  coupling_ne_zero : ∀ j, coupling j ≠ 0
  /-- The coupling is not `±1` or `±i`. -/
  coupling_pow_four_ne_one : ∀ j, coupling j ^ 4 ≠ 1
  hadamard : Matrix (Fin order) (Fin order) K
  hadamard_isRootHadamard : IsRootHadamard hadamard
  hadamard_symm : ∀ a b, hadamard a b = hadamard b a
  magnitude : Fin twins → K
  magnitude_reduced : MagnitudesReduced magnitude
  phase : (Fin bits → Fin 2) → Fin order → Fin twins → K
  phase_root : ∀ s a k, IsOfFinOrder (phase s a k)
  entry : ∀ s a k s' a' k', A (colour.symm (s, a, k)) (colour.symm (s', a', k')) =
    scale * gridFactor coupling s s' * hadamard a a' * magnitude k * magnitude k' *
      phase s a k * phase s' a' k'
  profileLaw : ProfileLaw phase magnitude
  signLaw : SignLaw phase magnitude

/-- A block has a normal form. -/
def HasNormalForm {X : Type} (A : X → X → K) : Prop := Nonempty (NormalForm A)

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- Admissible multiplicities for the form (`AdmissibleMultiplicities`). -/
def Admissible (n : Fin F.twins → ℕ) : Prop := AdmissibleMultiplicities F.phase F.magnitude n

/-- The colours of the Hadamard part with multiplicities `n`: an index `a` and
one of the `n_k` copies of the twin `k`. -/
abbrev PartColour (n : Fin F.twins → ℕ) : Type := Fin F.order × (Σ k : Fin F.twins, Fin (n k))

/-- **The Hadamard part** with multiplicities `n`:
`D(x, y) = θ_{(0,a,k)} θ_{(0,a',k')} H(a, a')` on the colours with bit vector
`0`, the colour `(0, a, k)` taken `n_k` times. -/
def hadamardPart (n : Fin F.twins → ℕ) : Matrix (F.PartColour n) (F.PartColour n) K :=
  fun x y => F.phase 0 x.1 x.2.1 * F.phase 0 y.1 y.2.1 * F.hadamard x.1 y.1

end NormalForm

/-! ### The bipartite normal form -/

/-- **A bipartite block in normal form.** Rows are triples `(s, a, k)` and
columns triples `(s', a', k')` over the same bits and indices, and
`B((s,a,k), (s',a',k')) = λ ∏_j κ_j^{[s_j ≠ s'_j]} H(a,a') ρ_k ρ'_{k'} θ_{(s,a,k)} θ'_{(s',a',k')}`
with a nonzero scalar, couplings `κ_j ∉ {0, ±1, ±i}` shared by the two sides, a
square complex Hadamard factor with root-of-unity entries, and on each side its
own number of twins, reduced magnitudes and root-of-unity phases obeying the
profile law and the sign law. -/
structure BipartiteNormalForm {L R : Type} (B : L → R → K) where
  bits : ℕ
  order : ℕ
  rowTwins : ℕ
  colTwins : ℕ
  order_pos : 0 < order
  rowTwins_pos : 0 < rowTwins
  colTwins_pos : 0 < colTwins
  rowColour : L ≃ (Fin bits → Fin 2) × Fin order × Fin rowTwins
  colColour : R ≃ (Fin bits → Fin 2) × Fin order × Fin colTwins
  scale : K
  scale_ne_zero : scale ≠ 0
  coupling : Fin bits → K
  coupling_ne_zero : ∀ j, coupling j ≠ 0
  /-- The coupling is not `±1` or `±i`. -/
  coupling_pow_four_ne_one : ∀ j, coupling j ^ 4 ≠ 1
  hadamard : Matrix (Fin order) (Fin order) K
  hadamard_isRootHadamard : IsRootHadamard hadamard
  rowMagnitude : Fin rowTwins → K
  colMagnitude : Fin colTwins → K
  rowMagnitude_reduced : MagnitudesReduced rowMagnitude
  colMagnitude_reduced : MagnitudesReduced colMagnitude
  rowPhase : (Fin bits → Fin 2) → Fin order → Fin rowTwins → K
  colPhase : (Fin bits → Fin 2) → Fin order → Fin colTwins → K
  rowPhase_root : ∀ s a k, IsOfFinOrder (rowPhase s a k)
  colPhase_root : ∀ s a k, IsOfFinOrder (colPhase s a k)
  entry : ∀ s a k s' a' k', B (rowColour.symm (s, a, k)) (colColour.symm (s', a', k')) =
    scale * gridFactor coupling s s' * hadamard a a' * rowMagnitude k * colMagnitude k' *
      rowPhase s a k * colPhase s' a' k'
  rowProfileLaw : ProfileLaw rowPhase rowMagnitude
  rowSignLaw : SignLaw rowPhase rowMagnitude
  colProfileLaw : ProfileLaw colPhase colMagnitude
  colSignLaw : SignLaw colPhase colMagnitude

/-- A rectangular block has a bipartite normal form. -/
def HasBipartiteNormalForm {L R : Type} (B : L → R → K) : Prop := Nonempty (BipartiteNormalForm B)

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- Admissible multiplicities on the rows. -/
def RowAdmissible (n : Fin F.rowTwins → ℕ) : Prop :=
  AdmissibleMultiplicities F.rowPhase F.rowMagnitude n

/-- Admissible multiplicities on the columns. -/
def ColAdmissible (n : Fin F.colTwins → ℕ) : Prop :=
  AdmissibleMultiplicities F.colPhase F.colMagnitude n

/-- The row colours of the Hadamard part with multiplicities `n`. -/
abbrev RowPartColour (n : Fin F.rowTwins → ℕ) : Type :=
    Fin F.order × (Σ k : Fin F.rowTwins, Fin (n k))

/-- The column colours of the Hadamard part with multiplicities `n'`. -/
abbrev ColPartColour (n' : Fin F.colTwins → ℕ) : Type :=
  Fin F.order × (Σ k : Fin F.colTwins, Fin (n' k))

/-- **The Hadamard part** of a bipartite form with multiplicities `n, n'`:
`D(x, y) = θ_{(0,a,k)} θ'_{(0,a',k')} H(a, a')` on the rows and columns with bit
vector `0`, each taken as often as its multiplicity says. -/
def hadamardPart (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    Matrix (F.RowPartColour n) (F.ColPartColour n') K :=
  fun x y => F.rowPhase 0 x.1 x.2.1 * F.colPhase 0 y.1 y.2.1 * F.hadamard x.1 y.1

end BipartiteNormalForm

/-! ### The criterion of Theorem A -/

/-- The support graph of a matrix: two distinct colours are adjacent when an
entry between them is nonzero. -/
def supportAdjacency {X : Type} (M : X → X → K) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y => M x y ≠ 0

/-- The block of the support containing the colour `x`: the colours joined to
`x` by a path of nonzero entries. -/
def supportBlock {X : Type} (M : X → X → K) (x : X) : Set X :=
  {y | (supportAdjacency M).Reachable x y}

/-- An isolated colour: a block of one colour `x` with `M(x, x) = 0`. -/
def IsIsolatedColour {X : Type} (M : X → X → K) (C : Set X) : Prop :=
  ∃ x, C = {x} ∧ M x x = 0

/-- A nonbipartite block has a normal form whose Hadamard part, for some
admissible multiplicities, has finite type. -/
def HasFiniteTypeNormalForm {X : Type} (A : X → X → K) : Prop :=
  ∃ (F : NormalForm A) (n : Fin F.twins → ℕ), F.Admissible n ∧
    SymPlGH.Paper.FiniteType (F.hadamardPart n)

/-- A bipartite block has a normal form whose Hadamard part, for some
admissible multiplicities, has finite type. -/
def HasFiniteTypeBipartiteNormalForm {L R : Type} (B : L → R → K) : Prop :=
  ∃ (F : BipartiteNormalForm B) (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ),
    F.RowAdmissible n ∧ F.ColAdmissible n' ∧
      SymPlGH.Paper.FiniteTypeBlock (F.hadamardPart n n')

/-- The condition of Theorem A on one block `C` of the support: it is an
isolated colour, or the matrix on `C` has a nonbipartite normal form whose
Hadamard part has finite type, or `C` splits into two sides with zero entries
inside each side and the rectangular matrix between the sides has a bipartite
normal form whose Hadamard part has finite type. -/
def BlockCriterion {X : Type} (M : X → X → K) (C : Set X) : Prop :=
  IsIsolatedColour M C ∨
    HasFiniteTypeNormalForm (fun x y : C => M x y) ∨
    ∃ side : C → Bool, (∀ x y : C, side x = side y → M x y = 0) ∧
      HasFiniteTypeBipartiteNormalForm
        (fun (x : {x : C // side x = false}) (y : {y : C // side y = true}) => M x y)

/-- **The criterion of Theorem A**: every block of the support of `M` is an
isolated colour or has a normal form whose Hadamard part has finite type. -/
def SatisfiesCriterion {X : Type} (M : X → X → K) : Prop :=
  ∀ x, BlockCriterion M (supportBlock M x)

/-- The criterion of Theorem A for a presentation, read on its matrix over the
algebraic numbers. -/
def CriterionHolds {q : ℕ} (P : Presentation q) : Prop :=
  SatisfiesCriterion P.denotation.table

end SymPlGH.Paper
