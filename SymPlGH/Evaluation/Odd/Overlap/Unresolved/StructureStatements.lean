module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Statements
public import SymPlGH.Evaluation.Odd.Overlap.GradedDensity
public import SymPlGH.Algebra.Super.Statements
public import SymPlGH.Algebra.Super.Basic
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# The structure of the terminal case: the steps of Lemma 15.21 and the coordinates of Step 5

See Section 15.

The structure statement `TerminalStructure` (Statements.lean) is derived from five statements.
They are stated over the complex readings of actual tensors: `CActual C X Y` is the set of
nonzero complex multiples of the complex readings of the actual tensors from `X` to `Y`.

* `SiteFactorizationStatement` (Lemma 15.21 and Theorem 15.22): the site
  algebra `H_t = M_{n_t}(ℂ)` of a geometrically unresolved site is the graded tensor product of
  graded-simple factors, each nontrivial and minimal for projections, with actual projections
  onto the factor and onto its graded commutant (`SiteFactorization`). A factor is labelled when
  it has the complete line code of Lemma 15.21 (`HasLineCode`).
* `PairStatement` (Lemma 15.21 and Theorem 15.22): in every nonzero block
  spinor the unlabelled factors pair off, each pair carrying an even projection, minimal in the
  algebra of the pair, that fixes the spinor (`PairClaim`).
* `LabelledStatement` (Step 5, first part; Lemma 15.21): the labelled factors of a site have a
  projective group basis of homogeneous unitaries, and the expectations of their graded
  products in a block spinor have modulus `0` or the squared norm (`LabelledClaim`).
* `CoordinateStatement` (Step 5, coordinates; Lemma 10.8): spin spaces with projective group
  bases have coordinates in which every spinor with the modulus property has coset support and
  quadratic phase.
* `AssemblyStatement` (Step 5 and Lemma 10.8, first paragraph): the spin-level identification of
  every site with the product of the paired factor spaces and one labelled space, the uniform
  width, the law of the refinement and the number field `L'`.

`terminalStructure_of` derives `TerminalStructure` from the five.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-! ## Complex readings -/

/-- The complex reading of a tensor. -/
def cread {X Y : List (Fin S.types)} (f : SiteTensor L S X Y) :
    Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ :=
  f.map L.complexEmbedding

/-- The complex readings of the actual tensors from `X` to `Y`, up to a nonzero complex scalar. -/
def CActual {conj : L.K →+* L.K} (C : ActualCollection L S conj) (X Y : List (Fin S.types)) :
    Set (Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ) :=
  {g | ∃ f ∈ C.actual X Y, ∃ c : ℂ, c ≠ 0 ∧ g = c • cread f}

/-- The site algebra `H_t = End(S_t)` over `ℂ`. -/
abbrev SiteMat (S : SiteAlphabet) (t : Fin S.types) := Matrix (Fin (S.spin t)) (Fin (S.spin t)) ℂ

/-- The parities of the spin basis of a site. -/
def sitePar (S : SiteAlphabet) (t : Fin S.types) : Fin (S.spin t) → ZMod 2 :=
  fun a => S.parity t a.val

/-- An endomorphism of the site word `[t]` acting on the site algebra: the coordinate of `x` at
the matrix unit `E_{ab}` is its entry `x a b`. -/
def actOn {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ) (x : SiteMat S t) :
    SiteMat S t :=
  Matrix.of fun a b => ∑ y : WordSiteIdx S [t], Q ((a, b), ()) y * x y.1.1 y.1.2

/-- `Q` is the orthogonal projection of the site algebra onto the subspace `U` (for the
Hilbert–Schmidt form of the matrix-unit coordinates). -/
def ProjectsOnto {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ)
    (U : Submodule ℂ (SiteMat S t)) : Prop :=
  Q * Q = Q ∧ Qᴴ = Q ∧ (∀ x, actOn Q x ∈ U) ∧ ∀ x ∈ U, actOn Q x = x

/-! ## Site factorization (Lemma 15.21 and Theorem 15.22) -/

/-- **A factorization of a site into graded-simple factors minimal for projections** (Theorem 15.22:
the splitting is repeated until every factor is minimal for projections (Lemma 15.21), and factors of
dimension one are omitted). The factors are graded unital `*`-subalgebras of `H_t`, graded-simple,
of dimension greater than one, pairwise supercommuting, whose ordered products span `H_t` with the
product of the dimensions `n_t²` (so multiplication is an isomorphism from their graded tensor
product; a site of spin dimension zero has the zero algebra, and no factors). Each has an actual projection onto it and onto its graded commutant (the averaging of
Theorem 15.22), and every actual projection onto a subspace of a factor fixing the unit projects onto
the unit line or the whole factor. -/
structure SiteFactorization {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types) where
  m : ℕ
  factor : Fin m → Algebra.Super.GradedStarSub (sitePar S t)
  simple : ∀ i, Algebra.Super.GradedSimple (factor i)
  nontrivial : ∀ i, 1 < Module.finrank ℂ (factor i).carrier
  supercommute : ∀ i j, i ≠ j → ∀ x ∈ (factor i).carrier, ∀ y ∈ (factor j).carrier,
    Algebra.Super.Supercommutes (sitePar S t) x y
  span : Submodule.span ℂ {x : SiteMat S t | ∃ f : Fin m → SiteMat S t,
    (∀ i, f i ∈ (factor i).carrier) ∧ x = (List.ofFn f).prod} = ⊤
  dim : 0 < S.spin t → ∏ i, Module.finrank ℂ (factor i).carrier = S.spin t ^ 2
  proj : ∀ i, ∃ Q ∈ CActual C [t] [t], ProjectsOnto Q (Subalgebra.toSubmodule (factor i).carrier)
  commutantProj : ∀ i, ∃ Q ∈ CActual C [t] [t],
    ProjectsOnto Q (Submodule.span ℂ (Algebra.Super.gradedCommutant (sitePar S t) (factor i).carrier))
  minimal : ∀ i, ∀ Q ∈ CActual C [t] [t], Q * Q = Q → Qᴴ = Q →
    (∀ x, actOn Q x ∈ (factor i).carrier) → actOn Q 1 = 1 →
    (∀ x, ∃ c : ℂ, actOn Q x = c • 1) ∨ ∀ x ∈ (factor i).carrier, actOn Q x = x

/-- The vector of the rank-one projection onto the line of `u` in `End(H_t)`, bent to the word
`[t, t]` by the actual cup `m^*(1) = ∑ E_{ab} ⊗ E_{ba}`: the tensor `u ⊗ u^*`. -/
def lineVec {t : Fin S.types} (u : SiteMat S t) : WordSiteIdx S [t, t] → ℂ :=
  fun y => u y.1.1 y.1.2 * star (u y.2.1.2 y.2.1.1)

/-- **A factor has lines** (Lemma 15.21 and Theorem 15.22: a factor has lines if it admits the
complete even code of projections onto one-dimensional subspaces of its algebra space with the
unit among them, an actual resolution of `X` into lines given by an even code): there
are pairwise orthogonal nonzero generators `u_a` of lines spanning the factor, the unit among them,
homogeneous (every line projection is even) and with algebraic entries, and the projection of the
code in `End(X)`, the orthogonal projection onto the span of the vectors `u_a ⊗ u_a^*` of the line
projections, is actual. -/
def HasLineCode {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types)
    (X : Algebra.Super.GradedStarSub (sitePar S t)) : Prop :=
  ∃ (d : ℕ) (u : Fin d → SiteMat S t),
    (∀ a, u a ∈ X.carrier) ∧ (∀ a, u a ≠ 0) ∧
    (∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0) ∧
    Submodule.span ℂ (Set.range u) = Subalgebra.toSubmodule X.carrier ∧ (∃ a, u a = 1) ∧
    (∀ a, ∃ p : ZMod 2, Algebra.Super.IsHom (sitePar S t) p (u a)) ∧
    (∀ a i j, IsAlgebraic ℚ (u a i j)) ∧
    (Matrix.of fun y z => ∑ a, lineVec (u a) y * star (lineVec (u a) z) /
        trace ((u a)ᴴ * u a) ^ 2) ∈ CActual C [t, t] [t, t]

/-- **(Lemma 15.21), first half**: every geometrically unresolved site has a factorization. -/
def SiteFactorizationStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj), (∀ t, GeometricallyUnresolved C t) →
    ∀ t, Nonempty (SiteFactorization C t)

/-! ## Block spinors and graded embeddings -/

/-- Index tuples have decidable equality. -/
@[instance_reducible]
def spinIdxDecEq : ∀ w : List (Fin S.types), DecidableEq (SpinIdx S w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w => @instDecidableEqProd _ _ _ (spinIdxDecEq w)

instance (w : List (Fin S.types)) : DecidableEq (SpinIdx S w) := spinIdxDecEq w

/-- The complex coordinates of the spinor `k` on the index tuples of its block. -/
def cSpinor (spinors : SpinorList L S) (k : Fin spinors.size) : SpinIdx S (spinors.sites k) → ℂ :=
  fun a => L.complexEmbedding (spinors.coeff k (idxList a))

/-- A matrix of a site read with natural-number indices (zero outside the spin range). -/
def natMat {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) : ℕ → ℕ → ℂ :=
  fun i j => if h : i < n ∧ j < n then x ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The graded embedding of a homogeneous operator of parity `e` at position `p` of a word: it
acts by `x` at `p`, by the parity operator to the power `e` at the earlier positions and by the
identity at the later ones. -/
def embedH : ∀ w : List (Fin S.types), ℕ → ZMod 2 → (ℕ → ℕ → ℂ) →
    Matrix (SpinIdx S w) (SpinIdx S w) ℂ
  | [], _, _, _ => 1
  | _ :: _, 0, _, x => fun a b => x a.1.val b.1.val * if a.2 = b.2 then 1 else 0
  | t :: w, p + 1, e, x => fun a b =>
      (if a.1 = b.1 then Algebra.Super.sgn (e * S.parity t a.1.val) else 0) * embedH w p e x a.2 b.2

/-- The graded embedding of an operator of the site at position `p` of a word: its even part
embedded with parity `0`, its odd part with parity `1`. -/
def embedAt (w : List (Fin S.types)) (p : Fin w.length) (x : SiteMat S w[p]) :
    Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
  embedH w p 0 (natMat (Algebra.Super.evenPart (sitePar S w[p]) x)) +
    embedH w p 1 (natMat (Algebra.Super.oddPart (sitePar S w[p]) x))

/-- The grading operator of the spin space of a word. -/
def wordGrading (w : List (Fin S.types)) : Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
  Matrix.diagonal fun a => Algebra.Super.sgn (tot a)

/-! ## The pair claim (Lemma 15.21 and Theorem 15.22) -/

/-- The factor slots of a word: a position and a factor of the site there. -/
abbrev Slot {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    (F : ∀ t, SiteFactorization C t) (w : List (Fin S.types)) :=
  Σ p : Fin w.length, Fin (F w[p]).m

/-- The factor of a slot, embedded in the operators of the spin space of the word. -/
def slotFactor {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    (F : ∀ t, SiteFactorization C t) (w : List (Fin S.types)) (s : Slot F w) :
    Set (Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
  embedAt w s.1 '' ((F w[s.1]).factor s.2).carrier

/-- A slot is labelled when its factor has lines. -/
def Labelled {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    (F : ∀ t, SiteFactorization C t) (w : List (Fin S.types)) (s : Slot F w) : Prop :=
  HasLineCode C w[s.1] ((F w[s.1]).factor s.2)

/-- **A pair projection** of two slots: an even nonzero orthogonal projection in the algebra
generated by the two embedded factors, minimal there. -/
def IsPairProjection {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    (F : ∀ t, SiteFactorization C t) (w : List (Fin S.types)) (s s' : Slot F w)
    (P : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) : Prop :=
  P ∈ Algebra.adjoin ℂ (slotFactor F w s ∪ slotFactor F w s') ∧ P * P = P ∧ Pᴴ = P ∧ P ≠ 0 ∧
    P * wordGrading w = wordGrading w * P ∧
    ∀ x ∈ Algebra.adjoin ℂ (slotFactor F w s ∪ slotFactor F w s'), ∃ c : ℂ, P * x * P = c • P

/-- **The pair claim of Theorem 15.22**: in every nonzero block spinor the unlabelled slots pair
off, and every pair has a pair projection fixing the spinor (in every pure block density the
factors without lines occur in disjoint pairs, and the density is, up to order and a positive
scalar, the product of pure pair densities on these pairs and of a pure density on the factors
with lines). -/
def PairClaim {conj : L.K →+* L.K} (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (F : ∀ t, SiteFactorization C t) : Prop :=
  ∀ k, cSpinor spinors k ≠ 0 →
    ∃ partner : Slot F (spinors.sites k) → Slot F (spinors.sites k),
      ∀ s, ¬ Labelled F (spinors.sites k) s →
        ¬ Labelled F (spinors.sites k) (partner s) ∧ partner s ≠ s ∧ partner (partner s) = s ∧
        ∃ P, IsPairProjection F (spinors.sites k) s (partner s) P ∧
          P *ᵥ cSpinor spinors k = cSpinor spinors k

/-- **(Lemma 15.21), claim** (Lemma 15.21, Lemma 13.1 and Corollary 13.2 on the block densities). -/
def PairStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ F : ∀ t, SiteFactorization C t, PairClaim C spinors F

/-! ## Projective group bases (Lemma 15.21 and Theorem 15.22) -/

/-- **A projective group basis** on a graded space: homogeneous unitaries `u_g` indexed by a
finite abelian group, `u_0 = 1`, multiplying by the group law up to scalars, pairwise orthogonal
for the trace form, with algebraic entries. -/
structure IsProjectiveBasis {r : Type} [Fintype r] [DecidableEq r] (par : r → ZMod 2) {D : Type}
    [AddCommGroup D] (u : D → Matrix r r ℂ) (deg : D → ZMod 2) : Prop where
  unitary : ∀ g, (u g)ᴴ * u g = 1
  unit : u 0 = 1
  homogeneous : ∀ g a b, u g a b ≠ 0 → par a + par b = deg g
  law : ∀ g h, ∃ c : ℂ, u g * u h = c • u (g + h)
  orth : ∀ g h, g ≠ h → trace ((u g)ᴴ * u h) = 0
  algebraic : ∀ g a b, IsAlgebraic ℚ (u g a b)

/-- **The labelled group of a site** (Lemma 15.21 applied to the line codes of the labelled factors,
and their ordered products): a projective group basis of the algebra generated by the labelled
factors, with as many elements as its dimension. -/
structure LabelledGroup {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}
    (F : SiteFactorization C t) : Type 1 where
  D : Type
  [group : AddCommGroup D]
  [fintype : Fintype D]
  [decEq : DecidableEq D]
  u : D → SiteMat S t
  deg : D → ZMod 2
  basis : IsProjectiveBasis (sitePar S t) u deg
  mem : ∀ g, u g ∈ Algebra.adjoin ℂ
    (⋃ i ∈ {i | HasLineCode C t (F.factor i)}, ((F.factor i).carrier : Set (SiteMat S t)))
  card : open Classical in
    Fintype.card D = ∏ i ∈ Finset.univ.filter (fun i => HasLineCode C t (F.factor i)),
      Module.finrank ℂ (F.factor i).carrier

attribute [instance] LabelledGroup.group LabelledGroup.fintype LabelledGroup.decEq

/-- `v` has the modulus property for `U`: `|⟨v, U v⟩|` is `0` or `⟨v, v⟩`. -/
def ModulusZeroOrNorm {ι : Type} [Fintype ι] (v : ι → ℂ) (U : Matrix ι ι ℂ) : Prop :=
  ‖star v ⬝ᵥ (U *ᵥ v)‖ = 0 ∨ ‖star v ⬝ᵥ (U *ᵥ v)‖ = ‖star v ⬝ᵥ v‖

/-- **The labelled claim of Theorem 15.22** (in the pure projection on the factors with lines of
a block the nonzero coefficients in this basis have equal moduli, so for the normalised spinor
`psi` the expectations `<psi, u_g psi>` have modulus zero or one): every site has a labelled group,
and in every block spinor the graded products of the labelled unitaries over the positions of the
block have the modulus property. -/
def LabelledClaim {conj : L.K →+* L.K} (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (F : ∀ t, SiteFactorization C t) : Prop :=
  ∃ G : ∀ t, LabelledGroup (F t),
    ∀ k (g : (p : Fin (spinors.sites k).length) → (G (spinors.sites k)[p]).D),
      ModulusZeroOrNorm (cSpinor spinors k)
        (List.ofFn fun p => embedAt (spinors.sites k) p ((G (spinors.sites k)[p]).u (g p))).prod

/-- **(Lemma 15.21), first part** (Lemmas 15.21 and 13.1 on the controlled line norms). -/
def LabelledStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ F : ∀ t, SiteFactorization C t, PairClaim C spinors F →
    LabelledClaim C spinors F

/-! ## Coordinates (Theorem 15.22) -/

/-- **A projective group basis of a whole spin space**: `n²` elements. -/
structure GroupBasis (S : SiteAlphabet) (t : Fin S.types) : Type 1 where
  D : Type
  [group : AddCommGroup D]
  [fintype : Fintype D]
  [decEq : DecidableEq D]
  u : D → SiteMat S t
  deg : D → ZMod 2
  basis : IsProjectiveBasis (sitePar S t) u deg
  card : Fintype.card D = S.spin t ^ 2

attribute [instance] GroupBasis.group GroupBasis.fintype GroupBasis.decEq

/-- The coordinates of a spinor on a word after the change of basis `B` at every site: the
coefficient at the new basis tuple `b` is `∑_a ∏_p conj(B(a_p, b_p)) v(a)`. -/
def basisChange (B : (t : Fin S.types) → SiteMat S t) :
    ∀ (w : List (Fin S.types)), (SpinIdx S w → ℂ) → SpinIdx S w → ℂ
  | [], v, b => v b
  | t :: w, v, b => ∑ a : Fin (S.spin t), star (B t a b.1) *
      basisChange B w (fun c => v (a, c)) b.2

/-- **The coordinates of Theorem 15.22** (`D`, with its commutator, is written as an orthogonal sum of
hyperbolic pairs; the parity index lies in a clock subgroup; the clocks are diagonalised from a
common eigenvector and the basis is generated by the shifts; a joint eigenvector of such a stabiliser
has affine support and quadratic phase). For spin spaces with projective group bases
there are, at every site, a unitary change of basis with algebraic entries to homogeneous vectors
of parities `par'`, and injective coordinates of the new basis in `(ZMod M)^rank` with image a
subgroup and affine parity, such that every nonzero spinor on a word whose expectations of the
graded products of the basis unitaries have the modulus property has, in the new bases, coset
support and quadratic phase in the concatenated coordinates. -/
def CoordinateStatement : Prop :=
  ∀ (S : SiteAlphabet) (G : ∀ t, GroupBasis S t),
    ∃ (M : ℕ) (hM : 2 ∣ M) (_ : 0 < M) (rank : Fin S.types → ℕ)
      (coord : (t : Fin S.types) → ℕ → (Fin (rank t) → ZMod M))
      (B : (t : Fin S.types) → SiteMat S t) (par' : Fin S.types → ℕ → ZMod 2),
      (∀ t, (B t)ᴴ * B t = 1) ∧ (∀ t a b, IsAlgebraic ℚ (B t a b)) ∧
      (∀ t (a b : Fin (S.spin t)), B t a b ≠ 0 → S.parity t a.val = par' t b.val) ∧
      (∀ t a b, a < S.spin t → b < S.spin t → coord t a = coord t b → a = b) ∧
      (∀ t, ∃ H : AddSubgroup (Fin (rank t) → ZMod M),
        ∀ v, v ∈ H ↔ ∃ a, a < S.spin t ∧ coord t a = v) ∧
      (∀ t, ∃ (e : Fin (rank t) → ZMod M) (c : ZMod M), ∀ a, a < S.spin t →
        ((M / 2 : ℕ) : ZMod M) * ((par' t a).val : ZMod M) = c + ∑ i, e i * coord t a i) ∧
      ∀ (w : List (Fin S.types)) (v : SpinIdx S w → ℂ), v ≠ 0 →
        (∀ g : (p : Fin w.length) → (G w[p]).D,
          ModulusZeroOrNorm v (List.ofFn fun p => embedAt w p ((G w[p]).u (g p))).prod) →
        ∃ (c : ℂ) (o : ℕ → ZMod M) (J : AddSubgroup (ℕ → ZMod M)) (q : (ℕ → ZMod M) → ℂ),
          c ≠ 0 ∧ IsRootQuadratic M (fun j : J => q j.val) ∧
          ∀ b : SpinIdx S w, basisChange B w v b = open Classical in
            if concatCoords rank coord w (idxList b) ∈ (fun j => o + j) '' (J : Set _) then
              c * q (concatCoords rank coord w (idxList b) - o)
            else 0

/-! ## The assembly -/

/-- The conclusion of `TerminalStructure` for one datum. -/
def TerminalOutput {conj : L.K →+* L.K} (spinors : SpinorList L S) : Prop :=
  ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (S' : SiteAlphabet) (R : Refinement S S' L'.K) (spinors' : SpinorList L' S'),
    (∀ z, ι (conj z) = conj' (ι z)) ∧
    (∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)) ∧
    R.Isometry conj' ∧ R.Even ∧ Nonempty (RefinementLaw spinors ι R spinors') ∧
    Nonempty (TerminalForm spinors')

/-- **The spin-level assembly of Theorem 15.22** (all factor
identifications are chosen once per site; in a queer pair the even matrix factors are kept as a pair and
the Clifford generators stay with the labelled factors; each site has an even total number of queer
factors, so the remaining product on that site is of matrix type): from the coordinates, a site
factorization with the pair claim and the labelled claim gives the refinement in terminal form
over a number field. -/
def AssemblyStatement : Prop :=
  CoordinateStatement →
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → (∀ t, GeometricallyUnresolved C t) →
    ∀ F : ∀ t, SiteFactorization C t, PairClaim C spinors F → LabelledClaim C spinors F →
      TerminalOutput (conj := conj) spinors

/-- **(for Lemma 15.21), the structure**, from the factorization, the pair claim, the labelled
claim, the coordinates and the assembly. -/
theorem terminalStructure_of (ha : SiteFactorizationStatement) (hb : PairStatement)
    (hc : LabelledStatement) (hco : CoordinateStatement) (hd : AssemblyStatement) :
    TerminalStructure := by
  intro L S conj C spinors hsp hfull hunres
  have F : ∀ t, SiteFactorization C t := fun t => Classical.choice (ha conj C hunres t)
  have hpair := hb conj C spinors hsp hfull F
  exact hd hco conj C spinors hsp hfull hunres F hpair (hc conj C spinors hsp hfull F hpair)

end Structure

end SymPlGH.Evaluation.Odd.Overlap
