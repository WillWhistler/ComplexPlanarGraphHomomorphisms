module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Statement
public import SymPlGH.Evaluation.Odd.Overlap.Programs.FieldChange

/-!
# The steps of (Section 15)

See Section 15.

* Step 1 (`Step1Reduction`): the data are replaced by data whose spinors have scalar one-site
  marginals (`FullMarginals`), over an alphabet of corner sites.
* Step 2 (`IsResolution`): orthogonal even self-adjoint projections summing to the unit, with the
  transported COPY tensor `∑_d (r_d ⊗ r_d) r_d^*` actual.
* Steps 4–5 (`TerminalCase`): when no site type admits a resolution of two or more terms in any
  overfield (`GeometricallyUnresolved`), the overlap is computed directly.

The measure `siteMeasure` (the sum of the squared spin dimensions) bounds the depth of the recursion
(Recursion.lean).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The product of two matrices with the middle index type given. -/
def mulT {A B C : Type} [Fintype B] (M : Matrix A B L.K) (N : Matrix B C L.K) : Matrix A C L.K :=
  M * N

/-- **A resolution of a site** (Theorem 15.22): nonzero self-adjoint even projections `r_d` of
`H_t`, pairwise orthogonal, summing to the unit, whose transported COPY tensor
`∑_d (r_d ⊗ r_d) r_d^*` is actual up to a nonzero scalar (an actual map from an actual even
coordinate code sending the point `d` to `r_d`). -/
structure IsResolution {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types)
    (m : ℕ) (r : Fin m → SiteTensor L S [] [t]) : Prop where
  ne_zero : ∀ d, r d ≠ 0
  idem : ∀ d, mulT (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (r d) (r d)) = r d
  orth : ∀ d e, d ≠ e → mulT (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (r d) (r e)) = 0
  sum : ∑ d, r d = siteUnit t
  selfAdj : ∀ d (a b : Fin (S.spin t)), r d ((a, b), ()) () = conj (r d ((b, a), ()) ())
  even : ∀ d, r d * parityOp [] = parityOp [t] * r d
  spider : ∃ c : L.K, c ≠ 0 ∧
    c • ∑ d, mulT (B := Unit) (siteKron (r d) (r d)) (siteAdj conj (r d)) ∈ C.actual [t] [t, t]

/-- A site type is unresolved when every resolution has at most one term. -/
def Unresolved {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types) : Prop :=
  ∀ m (r : Fin m → SiteTensor L S [] [t]), IsResolution C t m r → m ≤ 1

/-- A site type is **geometrically unresolved** when it stays unresolved after reading the collection
in every overfield of the record field, embedded compatibly with the conjugations and the complex
embeddings (the block idempotents of a resolution need not lie in the record field). -/
def GeometricallyUnresolved {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types) :
    Prop :=
  ∀ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (hι : ∀ z, ι (conj z) = conj' (ι z))
    (hconj' : ∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)),
    (∀ z, L'.complexEmbedding (ι z) = L.complexEmbedding z) → Unresolved (C.map ι conj' hι hconj') t

/-- The one-site marginal of the density of a spinor at a slot `j` of its block: the matrix
`M(s, s') = ∑ ψ(ℓ) conj ψ(ℓ')` over the valid index lists agreeing off `j`, with `ℓ_j = s`,
`ℓ'_j = s'`. -/
def blockMarginal (spinors : SpinorList L S) (conj : L.K →+* L.K) (k : Fin spinors.size)
    (j : ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) L.K := by
  classical
  exact Matrix.of fun s s' => ∑ ℓ ∈ validLists (spinors.sites k), ∑ ℓ' ∈ validLists (spinors.sites k),
    if ℓ[j]? = some s.val ∧ ℓ'[j]? = some s'.val ∧ (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then
      spinors.coeff k ℓ * conj (spinors.coeff k ℓ') else 0
where
  /-- The valid index lists of a list of site types. -/
  validLists : List (Fin S.types) → Finset (List ℕ)
    | [] => {[]}
    | t :: ts => (Finset.range (S.spin t) ×ˢ validLists ts).image fun p => p.1 :: p.2

/-- **The spinors have full one-site marginals**: at every slot of every block the marginal of the
density is a scalar multiple of the identity. -/
def FullMarginals (spinors : SpinorList L S) (conj : L.K →+* L.K) : Prop :=
  ∀ k (j : Fin (spinors.sites k).length), ∃ c : L.K,
    blockMarginal spinors conj k j (S.spin (spinors.sites k)[j]) = c • 1

/-- The measure of a site alphabet: the sum of the squared spin dimensions. -/
def siteMeasure (S : SiteAlphabet) : ℕ := ∑ t, S.spin t * S.spin t

/-- **Step 1** (for Theorem 15.22): every datum reduces to a datum with full one-site
marginals. -/
def Step1Reduction : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    ∃ (L' : ExactFieldPresentation) (S' : SiteAlphabet) (conj' : L'.K →+* L'.K)
      (C' : ActualCollection L' S' conj') (spinors' : SpinorList L' S'),
      C'.SpinorsActual spinors' ∧ FullMarginals spinors' conj' ∧
        (Nonempty (OverlapProgram spinors' conj') → Nonempty (OverlapProgram spinors conj))

/-- **Steps 4–5** (for Theorem 15.22): with full marginals and every site type
geometrically unresolved, the overlap program exists. -/
def TerminalCase : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → (∀ t, GeometricallyUnresolved C t) →
      Nonempty (OverlapProgram spinors conj)

end SymPlGH.Evaluation.Odd.Overlap
