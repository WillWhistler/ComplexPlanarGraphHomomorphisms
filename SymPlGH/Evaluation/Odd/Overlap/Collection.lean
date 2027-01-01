module

public import SymPlGH.Evaluation.Odd.Overlap.ProductOverlap
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# The actual collection of (Theorem 15.22)

Theorem 15.22 (in super Hilbert spaces with a collection
of even tensors closed under the symmetric operations (graded permutations, composition,
tensor products), adjoints and positive bending, every finite sublist of whole finite type,
the tensors algebraic in fixed coordinates, an actual tensor being a member up to a nonzero
scalar; a site is a matrix superalgebra `H = End(S)` with its positive standard trace and
actual product, unit and adjoint, from a fixed finite list), Lemma 15.23.

The objects are words of sites; a site of type `t` is the algebra `H_t = End(S_t)` as a super
Hilbert space, with coordinates the matrix units `E_{s s'}` (`SiteIdx`), of parity
`p(s) + p(s')`. A word of sites has the coordinates of the tensor product (`WordSiteIdx`).
Tensors between two words are matrices over the record field `L`; the adjoint is the conjugate
transpose for the conjugation `conj`.

* `ActualCollection`: a set of actual tensors between every two words, closed under
  composition, tensor product, adjoint, nonzero scalars and the graded exchange of two adjacent
  sites, containing the identities, the product, unit and standard trace of every site and the
  density of every block spinor of the fixed list, every member even, with finitely many
  projective rays between every two words.
* `ActualCollection.SpinorsActual`: the hypothesis of Theorem 15.22 on the spinor list: the density
  of each spinor, read as a vector of the word of its sites, is a member up to a nonzero
  scalar.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable (S : SiteAlphabet)

/-- The coordinates of a site `H_t = End(S_t)`: the matrix units `E_{s s'}`. -/
abbrev SiteIdx (t : Fin S.types) := Fin (S.spin t) × Fin (S.spin t)

/-- The coordinates of a word of sites of the spin dimensions `spin`: one matrix unit per site. -/
@[reducible] def WordSiteIdxOf {n : ℕ} (spin : Fin n → ℕ) : List (Fin n) → Type
  | [] => Unit
  | t :: w => (Fin (spin t) × Fin (spin t)) × WordSiteIdxOf spin w

/-- The coordinates of a word of sites: one matrix unit per site. They depend on the spin dimensions only, so
alphabets that differ in their parities have the same coordinates. -/
abbrev WordSiteIdx (w : List (Fin S.types)) : Type := WordSiteIdxOf S.spin w

/-- The coordinates of a word of sites of given spin dimensions are finite. -/
@[instance_reducible]
def wordSiteIdxOfFintype {n : ℕ} (spin : Fin n → ℕ) : ∀ w, Fintype (WordSiteIdxOf spin w)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: w => @instFintypeProd _ _ _ (wordSiteIdxOfFintype spin w)

/-- The coordinates of a word of sites of given spin dimensions have decidable equality. -/
@[instance_reducible]
def wordSiteIdxOfDecEq {n : ℕ} (spin : Fin n → ℕ) : ∀ w, DecidableEq (WordSiteIdxOf spin w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w => @instDecidableEqProd _ _ _ (wordSiteIdxOfDecEq spin w)

/-- The coordinates of a word of sites are finite. -/
@[instance_reducible]
def wordSiteIdxFintype (w : List (Fin S.types)) : Fintype (WordSiteIdx S w) :=
  wordSiteIdxOfFintype S.spin w

/-- The coordinates of a word of sites have decidable equality. -/
@[instance_reducible]
def wordSiteIdxDecEq (w : List (Fin S.types)) : DecidableEq (WordSiteIdx S w) :=
  wordSiteIdxOfDecEq S.spin w

instance {n : ℕ} (spin : Fin n → ℕ) (w : List (Fin n)) : Fintype (WordSiteIdxOf spin w) :=
  wordSiteIdxOfFintype spin w

instance {n : ℕ} (spin : Fin n → ℕ) (w : List (Fin n)) : DecidableEq (WordSiteIdxOf spin w) :=
  wordSiteIdxOfDecEq spin w

/-- The coordinates of a concatenation of words of sites. -/
def siteAppendEquiv : ∀ u u' : List (Fin S.types),
    WordSiteIdx S (u ++ u') ≃ WordSiteIdx S u × WordSiteIdx S u'
  | [], u' => (Equiv.punitProd (WordSiteIdx S u')).symm
  | t :: u, u' => (Equiv.prodCongr (Equiv.refl (SiteIdx S t)) (siteAppendEquiv u u')).trans
      (Equiv.prodAssoc _ _ _).symm

/-- The parity of a matrix unit `E_{s s'}`: `p(s) + p(s')`. -/
def siteParity {t : Fin S.types} (x : SiteIdx S t) : ZMod 2 :=
  S.parity t x.1.val + S.parity t x.2.val

/-- The parity of a coordinate of a word of sites. -/
def wordParity : ∀ {w : List (Fin S.types)}, WordSiteIdx S w → ZMod 2
  | [], _ => 0
  | _ :: _, x => siteParity S x.1 + wordParity x.2

variable {S} {L : ExactFieldPresentation}

/-- A tensor between two words of sites, with entries in `𝕜`. -/
abbrev SiteMatrix (𝕜 : Type) (S : SiteAlphabet) (X Y : List (Fin S.types)) :=
  Matrix (WordSiteIdx S Y) (WordSiteIdx S X) 𝕜

/-- A tensor between two words of sites over the record field. -/
abbrev SiteTensor (L : ExactFieldPresentation) (S : SiteAlphabet) (X Y : List (Fin S.types)) :=
  SiteMatrix L.K S X Y

/-- `(-1)^e` in a ring. -/
def sgn (𝕜 : Type) [Ring 𝕜] (e : ZMod 2) : 𝕜 := if e = 0 then 1 else -1

section Generic

variable {𝕜 : Type} [Field 𝕜]

/-- The tensor product of two tensors on concatenated words. -/
def siteKron {X Y X' Y' : List (Fin S.types)} (f : SiteMatrix 𝕜 S X Y) (g : SiteMatrix 𝕜 S X' Y') :
    SiteMatrix 𝕜 S (X ++ X') (Y ++ Y') :=
  (f ⊗ₖ g).submatrix (siteAppendEquiv S Y Y') (siteAppendEquiv S X X')

/-- The conjugate transpose for a conjugation `conj`. -/
def siteAdj (conj : 𝕜 →+* 𝕜) {X Y : List (Fin S.types)} (f : SiteMatrix 𝕜 S X Y) :
    SiteMatrix 𝕜 S Y X :=
  f.transpose.map conj

/-- **The graded exchange of two sites**: `E ⊗ E' ↦ (-1)^{|E||E'|} E' ⊗ E`. -/
def siteSwap (t t' : Fin S.types) : SiteMatrix 𝕜 S [t, t'] [t', t] :=
  Matrix.of fun y x =>
    if y.1 = x.2.1 ∧ y.2.1 = x.1 then sgn 𝕜 (siteParity S x.1 * siteParity S x.2.1) else 0

/-- The product of the site `H_t`: `E_{ab} ⊗ E_{cd} ↦ [b = c] E_{ad}`. -/
def siteMul (t : Fin S.types) : SiteMatrix 𝕜 S [t, t] [t] :=
  Matrix.of fun y x =>
    if x.1.2 = x.2.1.1 ∧ y.1.1 = x.1.1 ∧ y.1.2 = x.2.1.2 then 1 else 0

/-- The unit of the site `H_t`: `∑_s E_{ss}`. -/
def siteUnit (t : Fin S.types) : SiteMatrix 𝕜 S [] [t] :=
  Matrix.of fun y _ => if y.1.1 = y.1.2 then 1 else 0

/-- The standard trace of the site `H_t`: `E_{ab} ↦ [a = b]`, the positive bend. -/
def siteTrace (t : Fin S.types) : SiteMatrix 𝕜 S [t] [] :=
  Matrix.of fun _ x => if x.1.1 = x.1.2 then 1 else 0

/-- The parity operator on a word of sites. -/
def parityOp (X : List (Fin S.types)) : SiteMatrix 𝕜 S X X :=
  Matrix.diagonal fun x => sgn 𝕜 (wordParity S x)

end Generic

/-- The parities of a list of basis indices on a list of site types. -/
def letterParities (S : SiteAlphabet) (types : List (Fin S.types)) (letters : List ℕ) :
    List (ZMod 2) :=
  List.zipWith (fun t a => S.parity t a) types letters

/-- The exponent `τ(s, s') = ∑_{i < j} p(s'_i) (p(s_j) + p(s'_j))` of the sign of the graded
identification `⊗ End(S_i) ≅ End(⊗ S_i)` at the matrix unit `⊗ E_{s_i s'_i}`, from the two
parity lists of `s` and `s'`. -/
def densityExponent : List (ZMod 2) → List (ZMod 2) → ZMod 2
  | _ :: ps, p' :: ps' =>
      (List.zipWith (fun r r' => p' * (r + r')) ps ps').sum + densityExponent ps ps'
  | _, _ => 0

/-- The block word of a spinor and its density `ψ ψ^*`, read as a vector of the word of its
sites in the graded tensor algebra of the sites: the coordinate at `(E_{s_1 s'_1}, …)` is
`(-1)^{τ(s, s')} ψ(s) conj ψ(s')`, `τ = densityExponent` the sign of the graded identification
`⊗ End(S_i) ≅ End(⊗ S_i)`. With this sign the vector is the rank-one idempotent `ψ ψ^*` of the
graded product of the sites (`GradedDensity.densityVector_mul_self`); at trivial parity the sign
is `1` (`GradedDensity.densityVector_of_trivial`). -/
def densityVector (spinors : SpinorList L S) (conj : L.K →+* L.K) (k : Fin spinors.size) :
    SiteTensor L S [] (spinors.sites k) :=
  Matrix.of fun y _ =>
    spinors.coeff k (left y) * conj (spinors.coeff k (right y)) *
      signOf L (densityExponent (letterParities S (spinors.sites k) (left y))
        (letterParities S (spinors.sites k) (right y)))
where
  /-- The row indices of a coordinate. -/
  left : ∀ {w : List (Fin S.types)}, WordSiteIdx S w → List ℕ
    | [], _ => []
    | _ :: _, y => y.1.1.val :: left y.2
  /-- The column indices of a coordinate. -/
  right : ∀ {w : List (Fin S.types)}, WordSiteIdx S w → List ℕ
    | [], _ => []
    | _ :: _, y => y.1.2.val :: right y.2

/-- **The actual collection of Theorem 15.22**: actual tensors between words of sites, with the
closure properties, the site structure, evenness and whole finite type. -/
structure ActualCollection (L : ExactFieldPresentation) (S : SiteAlphabet)
    (conj : L.K →+* L.K) where
  /-- The actual tensors from `X` to `Y`. -/
  actual : ∀ X Y : List (Fin S.types), Set (SiteTensor L S X Y)
  /-- The conjugation is compatible with the complex embedding. -/
  conj_embedding : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)
  id_mem : ∀ X, (1 : SiteTensor L S X X) ∈ actual X X
  comp_mem : ∀ {X Y Z} (f : SiteTensor L S X Y) (g : SiteTensor L S Y Z),
    f ∈ actual X Y → g ∈ actual Y Z → g * f ∈ actual X Z
  tensor_mem : ∀ {X Y X' Y'} (f : SiteTensor L S X Y) (g : SiteTensor L S X' Y'),
    f ∈ actual X Y → g ∈ actual X' Y' → siteKron f g ∈ actual (X ++ X') (Y ++ Y')
  adj_mem : ∀ {X Y} (f : SiteTensor L S X Y), f ∈ actual X Y → siteAdj conj f ∈ actual Y X
  smul_mem : ∀ {X Y} (c : L.K) (f : SiteTensor L S X Y), c ≠ 0 → f ∈ actual X Y →
    c • f ∈ actual X Y
  swap_mem : ∀ t t', siteSwap t t' ∈ actual [t, t'] [t', t]
  mul_mem : ∀ t, siteMul t ∈ actual [t, t] [t]
  unit_mem : ∀ t, siteUnit t ∈ actual [] [t]
  trace_mem : ∀ t, siteTrace t ∈ actual [t] []
  /-- Every actual tensor is even. -/
  even : ∀ {X Y} (f : SiteTensor L S X Y), f ∈ actual X Y → f * parityOp X = parityOp Y * f
  /-- Whole finite type: finitely many projective rays between every two words. -/
  finite : ∀ X Y, (SymPlGH.projectiveRay L.K '' actual X Y).Finite

namespace ActualCollection

variable {conj : L.K →+* L.K}

/-- **The spinors of Theorem 15.22 have actual densities**: the density of each spinor of the list is
a member up to a nonzero scalar. -/
def SpinorsActual (C : ActualCollection L S conj) (spinors : SpinorList L S) : Prop :=
  ∀ k, ∃ c : L.K, c ≠ 0 ∧ c • densityVector spinors conj k ∈ C.actual [] (spinors.sites k)

end ActualCollection

end SymPlGH.Evaluation.Odd.Overlap
