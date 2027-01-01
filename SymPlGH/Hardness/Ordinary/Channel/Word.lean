module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The triangle slices and the positive path `B₂` as a trace of a word

Section 33 and Theorem 33.4. For a square matrix `H` over a finite index set
`ι`, the unnormalized slice is

  `S_c(a, b) = δ_a · conj(H(c, a) H(a, b)) · H(c, b)`,   `δ_a = H(a, a)`,

so that the triangle slices are `U_c = q^{-1/2} S_c`, `q = |ι|`. Since
`Q E_ab = q⁻¹ U_a U_bᴴ` and `Q* Y = q⁻¹ ∑_c U_cᴴ Y U_c`, the positive path
`B₂(a,b) = q ⟨E_ab, T² E_ab⟩ = q ‖T E_ab‖²` is the trace of a word in the
slices:

  `B₂(a, b) = q⁻⁷ ∑_{c,d} tr(S_cᴴ S_b S_aᴴ S_c S_dᴴ S_a S_bᴴ S_d)`.

This form makes the two invariances of Section 33 immediate:

* `slice_gauge` (C2(a)): `κ D_g H D_g` with `|κ| = |g| = 1` has the slices
  of `H`, hence the same `B₂` (`bTwo_gauge`);
* `slice_kronecker`, `bTwo_kronecker` (C2(b)): the slices of `U ⊗ V` are
  the Kronecker products of slices, and `B₂` factors.

Relabelling the index set permutes everything (`bTwo_submatrix`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix
open scoped BigOperators Matrix Kronecker ComplexConjugate

variable {ι κ : Type*}

/-- The unnormalized triangle slice `S_c(a,b) = δ_a conj(H(c,a) H(a,b)) H(c,b)`
(Section 33 times `√q`). -/
def slice (H : Matrix ι ι ℂ) (c : ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => H a a * star (H c a) * star (H a b) * H c b

/-- The triangle slice of `H` at `c` has entry `H a a · conj(H c a) · conj(H a b) · H c b`. -/
theorem slice_apply (H : Matrix ι ι ℂ) (c a b : ι) :
    slice H c a b = H a a * star (H c a) * star (H a b) * H c b := rfl

variable [Fintype ι] [Fintype κ]

/-- The Kraus operator `S_cᴴ S_d S_eᴴ S_f` of `T²` (unnormalized). -/
def kraus (H : Matrix ι ι ℂ) (c d e f : ι) : Matrix ι ι ℂ :=
  (slice H c)ᴴ * slice H d * (slice H e)ᴴ * slice H f

/-- The Gram sum of the positive path: `∑_{c,d,e,f} K(a,a) conj K(b,b)`. -/
def bWord (H : Matrix ι ι ℂ) (a b : ι) : ℂ :=
  ∑ c, ∑ d, ∑ e, ∑ f, kraus H c d e f a a * star (kraus H c d e f b b)

/-- **The positive path** `B₂(a,b) = q ⟨E_ab, T² E_ab⟩ = q⁻⁷ · bWord` (Theorem 33.4):
`T²` has the Kraus operators `q⁻⁴ S_cᴴ S_d S_eᴴ S_f`. -/
def bTwo (H : Matrix ι ι ℂ) (a b : ι) : ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) ^ 7 * bWord H a b

/-! ### Gauge invariance (Section 33) -/

/-- The gauge `κ D_g H D_g`. -/
def gauge (k : ℂ) (g : ι → ℂ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => k * g a * H a b * g b

omit [Fintype ι] in
/-- Triangle slices are invariant under gauging by unimodular factors. -/
theorem slice_gauge {k : ℂ} {g : ι → ℂ} (hk : star k * k = 1) (hg : ∀ a, star (g a) * g a = 1)
    (H : Matrix ι ι ℂ) (c : ι) : slice (gauge k g H) c = slice H c := by
  ext a b
  simp only [slice_apply, gauge, Matrix.of_apply, star_mul']
  have e : k * g a * H a a * g a * (star k * star (g c) * star (H c a) * star (g a)) *
      (star k * star (g a) * star (H a b) * star (g b)) * (k * g c * H c b * g b) =
      (star k * k) ^ 2 * (star (g a) * g a) ^ 2 * (star (g c) * g c) * (star (g b) * g b) *
        (H a a * star (H c a) * star (H a b) * H c b) := by ring
  rw [e, hk, hg a, hg c, hg b]
  ring

/-- The word matrix is invariant under gauging by unimodular factors. -/
theorem bWord_gauge {k : ℂ} {g : ι → ℂ} (hk : star k * k = 1) (hg : ∀ a, star (g a) * g a = 1)
    (H : Matrix ι ι ℂ) (a b : ι) : bWord (gauge k g H) a b = bWord H a b := by
  simp only [bWord, kraus, slice_gauge hk hg]

/-- The positive path `B₂` is invariant under gauging by unimodular factors. -/
theorem bTwo_gauge {k : ℂ} {g : ι → ℂ} (hk : star k * k = 1) (hg : ∀ a, star (g a) * g a = 1)
    (H : Matrix ι ι ℂ) (a b : ι) : bTwo (gauge k g H) a b = bTwo H a b := by
  simp only [bTwo, bWord_gauge hk hg]

/-! ### Relabelling -/

omit [Fintype ι] [Fintype κ] in
/-- Triangle slices commute with reindexing. -/
theorem slice_submatrix (H : Matrix ι ι ℂ) (e : κ ≃ ι) (c : κ) :
    slice (H.submatrix e e) c = (slice H (e c)).submatrix e e := by
  ext a b
  simp [slice_apply]

/-- Kraus words commute with reindexing. -/
theorem kraus_submatrix (H : Matrix ι ι ℂ) (e : κ ≃ ι) (c d f g : κ) :
    kraus (H.submatrix e e) c d f g = (kraus H (e c) (e d) (e f) (e g)).submatrix e e := by
  simp only [kraus, slice_submatrix, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

/-- The word matrix commutes with reindexing. -/
theorem bWord_submatrix (H : Matrix ι ι ℂ) (e : κ ≃ ι) (a b : κ) :
    bWord (H.submatrix e e) a b = bWord H (e a) (e b) := by
  simp only [bWord, kraus_submatrix, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← e.sum_comp]

/-- The positive path `B₂` commutes with reindexing. -/
theorem bTwo_submatrix (H : Matrix ι ι ℂ) (e : κ ≃ ι) (a b : κ) :
    bTwo (H.submatrix e e) a b = bTwo H (e a) (e b) := by
  simp only [bTwo, bWord_submatrix, Fintype.card_congr e]

/-! ### Kronecker products (Section 33) -/

omit [Fintype ι] [Fintype κ] in
/-- The triangle slice of a Kronecker product is the Kronecker product of the slices. -/
theorem slice_kronecker (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (c : ι × κ) :
    slice (U ⊗ₖ V) c = slice U c.1 ⊗ₖ slice V c.2 := by
  obtain ⟨c, c'⟩ := c
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [slice_apply, Matrix.kronecker_apply, star_mul']
  ring

omit [Fintype ι] [Fintype κ] in
/-- The Kraus word of a Kronecker product is the Kronecker product of the Kraus words. -/
theorem kraus_kronecker [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ)
    (c d f g : ι × κ) :
    kraus (U ⊗ₖ V) c d f g = kraus U c.1 d.1 f.1 g.1 ⊗ₖ kraus V c.2 d.2 f.2 g.2 := by
  simp only [kraus, slice_kronecker, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- The word matrix of a Kronecker product is the entrywise product of the word matrices. -/
theorem bWord_kronecker (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (a b : ι × κ) :
    bWord (U ⊗ₖ V) a b = bWord U a.1 b.1 * bWord V a.2 b.2 := by
  have term (c d f g : ι × κ) : kraus (U ⊗ₖ V) c d f g a a * star (kraus (U ⊗ₖ V) c d f g b b) =
      (kraus U c.1 d.1 f.1 g.1 a.1 a.1 * star (kraus U c.1 d.1 f.1 g.1 b.1 b.1)) *
        (kraus V c.2 d.2 f.2 g.2 a.2 a.2 * star (kraus V c.2 d.2 f.2 g.2 b.2 b.2)) := by
    rw [kraus_kronecker]
    obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    simp only [Matrix.kronecker_apply, star_mul']
    ring
  simp only [bWord, term, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
/-- The positive path `B₂` of a Kronecker product is the entrywise product of the paths of the
    factors. -/
theorem bTwo_kronecker (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (a b : ι × κ) :
    bTwo (U ⊗ₖ V) a b = bTwo U a.1 b.1 * bTwo V a.2 b.2 := by
  simp only [bTwo, bWord_kronecker, Fintype.card_prod, Nat.cast_mul, mul_inv, mul_pow]
  ring

end SymPlGH.Hardness.Ordinary.Channel
