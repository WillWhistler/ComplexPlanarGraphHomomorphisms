module

public import SymPlGH.Evaluation.Odd.Selection.FactorOfFull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The matching-cut algebra from graded projections (Lemma 15.17)

Lemma 15.17 and Lemma 15.16, in coordinates: the cut
algebra `C = End(S)` is the full matrix algebra on the coordinates `ι` of `S`, and the grades are
the ranges of a family `Q g` of projections of `Matrix ι ι ℂ` (the opened images of
`Π_g D_R ⊗ Π_h D_L` under the chart of Lemma 15.16), self-adjoint for the Hilbert–Schmidt form
`⟨x, y⟩ = Tr(xᴴ y)`, mutually orthogonal and summing to the identity.

* `IsGradeFrame V b`: `b` is a Parseval frame of the subspace `V` for the Hilbert–Schmidt form;
  `exists_gradeFrame`: every subspace has one (an orthonormal basis).
* `GradedProjections`: the projections with the laws of Lemma 15.16 on both factors read in the
  chart — products of grades `a` and `b` lie in grade `a + b`, the unit lies in grade `0`, the
  adjoint carries grade `g` to `-g` — and the coisometry of `√s μ_(a,b)` in frame form:
  `∑_(i,k) ⟨e_i f_k, z⟩ e_i f_k = κ z` for frames `e` of grade `a`, `f` of grade `b` and `z` in grade
  `a + b` (Lemma 15.16).
* `GradedProjections.toMatchingCutAlgebra`: the `MatchingCutAlgebra` with these grades; its Gram
  scalar is `κ`; a central element in its vacuum is a scalar because the grades span all matrices
  (`toMatchingCutAlgebra_factor`, from `factor_of_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Odd.Selection
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Four finite sums in the order `k, l, i, j`. -/
theorem sum_four_comm {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  rw [← Fintype.sum_prod_type' (fun i j => ∑ k, ∑ l, F i j k l),
    ← Fintype.sum_prod_type' (fun k l => ∑ i, ∑ j, F i j k l)]
  simp only [← Fintype.sum_prod_type' (fun k l => F _ _ k l),
    ← Fintype.sum_prod_type' (fun i j => F i j _ _)]
  exact Finset.sum_comm

/-- **A Parseval frame of a subspace** of matrices for the Hilbert–Schmidt form. -/
def IsGradeFrame (V : Submodule ℂ (Matrix ι ι ℂ)) {κ : Type} [Fintype κ] (b : κ → Matrix ι ι ℂ) :
    Prop :=
  (∀ k, b k ∈ V) ∧ ∀ x ∈ V, x = ∑ k, ((b k)ᴴ * x).trace • b k

/-- The matrices as a Euclidean space: the Hilbert–Schmidt form is the inner product. -/
def hsFlat : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (LinearEquiv.curry ℂ ℂ ι ι).symm ≪≫ₗ (WithLp.linearEquiv 2 ℂ (ι × ι → ℂ)).symm

/-- The entry of the Hilbert-Schmidt flattening of `x` at `p` is `x p.1 p.2`. -/
theorem hsFlat_apply (x : Matrix ι ι ℂ) (p : ι × ι) : (hsFlat x).ofLp p = x p.1 p.2 := rfl

/-- The inner product of flattenings is the trace pairing. -/
theorem inner_hsFlat (x y : Matrix ι ι ℂ) : ⟪hsFlat x, hsFlat y⟫_ℂ = (xᴴ * y).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hsFlat_apply, conjTranspose_apply, RCLike.inner_apply, RCLike.star_def]
  ring

/-- **Every subspace has a Parseval frame**: an orthonormal basis for the Hilbert–Schmidt form. -/
theorem exists_gradeFrame (V : Submodule ℂ (Matrix ι ι ℂ)) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → Matrix ι ι ℂ), IsGradeFrame V b := by
  let V' : Submodule ℂ (EuclideanSpace ℂ (ι × ι)) := V.map (hsFlat (ι := ι)).toLinearMap
  let ob := stdOrthonormalBasis ℂ V'
  refine ⟨Fin (Module.finrank ℂ V'), inferInstance, fun k => hsFlat.symm (ob k : _), ?_, ?_⟩
  · intro k
    obtain ⟨y, hy, e⟩ := Submodule.mem_map.mp (ob k).2
    show hsFlat.symm (ob k : EuclideanSpace ℂ (ι × ι)) ∈ V
    rw [← e]
    simpa using hy
  · intro x hx
    have hx' : hsFlat x ∈ V' := Submodule.mem_map_of_mem hx
    have h := ob.sum_repr' (⟨hsFlat x, hx'⟩ : V')
    apply hsFlat.injective
    have h2 := congrArg (Subtype.val) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [map_sum]
    conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, Submodule.coe_inner, ← inner_hsFlat,
      LinearEquiv.apply_symm_apply]

/-- **The graded laws of the cut algebra in the chart** (Lemma 15.16): Hilbert–Schmidt
self-adjoint projections `Q g` resolving the matrices, products of grades `a` and `b` in grade
`a + b`, and the unit in grade `0`. -/
structure GradedLaws (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [AddCommGroup G]
    [Fintype G] [DecidableEq G] where
  Q : G → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  comp : ∀ g h x, Q g (Q h x) = if g = h then Q g x else 0
  sum : ∀ x, ∑ g, Q g x = x
  selfAdjoint : ∀ g x y, ((Q g x)ᴴ * y).trace = (xᴴ * Q g y).trace
  mul : ∀ a b x y, Q (a + b) (Q a x * Q b y) = Q a x * Q b y
  one : Q 0 1 = 1

/-- **The grades of the cut algebra in the chart** (Lemmas 15.16 and 15.17): the
graded laws and the Gram identity of every grade in matrix units,
`∑_(i,j) (Q_b E_ij)ᴴ (Q_b E_ij) = c` with one scalar `c` for all grades (the coisometry of
`√s μ_(-b,b)` read at the unit). -/
structure GradedProjections (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [AddCommGroup G]
    [Fintype G] [DecidableEq G] extends GradedLaws ι G where
  gramConst : ℂ
  gramUnits : ∀ b, ∑ i, ∑ j, (Q b (single i j 1))ᴴ * Q b (single i j 1) = gramConst • 1

namespace GradedLaws

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (P : GradedLaws ι G)

/-- A matrix lies in the range of a grade projection exactly when the projection fixes it. -/
theorem mem_range_iff {g : G} {x : Matrix ι ι ℂ} : x ∈ LinearMap.range (P.Q g) ↔ P.Q g x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [P.comp, ite_eq_left rfl]
  · intro h
    exact ⟨x, h⟩

/-- The grade projections are idempotent. -/
theorem idem (g : G) (x : Matrix ι ι ℂ) : P.Q g (P.Q g x) = P.Q g x := by
  rw [P.comp, ite_eq_left rfl]

/-- Distinct grades are orthogonal. -/
theorem trace_orth {g h : G} (hgh : g ≠ h) (x y : Matrix ι ι ℂ) :
    ((P.Q g x)ᴴ * P.Q h y).trace = 0 := by
  rw [P.selfAdjoint, P.comp, ite_eq_right hgh, Matrix.mul_zero, trace_zero]

/-- The trace of a grade other than `0` vanishes: it is the form against the unit. -/
theorem trace_eq_zero {g : G} (hg : g ≠ 0) (x : Matrix ι ι ℂ) : (P.Q g x).trace = 0 := by
  have h := P.trace_orth (Ne.symm hg) 1 x
  rwa [P.one, conjTranspose_one, Matrix.one_mul] at h

/-- **The adjoint carries `C_g` onto `C_{-g}`** (Lemma 15.17), from the products, the unit and the
orthogonality of the grades. -/
theorem adjoint_grade (g : G) (x : Matrix ι ι ℂ) : P.Q (-g) ((P.Q g x)ᴴ) = (P.Q g x)ᴴ := by
  set w := (P.Q g x)ᴴ
  have zero (k : G) (hk : k ≠ -g) : P.Q k w = 0 := by
    have hgk : g + k ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_right h)
    have t : ((P.Q k w)ᴴ * w).trace = 0 := by
      have e : (P.Q k w)ᴴ * w = (P.Q g x * P.Q k w)ᴴ := by
        rw [conjTranspose_mul]
      rw [e, trace_conjTranspose, ← P.mul, P.trace_eq_zero hgk, star_zero]
    have t' : ((P.Q k w)ᴴ * P.Q k w).trace = 0 := by
      rw [P.selfAdjoint, P.idem]
      rwa [P.selfAdjoint] at t
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp t'
  calc P.Q (-g) w = ∑ k, P.Q k w := by
        rw [Finset.sum_eq_single (-g)]
        · intro k _ hk; exact zero k hk
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = w := P.sum w

/-- **The adjoint exchanges the grades `b` and `-b`**: `Q_(-b)(xᴴ) = (Q_b x)ᴴ`. -/
theorem Q_conjTranspose (b : G) (x : Matrix ι ι ℂ) : P.Q (-b) xᴴ = (P.Q b x)ᴴ := by
  conv_lhs => rw [← P.sum x, conjTranspose_sum, map_sum]
  rw [Finset.sum_eq_single b]
  · rw [P.adjoint_grade]
  · intro g _ hg
    rw [← P.adjoint_grade g x, P.comp, ite_eq_right (fun h => hg (neg_injective h).symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

end GradedLaws

/-- The conjugate transpose of a matrix unit is the transposed matrix unit. -/
theorem conjTranspose_single_one (i j : ι) :
    (single i j (1 : ℂ))ᴴ = single j i 1 := by
  ext a b
  simp only [conjTranspose_apply, single_apply]
  by_cases h₁ : i = b <;> by_cases h₂ : j = a <;> simp [h₁, h₂]

namespace GradedProjections

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (P : GradedProjections ι G)

/-- The Gram scalar: `|ι| / |G|`, the value forced on `gramConst` by the traces. -/
def κ (_ : GradedProjections ι G) : ℝ :=
  if Fintype.card ι = 0 then 1 else (Fintype.card ι : ℝ) / Fintype.card G

/-- The scalar `κ` of the graded projections is positive. -/
theorem κ_pos : 0 < P.κ := by
  unfold κ
  split_ifs with h
  · exact one_pos
  · have : 0 < Fintype.card ι := Nat.pos_of_ne_zero h
    have : 0 < Fintype.card G := Fintype.card_pos
    positivity

/-- Matrix units have norm one. -/
theorem trace_single_gram (i j : ι) :
    ((single i j (1 : ℂ))ᴴ * single i j 1).trace = 1 := by
  simp

/-- The Gram constant is `|ι| / |G|`: the traces of the Gram identities over all grades add up to
`∑_(i,j) Tr(E_ijᴴ E_ij) = |ι|²`. -/
theorem gramUnits_κ (b : G) :
    ∑ i, ∑ j, (P.Q b (single i j 1))ᴴ * P.Q b (single i j 1) = (P.κ : ℂ) • (1 : Matrix ι ι ℂ) := by
  by_cases hι : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact Subsingleton.elim _ _
  · rw [P.gramUnits b]
    congr 1
    have hn : 0 < Fintype.card ι := Nat.pos_of_ne_zero hι
    have hG : 0 < Fintype.card G := Fintype.card_pos
    have total : ∑ b : G, (∑ i, ∑ j, (P.Q b (single i j 1))ᴴ * P.Q b (single i j 1)).trace =
        (Fintype.card ι : ℂ) * Fintype.card ι := by
      simp only [trace_sum]
      rw [Finset.sum_comm]
      have e (i : ι) : ∑ b : G, ∑ j, ((P.Q b (single i j 1))ᴴ * P.Q b (single i j 1)).trace =
          Fintype.card ι := by
        rw [Finset.sum_comm]
        have e' (j : ι) : ∑ b : G, ((P.Q b (single i j 1))ᴴ * P.Q b (single i j 1)).trace = 1 := by
          simp_rw [P.selfAdjoint, P.toGradedLaws.idem]
          rw [← trace_sum, ← Finset.mul_sum, P.sum, trace_single_gram]
        simp [e']
      simp [e]
    simp_rw [P.gramUnits, trace_smul, trace_one] at total
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul] at total
    have hG' : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    have hn' : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold κ
    rw [ite_eq_right hι]
    push_cast
    have key : P.gramConst * Fintype.card G = Fintype.card ι := by
      apply mul_right_cancel₀ hn'
      linear_combination total
    field_simp
    linear_combination key

/-- **The Gram identity of a grade** (Lemma 15.17): `∑ bᴴ b = κ` for every Parseval frame of
`C_b`. -/
theorem gram_frame (b : G) {κ₂ : Type} [Fintype κ₂] (f : κ₂ → Matrix ι ι ℂ)
    (hf : IsGradeFrame (LinearMap.range (P.Q b)) f) :
    ∑ k, (f k)ᴴ * f k = (P.κ : ℂ) • (1 : Matrix ι ι ℂ) := by
  have fk (k : κ₂) : P.Q b (f k) = f k := P.toGradedLaws.mem_range_iff.mp (hf.1 k)
  have coeff (k : κ₂) (i j : ι) : ((f k)ᴴ * P.Q b (single i j 1)).trace = star (f k i j) := by
    rw [← P.selfAdjoint, fk, trace_mul_single, conjTranspose_apply]
    simp
  have expand (i j : ι) : P.Q b (single i j 1) = ∑ k, star (f k i j) • f k := by
    rw [hf.2 _ (LinearMap.mem_range_self _ _)]
    simp_rw [coeff]
  have inner (k l : κ₂) : ∑ i, ∑ j, f k i j * star (f l i j) = ((f l)ᴴ * f k).trace := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← P.gramUnits_κ b]
  symm
  calc ∑ i, ∑ j, (P.Q b (single i j 1))ᴴ * P.Q b (single i j 1)
      = ∑ i, ∑ j, ∑ k, ∑ l, (f k i j * star (f l i j)) • ((f k)ᴴ * f l) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [expand, conjTranspose_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_smul, star_star, Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.mul_smul, smul_smul]
    _ = ∑ k, ∑ l, (∑ i, ∑ j, f k i j * star (f l i j)) • ((f k)ᴴ * f l) := by
        simp only [Finset.sum_smul]
        exact sum_four_comm _
    _ = ∑ k, (f k)ᴴ * f k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [inner]
        calc ∑ l, ((f l)ᴴ * f k).trace • ((f k)ᴴ * f l)
            = (f k)ᴴ * ∑ l, ((f l)ᴴ * f k).trace • f l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.mul_smul]
          _ = (f k)ᴴ * f k := by rw [← hf.2 _ (hf.1 k)]

/-- **The matching-cut algebra of the graded projections** (Lemma 15.17). -/
def toMatchingCutAlgebra : MatchingCutAlgebra where
  ι := ι
  G := G
  part g := LinearMap.range (P.Q g)
  mul_mem := by
    rintro g h a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, P.mul g h x y⟩
  one_mem := ⟨1, P.one⟩
  star_mem := by
    rintro g a ⟨x, rfl⟩
    exact ⟨_, P.toGradedLaws.adjoint_grade g x⟩
  orthogonal := by
    rintro g h a b hgh ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [P.selfAdjoint, P.comp, ite_eq_right hgh, Matrix.mul_zero, trace_zero]
  gramScalar := P.κ
  gramScalar_pos := P.κ_pos
  gram g := by
    obtain ⟨κ, fκ, b, hb⟩ := exists_gradeFrame (LinearMap.range (P.Q g))
    exact ⟨κ, fκ, b, hb.1, hb.2, P.gram_frame g b hb⟩

/-- The graded part of the matching-cut algebra at `g` is the range of the grade projection. -/
@[simp] theorem toMatchingCutAlgebra_part (g : G) :
    P.toMatchingCutAlgebra.part g = LinearMap.range (P.Q g) := rfl

/-- The Gram scalar of the matching-cut algebra is `κ`. -/
@[simp] theorem toMatchingCutAlgebra_gramScalar : P.toMatchingCutAlgebra.gramScalar = P.κ := rfl

end GradedProjections

end SymPlGH.Evaluation.Odd.Fine
