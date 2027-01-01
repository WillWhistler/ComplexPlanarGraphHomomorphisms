module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# Unital projections give unital `*`-subalgebras (Lemma 15.21, one matrix block)

Lemma 15.21, on a matrix block `X = M_n` with its standard
trace `⟨x, y⟩ = n Tr(x^* y)` (the unit has squared norm `n² = dim X`), in the fibre functor.

Let `a_1, …, a_r` be an orthonormal basis of the range `U` of an orthogonal projection `P`
with `P η = η`. The proof of Lemma 15.21 applies Lemma 13.1 (an actual positive operator is a
positive multiple of a projection) to three actual operators:
`m (P ⊗ I) m^* = L(∑ a_i a_i^*)`, its right version `R(∑ a_i^* a_i)`, and
`T = m (P ⊗ P̄) m^* = ∑_{i,j} |a_i a_j^*⟩⟨a_i a_j^*|`. These three instances of Lemma 13.1 are the
hypotheses `leftR1`, `rightR1`, `gramR1` (each a consequence of the powers rule of Section 13
for the actual operator). From them:

* `∑ a_i a_i^* = (r / n²) 1 = ∑ a_i^* a_i` (`frame_left`, `frame_right`);
* `U` is closed under the adjoint and the product (`star_mem`, `mul_mem`): a unital
  `*`-subalgebra, with `U = span(U U^*)`.

The proof: the frame operator is injective since `η ∈ U`, so its projection is `I`, and the
trace fixes the scalar. `T η = (r/n²) η` fixes the scalar of `T`, its trace `r²/n²` gives
rank `r`, and `T x = 0` forces `x ⊥ U U^*`, so the projection is the identity on
`span(U U^*)`, which therefore has dimension `r` and contains `U` and `U^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

/-- The standard trace form `⟨v, x⟩ = n Tr(v^* x)` as a linear functional in `x`. -/
def hs (v : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun x := (Fintype.card n : ℂ) * trace (vᴴ * x)
  map_add' x y := by rw [Matrix.mul_add,trace_add,mul_add]
  map_smul' c x := by
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,RingHom.id_apply,smul_eq_mul]; ring

/-- The normalized Hilbert-Schmidt pairing is `n · trace (vᴴ x)`. -/
theorem hs_apply (v x : Matrix n n ℂ) : hs v x = (Fintype.card n : ℂ) * trace (vᴴ * x) := rfl

/-- The Hilbert-Schmidt pairing is conjugate-symmetric. -/
theorem conj_hs (v x : Matrix n n ℂ) : conj (hs v x) = hs x v := by
  rw [hs_apply,hs_apply,map_mul,map_natCast,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

/-- A matrix with zero Hilbert-Schmidt norm is zero. -/
theorem hs_self_eq_zero [Nonempty n] {x : Matrix n n ℂ} (h : hs x x = 0) : x = 0 := by
  rw [hs_apply,mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (by exact_mod_cast Fintype.card_ne_zero)
  · exact trace_conjTranspose_mul_self_eq_zero_iff.mp h

/-- The Gram operator `T = ∑_{i,j} |a_i a_j^*⟩⟨a_i a_j^*|` of Lemma 15.21. -/
def gramOp (a : Fin r → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ i, ∑ j, (hs (a i * (a j)ᴴ)).smulRight (a i * (a j)ᴴ)

/-- The Gram operator of a family, as a sum of rank-one maps onto the products `a i (a j)ᴴ`. -/
theorem gramOp_apply (a : Fin r → Matrix n n ℂ) (x : Matrix n n ℂ) :
    gramOp a x = ∑ i, ∑ j, hs (a i * (a j)ᴴ) x • (a i * (a j)ᴴ) := by
  simp [gramOp,LinearMap.sum_apply]

/-- The products `a_i a_j^*` span `W = span(U U^*)`. -/
def prodSpan (a : Fin r → Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (Set.range fun ij : Fin r × Fin r => a ij.1 * (a ij.2)ᴴ)

/-- The products `a i (a j)ᴴ` lie in the product span. -/
theorem prod_mem (a : Fin r → Matrix n n ℂ) (i j : Fin r) : a i * (a j)ᴴ ∈ prodSpan a :=
  Submodule.subset_span ⟨(i,j),rfl⟩

/-- The Gram operator of the family `a` takes values in the span of the products `aᵢ aⱼᴴ`. -/
theorem gramOp_mem (a : Fin r → Matrix n n ℂ) (x : Matrix n n ℂ) : gramOp a x ∈ prodSpan a := by
  rw [gramOp_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (prod_mem a i j)

/-- `⟨x, T x⟩ = ∑ |⟨a_i a_j^*, x⟩|²`, so `T x = 0` forces `x ⊥ U U^*`. -/
theorem hs_orth_of_gramOp_eq_zero (a : Fin r → Matrix n n ℂ) {x : Matrix n n ℂ}
    (zero : gramOp a x = 0) (i j : Fin r) : hs (a i * (a j)ᴴ) x = 0 := by
  have h := congrArg (hs x) zero
  rw [gramOp_apply,map_zero,map_sum] at h
  simp only [map_sum,map_smul,smul_eq_mul] at h
  have term (k l : Fin r) : hs (a k * (a l)ᴴ) x * hs x (a k * (a l)ᴴ) =
      ((Complex.normSq (hs (a k * (a l)ᴴ) x) : ℝ) : ℂ) := by
    rw [← conj_hs (a k * (a l)ᴴ) x,Complex.mul_conj]
  simp only [term] at h
  have h' : ∑ k, ∑ l, Complex.normSq (hs (a k * (a l)ᴴ) x) = 0 := by
    have : ((∑ k, ∑ l, Complex.normSq (hs (a k * (a l)ᴴ) x) : ℝ) : ℂ) = 0 := by
      push_cast; exact h
    exact_mod_cast this
  have nonneg (k : Fin r) : 0 ≤ ∑ l, Complex.normSq (hs (a k * (a l)ᴴ) x) :=
    Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nonneg k).mp h' i (Finset.mem_univ _)
  have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => Complex.normSq_nonneg
    (hs (a i * (a l)ᴴ) x)).mp hk j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp hl

/-- The span of an orthonormal family. -/
abbrev unitSpan (a : Fin r → Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (Set.range a)

section Block

variable [Nonempty n] (a : Fin r → Matrix n n ℂ)
  (ortho : ∀ i j, hs (a i) (a j) = if i = j then 1 else 0)
  (one_mem : (1 : Matrix n n ℂ) ∈ unitSpan a)

include ortho in
/-- An orthogonal family of nonzero matrices is linearly independent. -/
theorem linearIndependent_of_ortho : LinearIndependent ℂ a := by
  rw [Fintype.linearIndependent_iff]
  intro b sum j
  have h := congrArg (hs (a j)) sum
  simp only [map_sum,map_smul,ortho,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero] at h
  exact h

include ortho in
/-- The span of the units has dimension `r`. -/
theorem finrank_unitSpan : Module.finrank ℂ (unitSpan a) = r := by
  rw [finrank_span_eq_card (linearIndependent_of_ortho a ortho),Fintype.card_fin]

include one_mem in
/-- `1 = ∑ c_i a_i` and `1 = ∑ conj c_i a_i^*`. -/
theorem exists_one_eq : ∃ c : Fin r → ℂ, ∑ i, c i • a i = 1 ∧ ∑ i, conj (c i) • (a i)ᴴ = 1 := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp one_mem
  refine ⟨c,hc,?_⟩
  have := congrArg conjTranspose hc
  rw [conjTranspose_sum,conjTranspose_one] at this
  simpa [conjTranspose_smul,Complex.star_def] using this

include one_mem in
/-- The frame operator `∑ a_i a_i^*` is injective, since `η ∈ U`. -/
theorem frame_left_injective {v : n → ℂ} (h : (∑ i, a i * (a i)ᴴ) *ᵥ v = 0) : v = 0 := by
  have quad := congrArg (fun w => star v ⬝ᵥ w) h
  simp only [dotProduct_zero,Matrix.sum_mulVec,dotProduct_sum] at quad
  have term (i : Fin r) : star v ⬝ᵥ ((a i * (a i)ᴴ) *ᵥ v) =
      star ((a i)ᴴ *ᵥ v) ⬝ᵥ ((a i)ᴴ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]
  simp only [term] at quad
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => dotProduct_star_self_nonneg
    ((a i)ᴴ *ᵥ v)).mp quad
  have zero (i : Fin r) : (a i)ᴴ *ᵥ v = 0 :=
    dotProduct_star_self_eq_zero.mp (each i (Finset.mem_univ _))
  obtain ⟨c,_,hc⟩ := exists_one_eq a one_mem
  calc v = (1 : Matrix n n ℂ) *ᵥ v := (one_mulVec v).symm
    _ = 0 := by
      rw [← hc,Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by rw [Matrix.smul_mulVec,zero i,smul_zero]

include one_mem in
/-- The right frame operator `∑ a_i^* a_i` is injective. -/
theorem frame_right_injective {v : n → ℂ} (h : (∑ i, (a i)ᴴ * a i) *ᵥ v = 0) : v = 0 := by
  have quad := congrArg (fun w => star v ⬝ᵥ w) h
  simp only [dotProduct_zero,Matrix.sum_mulVec,dotProduct_sum] at quad
  have term (i : Fin r) : star v ⬝ᵥ (((a i)ᴴ * a i) *ᵥ v) = star (a i *ᵥ v) ⬝ᵥ (a i *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec,dotProduct_mulVec,star_mulVec]
  simp only [term] at quad
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => dotProduct_star_self_nonneg
    (a i *ᵥ v)).mp quad
  have zero (i : Fin r) : a i *ᵥ v = 0 :=
    dotProduct_star_self_eq_zero.mp (each i (Finset.mem_univ _))
  obtain ⟨c,hc,_⟩ := exists_one_eq a one_mem
  calc v = (1 : Matrix n n ℂ) *ᵥ v := (one_mulVec v).symm
    _ = 0 := by
      rw [← hc,Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by rw [Matrix.smul_mulVec,zero i,smul_zero]

/-- An idempotent matrix with trivial kernel is the identity. -/
theorem eq_one_of_idempotent_injective {p : Matrix n n ℂ} (idem : p * p = p)
    (inj : ∀ v, p *ᵥ v = 0 → v = 0) : p = 1 := by
  have fix (v : n → ℂ) : p *ᵥ v = v := by
    have : p *ᵥ (p *ᵥ v - v) = 0 := by
      rw [mulVec_sub,mulVec_mulVec,idem,sub_self]
    exact sub_eq_zero.mp (inj _ this)
  ext i j
  have := congrFun (fix (Pi.single j 1)) i
  simpa [mulVec_single,Matrix.one_apply,Pi.single_apply,eq_comm] using this

include ortho in
/-- Each member of the orthonormal family has `tr (aᵢᴴ aᵢ) = 1 / n`. -/
theorem trace_self (i : Fin r) : trace ((a i)ᴴ * a i) = ((Fintype.card n : ℂ))⁻¹ := by
  have h := ortho i i
  simp only [ite_true,hs_apply] at h
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  linear_combination h

include ortho one_mem in
/-- **(Lemma 15.21), first step.** `m (P ⊗ I) m^* = L(∑ a_i a_i^*)` is a multiple of a
projection by Lemma 13.1, injective since `η ∈ U`, hence a scalar, which the trace fixes:
`∑ a_i a_i^* = (r / n²) 1`. -/
theorem frame_left (leftR1 : ∃ (c : ℂ) (p : Matrix n n ℂ), p * p = p ∧ ∑ i, a i * (a i)ᴴ = c • p) :
    ∑ i, a i * (a i)ᴴ = ((r : ℂ) / (Fintype.card n : ℂ) ^ 2) • (1 : Matrix n n ℂ) := by
  obtain ⟨c,p,idem,eq⟩ := leftR1
  have inj : ∀ v, p *ᵥ v = 0 → v = 0 := fun v hv =>
    frame_left_injective a one_mem (by rw [eq,Matrix.smul_mulVec,hv,smul_zero])
  rw [eq_one_of_idempotent_injective idem inj] at eq
  have tr := congrArg trace eq
  rw [trace_sum,trace_smul,trace_one,smul_eq_mul] at tr
  simp only [fun i => Matrix.trace_mul_comm (a i) (a i)ᴴ,trace_self a ortho,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tr
  rw [eq]
  congr 1
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff (pow_ne_zero 2 hn)]
  have h2 : c * (Fintype.card n : ℂ) * (Fintype.card n : ℂ) =
      (r : ℂ) * (Fintype.card n : ℂ)⁻¹ * (Fintype.card n : ℂ) := by rw [tr]
  rw [inv_mul_cancel_right₀ hn] at h2
  linear_combination h2

include ortho one_mem in
/-- **(Lemma 15.21), right version.** `∑ a_i^* a_i = (r / n²) 1`. -/
theorem frame_right (rightR1 : ∃ (c : ℂ) (p : Matrix n n ℂ), p * p = p ∧ ∑ i, (a i)ᴴ * a i = c • p) :
    ∑ i, (a i)ᴴ * a i = ((r : ℂ) / (Fintype.card n : ℂ) ^ 2) • (1 : Matrix n n ℂ) := by
  obtain ⟨c,p,idem,eq⟩ := rightR1
  have inj : ∀ v, p *ᵥ v = 0 → v = 0 := fun v hv =>
    frame_right_injective a one_mem (by rw [eq,Matrix.smul_mulVec,hv,smul_zero])
  rw [eq_one_of_idempotent_injective idem inj] at eq
  have tr := congrArg trace eq
  rw [trace_sum,trace_smul,trace_one,smul_eq_mul] at tr
  simp only [trace_self a ortho,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at tr
  rw [eq]
  congr 1
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff (pow_ne_zero 2 hn)]
  have h2 : c * (Fintype.card n : ℂ) * (Fintype.card n : ℂ) =
      (r : ℂ) * (Fintype.card n : ℂ)⁻¹ * (Fintype.card n : ℂ) := by rw [tr]
  rw [inv_mul_cancel_right₀ hn] at h2
  linear_combination h2

include ortho in
/-- The Hilbert-Schmidt pairing of `aᵢ aⱼᴴ` with the identity is the Kronecker delta. -/
theorem hs_prod_one (i j : Fin r) : hs (a i * (a j)ᴴ) 1 = if i = j then 1 else 0 := by
  rw [hs_apply,Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.trace_mul_comm,← hs_apply,ortho]

include ortho in
/-- `T η = ∑ a_i a_i^*`. -/
theorem gramOp_one : gramOp a 1 = ∑ i, a i * (a i)ᴴ := by
  rw [gramOp_apply]
  simp only [hs_prod_one a ortho,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

/-- The trace of the Gram operator is the sum of the squared Hilbert-Schmidt norms of the products
    `aᵢ aⱼᴴ`. -/
theorem trace_gramOp :
    LinearMap.trace ℂ _ (gramOp a) = ∑ i, ∑ j, hs (a i * (a j)ᴴ) (a i * (a j)ᴴ) := by
  simp [gramOp,map_sum,LinearMap.trace_smulRight]

include ortho one_mem in
/-- `∑_i ⟨a_i a_j^*, a_i a_j^*⟩ = r / n²` for each `j`. -/
theorem sum_hs_prod (rightR1 : ∃ (c : ℂ) (p : Matrix n n ℂ), p * p = p ∧ ∑ i, (a i)ᴴ * a i = c • p)
    (j : Fin r) :
    ∑ i, hs (a i * (a j)ᴴ) (a i * (a j)ᴴ) = (r : ℂ) / (Fintype.card n : ℂ) ^ 2 := by
  have e (i : Fin r) : hs (a i * (a j)ᴴ) (a i * (a j)ᴴ) =
      (Fintype.card n : ℂ) * trace (a j * ((a i)ᴴ * a i) * (a j)ᴴ) := by
    rw [hs_apply,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp only [e,← Finset.mul_sum,← trace_sum,← Finset.sum_mul,← Finset.mul_sum,
    frame_right a ortho one_mem rightR1,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,trace_smul,
    smul_eq_mul]
  rw [Matrix.trace_mul_comm,trace_self a ortho]
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

include ortho one_mem in
/-- **(Lemma 15.21).** From the three instances of Lemma 13.1, the range `U` of a projection fixing
the unit is a unital `*`-subalgebra: `U = span(U U^*)`, closed under the adjoint and the
product. -/
theorem unital_subalgebra
    (leftR1 : ∃ (c : ℂ) (p : Matrix n n ℂ), p * p = p ∧ ∑ i, a i * (a i)ᴴ = c • p)
    (rightR1 : ∃ (c : ℂ) (p : Matrix n n ℂ), p * p = p ∧ ∑ i, (a i)ᴴ * a i = c • p)
    (gramR1 : ∃ (c : ℂ) (Q : Module.End ℂ (Matrix n n ℂ)), IsIdempotentElem Q ∧ gramOp a = c • Q) :
    unitSpan a = prodSpan a ∧ (∀ x ∈ unitSpan a, xᴴ ∈ unitSpan a) ∧
      (∀ x ∈ unitSpan a, ∀ y ∈ unitSpan a, x * y ∈ unitSpan a) := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set k : ℂ := (r : ℂ) / (Fintype.card n : ℂ) ^ 2 with hkdef
  have hr : r ≠ 0 := by
    rintro rfl
    have : unitSpan a = ⊥ := by simp [unitSpan,Set.range_eq_empty]
    rw [this,Submodule.mem_bot] at one_mem
    exact one_ne_zero one_mem
  have hk : k ≠ 0 := div_ne_zero (by exact_mod_cast hr) (pow_ne_zero 2 hn)
  obtain ⟨c,Q,idem,eqT⟩ := gramR1
  have hT1 : gramOp a 1 = k • (1 : Matrix n n ℂ) := by
    rw [gramOp_one a ortho,frame_left a ortho one_mem leftR1]
  have hQ1 : c • Q 1 = k • (1 : Matrix n n ℂ) := by
    rw [← hT1,eqT]; rfl
  have one_ne : (1 : Matrix n n ℂ) ≠ 0 := one_ne_zero
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hQ1
    exact one_ne (smul_right_injective _ hk (hQ1.symm.trans (smul_zero k).symm))
  have hQ1' : Q 1 = (k / c) • (1 : Matrix n n ℂ) := by
    rw [div_eq_inv_mul,mul_smul,← hQ1,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hidem : Q (Q 1) = Q 1 := congrArg (fun f : Module.End ℂ (Matrix n n ℂ) => f 1) idem.eq
  rw [hQ1',map_smul,hQ1',smul_smul] at hidem
  have ratio : k / c * (k / c) = k / c := smul_left_injective ℂ one_ne hidem
  have kc : k / c = 1 := by
    have nz : k / c ≠ 0 := div_ne_zero hk hc
    have := mul_left_cancel₀ nz (ratio.trans (mul_one _).symm)
    exact this
  have ck : c = k := by
    rw [div_eq_one_iff_eq hc] at kc; exact kc.symm
  -- the rank of `Q`
  have trQ : LinearMap.trace ℂ _ Q = r := by
    have t := trace_gramOp a
    rw [Finset.sum_comm] at t
    simp only [sum_hs_prod a ortho one_mem rightR1,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,eqT,map_smul,smul_eq_mul,ck] at t
    have := mul_left_cancel₀ hk (t.trans (mul_comm _ _))
    exact this
  have finQ : Module.finrank ℂ (LinearMap.range Q) = r := by
    have := ((LinearMap.isProj_range_iff_isIdempotentElem Q).mpr idem).trace
    rw [trQ] at this
    exact_mod_cast this.symm
  have rangeQ_le : LinearMap.range Q ≤ prodSpan a := by
    rintro _ ⟨x,rfl⟩
    have : Q x = c⁻¹ • gramOp a x := by
      rw [eqT,LinearMap.smul_apply,smul_smul,inv_mul_cancel₀ hc,one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (gramOp_mem a x)
  have le_rangeQ : prodSpan a ≤ LinearMap.range Q := by
    intro w hw
    set x := w - Q w with hx
    have Qx : Q x = 0 := by
      rw [hx,map_sub]
      have : Q (Q w) = Q w := congrArg (fun f : Module.End ℂ (Matrix n n ℂ) => f w) idem.eq
      rw [this,sub_self]
    have Tx : gramOp a x = 0 := by rw [eqT,LinearMap.smul_apply,Qx,smul_zero]
    have orth : prodSpan a ≤ LinearMap.ker (hs x) := by
      rw [prodSpan,Submodule.span_le]
      rintro _ ⟨⟨i,j⟩,rfl⟩
      change hs x (a i * (a j)ᴴ) = 0
      rw [← conj_hs,hs_orth_of_gramOp_eq_zero a Tx i j,map_zero]
    have xmem : x ∈ prodSpan a := Submodule.sub_mem _ hw (rangeQ_le ⟨w,rfl⟩)
    have : x = 0 := hs_self_eq_zero (orth xmem)
    rw [hx,sub_eq_zero] at this
    rw [this]
    exact ⟨w,rfl⟩
  have rangeQ_eq : LinearMap.range Q = prodSpan a := le_antisymm rangeQ_le le_rangeQ
  obtain ⟨c1,hc1,hc1'⟩ := exists_one_eq a one_mem
  have unit_le : unitSpan a ≤ prodSpan a := by
    rw [unitSpan,Submodule.span_le]
    rintro _ ⟨m,rfl⟩
    have : a m = ∑ i, conj (c1 i) • (a m * (a i)ᴴ) := by
      conv_lhs => rw [← Matrix.mul_one (a m),← hc1',Matrix.mul_sum]
      simp only [Matrix.mul_smul]
    rw [SetLike.mem_coe,this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (prod_mem a m i)
  have eqU : unitSpan a = prodSpan a := Submodule.eq_of_le_of_finrank_eq unit_le
    ((finrank_unitSpan a ortho).trans (rangeQ_eq ▸ finQ).symm)
  have adj_mem (m : Fin r) : (a m)ᴴ ∈ unitSpan a := by
    rw [eqU]
    have : (a m)ᴴ = ∑ i, c1 i • (a i * (a m)ᴴ) := by
      conv_lhs => rw [← Matrix.one_mul (a m)ᴴ,← hc1,Matrix.sum_mul]
      simp only [Matrix.smul_mul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (prod_mem a i m)
  have star_mem : ∀ x ∈ unitSpan a, xᴴ ∈ unitSpan a := by
    intro x hx
    obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    rw [conjTranspose_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ (adj_mem i)
  refine ⟨eqU,star_mem,?_⟩
  intro x hx y hy
  obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨e,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (star_mem y hy)
  have hy' : y = ∑ k, star (e k) • (a k)ᴴ := by
    have := congrArg conjTranspose he
    rw [conjTranspose_conjTranspose,conjTranspose_sum] at this
    rw [← this]
    simp [conjTranspose_smul]
  rw [hy',Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
  rw [Matrix.mul_smul,eqU]
  exact Submodule.smul_mem _ _ (prod_mem a i k)

end Block

end SymPlGH.Evaluation.Odd.Matching
