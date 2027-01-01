module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

/-!
# Unitary freedom of Kraus representations

Two linearly independent families `A, B : ι → Matrix n m ℂ` with the same channel
`X ↦ ∑ i, A i * X * (A i)ᴴ` differ by a unitary `U : Matrix ι ι ℂ`: `B i = ∑ j, U i j • A j`.
The unitary is `U = (G⁻¹ Mᴴ N)ᵀ`, where `M` and `N` stack the families as columns and `G = Mᴴ M` is the Gram
matrix, so it has algebraic entries when the families do.
-/

open Matrix
open scoped ComplexOrder

namespace Matrix.Kraus

variable {ι n m : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype m]

/-- The family `A` stacked as the columns of a matrix on `n × m`. -/
def stack (A : ι → Matrix n m ℂ) : Matrix (n × m) ι ℂ := Matrix.of fun p i => A i p.1 p.2

/-- The channel of a Kraus family. -/
def channel (A : ι → Matrix n m ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ := ∑ i, A i * X * (A i)ᴴ

omit [DecidableEq ι] [Fintype n] in
lemma channel_apply (A : ι → Matrix n m ℂ) (X : Matrix m m ℂ) (a b : n) :
    channel A X a b = ∑ k, ∑ c, X k c * (stack A * (stack A)ᴴ) (a, k) (b, c) := by
  simp only [channel, Matrix.sum_apply, Matrix.mul_apply, stack, Matrix.conjTranspose_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] [Fintype n] in
lemma channel_eq_iff_stack (A B : ι → Matrix n m ℂ) :
    (∀ X, channel A X = channel B X) ↔ stack A * (stack A)ᴴ = stack B * (stack B)ᴴ := by
  classical
  constructor
  · intro h
    ext ⟨a, k⟩ ⟨b, c⟩
    have := congrFun (congrFun (h (Matrix.single k c 1)) a) b
    simpa [channel_apply, Matrix.single_apply, ite_and] using this
  · intro h X
    ext a b
    rw [channel_apply, channel_apply, h]

omit [DecidableEq ι] [Fintype n] in
/-- The channels agree once they agree on a spanning set. -/
lemma channel_eq_of_span {A B : ι → Matrix n m ℂ} {S : Set (Matrix m m ℂ)}
    (hS : Submodule.span ℂ S = ⊤) (h : ∀ X ∈ S, channel A X = channel B X) (X : Matrix m m ℂ) :
    channel A X = channel B X := by
  have hX : X ∈ Submodule.span ℂ S := hS ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [channel]
  | add x y _ _ hx hy =>
    simp only [channel, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]
  | smul c x _ hx =>
    simp only [channel, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] at hx ⊢
    rw [hx]

omit [DecidableEq ι] in
/-- The channels agree when the trace forms `∑ i, tr (A iᴴ X A i Y)` agree. -/
lemma channel_eq_of_trace {A B : ι → Matrix n m ℂ}
    (h : ∀ (X : Matrix n n ℂ) (Y : Matrix m m ℂ),
      ∑ i, ((A i)ᴴ * X * A i * Y).trace = ∑ i, ((B i)ᴴ * X * B i * Y).trace)
    (Y : Matrix m m ℂ) : channel A Y = channel B Y := by
  classical
  have key : ∀ (C : ι → Matrix n m ℂ) (X : Matrix n n ℂ),
      ∑ i, ((C i)ᴴ * X * C i * Y).trace = (X * channel C Y).trace := by
    intro C X
    simp only [channel, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ X,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  ext a b
  have := h (Matrix.single b a 1) Y
  rw [key, key, Matrix.trace_single_mul, Matrix.trace_single_mul] at this
  simpa using this

/-- Linear independence of the family gives an invertible Gram matrix of the stack. -/
lemma isUnit_gram {A : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A) :
    IsUnit ((stack A)ᴴ * stack A) := by
  have hcol : LinearIndependent ℂ (stack A).col := by
    have : (stack A).col = fun i => (LinearEquiv.curry ℂ ℂ n m).symm (A i) := by
      funext i p; rfl
    rw [this]
    exact hA.map' _ (LinearEquiv.ker _)
  have hinj : Function.Injective (stack A).mulVec := Matrix.mulVec_injective_iff.2 hcol
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : ((stack A)ᴴ * stack A) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
  have : v - w = 0 := hinj (by rw [h0, Matrix.mulVec_zero])
  exact sub_eq_zero.1 this

/-- The transfer matrix `W = G⁻¹ Mᴴ N` of two stacked families. -/
noncomputable def krausTransfer (A B : ι → Matrix n m ℂ) : Matrix ι ι ℂ :=
  ((stack A)ᴴ * stack A)⁻¹ * (stack A)ᴴ * stack B

lemma krausTransfer_spec {A B : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    (h : stack A * (stack A)ᴴ = stack B * (stack B)ᴴ) :
    stack B = stack A * krausTransfer A B ∧ krausTransfer A B * (krausTransfer A B)ᴴ = 1 := by
  classical
  set M := stack A
  set N := stack B
  set L := ((M)ᴴ * M)⁻¹ * Mᴴ with hL
  have hdet : IsUnit ((M)ᴴ * M).det := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram hA)
  have hLM : L * M = 1 := by
    rw [hL, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hW : krausTransfer A B = L * N := rfl
  have hPM : (1 - M * L) * M = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hLM, Matrix.mul_one, sub_self]
  have hR : (1 - M * L) * N = 0 := by
    rw [← Matrix.self_mul_conjTranspose_eq_zero]
    calc (1 - M * L) * N * ((1 - M * L) * N)ᴴ
        = (1 - M * L) * (N * Nᴴ) * (1 - M * L)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((1 - M * L) * M) * ((1 - M * L) * M)ᴴ := by
          rw [← h, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPM, Matrix.zero_mul]
  have hN : N = M * krausTransfer A B := by
    rw [hW, ← Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hR
    exact hR
  refine ⟨hN, ?_⟩
  have e1 : L * (M * Mᴴ) * Lᴴ = 1 := by
    rw [← Matrix.mul_assoc, hLM, Matrix.one_mul, ← Matrix.conjTranspose_mul, hLM,
      Matrix.conjTranspose_one]
  rw [h, hN] at e1
  rw [← e1, Matrix.conjTranspose_mul]
  calc krausTransfer A B * (krausTransfer A B)ᴴ
      = (L * M) * krausTransfer A B * (krausTransfer A B)ᴴ * (L * M)ᴴ := by
        rw [hLM, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Unitary freedom of Kraus representations**, for stacked families with equal outer products. -/
theorem kraus_unitary_freedom_of_stack {A B : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    (h : stack A * (stack A)ᴴ = stack B * (stack B)ᴴ) :
    ((krausTransfer A B)ᵀ)ᴴ * (krausTransfer A B)ᵀ = 1 ∧ (krausTransfer A B)ᵀ * ((krausTransfer A B)ᵀ)ᴴ = 1 ∧
      ∀ i, B i = ∑ j, (krausTransfer A B)ᵀ i j • A j := by
  obtain ⟨hN, hWW⟩ := krausTransfer_spec hA h
  have hWW' : (krausTransfer A B)ᴴ * krausTransfer A B = 1 := mul_eq_one_comm.1 hWW
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hWW,
      Matrix.transpose_one]
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hWW',
      Matrix.transpose_one]
  · intro i
    ext a k
    have := congrFun (congrFun hN (a, k)) i
    simp only [stack, Matrix.of_apply, Matrix.mul_apply] at this
    rw [this]
    simp [Matrix.sum_apply, Matrix.transpose_apply, mul_comm]

/-- **Unitary freedom of Kraus representations.** Two families with the same channel, the first linearly
independent, differ by a unitary: `B i = ∑ j, U i j • A j`. -/
theorem kraus_unitary_freedom {A B : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    (h : ∀ X, ∑ i, A i * X * (A i)ᴴ = ∑ i, B i * X * (B i)ᴴ) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i, B i = ∑ j, U i j • A j :=
  ⟨_, kraus_unitary_freedom_of_stack hA ((channel_eq_iff_stack A B).1 h)⟩

/-! ### Algebraic entries -/

section Algebraic

local notation "𝔸" => algebraicClosure ℚ ℂ

lemma star_mem_alg {z : ℂ} (hz : z ∈ 𝔸) : star z ∈ 𝔸 := by
  rw [mem_algebraicClosure_iff] at hz ⊢
  exact hz.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)

lemma mul_mem_alg {p q r : Type*} [Fintype q] {P : Matrix p q ℂ} {Q : Matrix q r ℂ}
    (hP : ∀ i j, P i j ∈ 𝔸) (hQ : ∀ i j, Q i j ∈ 𝔸) (i : p) (j : r) : (P * Q) i j ∈ 𝔸 := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hP i k) (hQ k j)

lemma conjTranspose_mem_alg {p q : Type*} {P : Matrix p q ℂ} (hP : ∀ i j, P i j ∈ 𝔸) (i : q) (j : p) :
    Pᴴ i j ∈ 𝔸 :=
  star_mem_alg (hP j i)

lemma det_mem_alg {p : Type*} [Fintype p] [DecidableEq p] {P : Matrix p p ℂ} (hP : ∀ i j, P i j ∈ 𝔸) :
    P.det ∈ 𝔸 := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => hP (σ i) i) _

lemma inv_mem_alg {p : Type*} [Fintype p] [DecidableEq p] {P : Matrix p p ℂ} (hP : ∀ i j, P i j ∈ 𝔸)
    (i j : p) : P⁻¹ i j ∈ 𝔸 := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine mul_mem (inv_mem (det_mem_alg hP)) (det_mem_alg fun a b => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact hP a b

lemma krausTransfer_mem_alg {A B : ι → Matrix n m ℂ} (hA : ∀ i a b, IsAlgebraic ℚ (A i a b))
    (hB : ∀ i a b, IsAlgebraic ℚ (B i a b)) (i j : ι) : IsAlgebraic ℚ (krausTransfer A B i j) := by
  have hM : ∀ p i, stack A p i ∈ 𝔸 := fun p i => mem_algebraicClosure_iff.2 (hA i p.1 p.2)
  have hN : ∀ p i, stack B p i ∈ 𝔸 := fun p i => mem_algebraicClosure_iff.2 (hB i p.1 p.2)
  rw [← mem_algebraicClosure_iff]
  exact mul_mem_alg (mul_mem_alg (inv_mem_alg (mul_mem_alg (conjTranspose_mem_alg hM) hM))
    (conjTranspose_mem_alg hM)) hN i j

/-- **Unitary freedom with algebraic entries.** When the entries of both families are algebraic over `ℚ`, the
unitary can be chosen with algebraic entries. -/
theorem kraus_unitary_freedom_alg {A B : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    (h : ∀ X, ∑ i, A i * X * (A i)ᴴ = ∑ i, B i * X * (B i)ᴴ)
    (hAalg : ∀ i a b, IsAlgebraic ℚ (A i a b)) (hBalg : ∀ i a b, IsAlgebraic ℚ (B i a b)) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i j, IsAlgebraic ℚ (U i j)) ∧
      ∀ i, B i = ∑ j, U i j • A j := by
  obtain ⟨h1, h2, h3⟩ := kraus_unitary_freedom_of_stack hA ((channel_eq_iff_stack A B).1 h)
  exact ⟨_, h1, h2, fun i j => krausTransfer_mem_alg hAalg hBalg j i, h3⟩

/-- Unitary freedom with algebraic entries, from channels agreeing on a spanning set. -/
theorem kraus_unitary_freedom_alg_of_span {A B : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    {S : Set (Matrix m m ℂ)} (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ X ∈ S, ∑ i, A i * X * (A i)ᴴ = ∑ i, B i * X * (B i)ᴴ)
    (hAalg : ∀ i a b, IsAlgebraic ℚ (A i a b)) (hBalg : ∀ i a b, IsAlgebraic ℚ (B i a b)) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i j, IsAlgebraic ℚ (U i j)) ∧
      ∀ i, B i = ∑ j, U i j • A j :=
  kraus_unitary_freedom_alg hA (channel_eq_of_span hS h) hAalg hBalg

/-- Unitary freedom with algebraic entries, from equal trace forms `∑ i, tr (A iᴴ X A i Y)`. -/
theorem kraus_unitary_freedom_alg_of_trace {A B : ι → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    (h : ∀ (X : Matrix n n ℂ) (Y : Matrix m m ℂ),
      ∑ i, ((A i)ᴴ * X * A i * Y).trace = ∑ i, ((B i)ᴴ * X * B i * Y).trace)
    (hAalg : ∀ i a b, IsAlgebraic ℚ (A i a b)) (hBalg : ∀ i a b, IsAlgebraic ℚ (B i a b)) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i j, IsAlgebraic ℚ (U i j)) ∧
      ∀ i, B i = ∑ j, U i j • A j :=
  kraus_unitary_freedom_alg hA (channel_eq_of_trace h) hAalg hBalg

end Algebraic

end Matrix.Kraus
