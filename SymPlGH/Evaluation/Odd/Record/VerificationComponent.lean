module

public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Algebra.CharacterIdempotent
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# The simple verification component under the root

Section 15 (the endomorphisms of the unit in the linear verification
category form a finite-dimensional commutative *-algebra of central elements of R whose two
actions agree on every object by the symmetry, and Theorem 13.32 applies on each of its simple components;
`e` is the simple unit component of the linear verification category containing `α`, and the
decomposition into verification components may refine `h`).

Central elements of `R` act by left multiplications `L_x`; these form a commutative algebra
(`centralMul`) on which `χ(L_x) = ζ_α(x)` is a character (`readingChar`). For a subalgebra `S` of
it closed under the adjoint and containing `L_h`, the character selects an idempotent `L_e ∈ S`
(`exists_component`): `e` is a self-adjoint central idempotent below `h` with `ζ_α(e) = 1`, and
`L_e M = χ(M) L_e` for every `M ∈ S`, so `e S = L.K · L_e`. Applied to the closed actual diagrams
on `h`, this is the simple verification component of Theorem 15.1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
include laws

/-- Left multiplications compose as the product. -/
theorem leftMul_mul_leftMul (x y : R.Reg → L.K) :
    R.leftMul x * R.leftMul y = R.leftMul (R.prod x y) := by
  ext i c
  simp only [Matrix.mul_apply, leftMul_apply, prod]
  calc ∑ t, (∑ a, R.mul i (a, t) * x a) * (∑ b, R.mul t (b, c) * y b)
        = ∑ a, ∑ b, (∑ t, R.mul i (a, t) * R.mul t (b, c)) * (x a * y b) := by
          simp only [Finset.sum_mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ b, (∑ t, R.mul i (t, c) * R.mul t (a, b)) * (x a * y b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [laws.mul_assoc i a b c]
    _ = ∑ a, R.mul i (a, c) * ∑ a', ∑ b, R.mul a (a', b) * x a' * y b := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

/-- Right multiplications compose in the reverse order of the product. -/
theorem rightMul_mul_rightMul (x y : R.Reg → L.K) :
    R.rightMul y * R.rightMul x = R.rightMul (R.prod x y) := by
  ext i c
  simp only [Matrix.mul_apply, rightMul, Matrix.of_apply, prod]
  calc ∑ t, (∑ b, R.mul i (t, b) * y b) * (∑ a, R.mul t (c, a) * x a)
        = ∑ a, ∑ b, (∑ t, R.mul i (t, b) * R.mul t (c, a)) * (x a * y b) := by
          simp only [Finset.sum_mul_sum]
          conv_lhs => enter [2, t]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ b, (∑ t, R.mul i (c, t) * R.mul t (a, b)) * (x a * y b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [laws.mul_assoc i c a b]
    _ = ∑ b, R.mul i (c, b) * ∑ a, ∑ a', R.mul b (a, a') * x a * y a' := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

/-- `L_x^* = L_{x^♯}`, with `L_x` as `R.leftMul`. -/
theorem adj_leftMul' (x : R.Reg → L.K) : R.adj (R.leftMul x) = R.leftMul (R.star x) :=
  R.adj_leftMul laws x

/-- Left multiplication by the unit is the identity. -/
theorem leftMul_unit : R.leftMul R.unit = 1 := by
  ext i c
  simp only [leftMul_apply, Matrix.one_apply]
  rw [← laws.unit_mul i c]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Left multiplication by `x` applied to the unit is `x`. -/
theorem leftMul_mulVec_unit (x : R.Reg → L.K) : R.leftMul x *ᵥ R.unit = x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, leftMul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ c, R.mul i (a, c) * x a * R.unit c = (if i = a then 1 else 0) * x a := by
    intro a
    rw [← laws.mul_unit i a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit laws in
/-- Left multiplication is additive. -/
theorem leftMul_add (x y : R.Reg → L.K) : R.leftMul (x + y) = R.leftMul x + R.leftMul y := by
  ext i c; simp [leftMul_apply, mul_add, Finset.sum_add_distrib]

omit laws in
/-- Left multiplication commutes with scalar multiplication. -/
theorem leftMul_smul (k : L.K) (x : R.Reg → L.K) : R.leftMul (k • x) = k • R.leftMul x := by
  ext i c; simp [leftMul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Left multiplication is injective. -/
theorem leftMul_injective {x y : R.Reg → L.K} (h : R.leftMul x = R.leftMul y) : x = y := by
  rw [← leftMul_mulVec_unit laws x, ← leftMul_mulVec_unit laws y, h]

omit laws in
/-- The product of two elements is the left multiplication applied to the second. -/
theorem prod_eq_leftMul_mulVec (x y : R.Reg → L.K) : R.prod x y = R.leftMul x *ᵥ y := by
  ext i
  simp only [prod, Matrix.mulVec, dotProduct, leftMul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

omit laws in
/-- The product `x y` is the right multiplication by `y` applied to `x`. -/
theorem prod_eq_rightMul_mulVec (x y : R.Reg → L.K) : R.prod x y = R.rightMul y *ᵥ x := by
  ext i
  simp only [prod, Matrix.mulVec, dotProduct, rightMul, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit laws in
/-- A central element commutes with every element. -/
theorem prod_comm_of_central {x : R.Reg → L.K} (hx : R.IsCentral x) (y : R.Reg → L.K) :
    R.prod x y = R.prod y x := by
  rw [prod_eq_leftMul_mulVec, hx, ← prod_eq_rightMul_mulVec]

/-- **The left multiplications by central elements**, a subalgebra of the matrices on `R`. -/
def centralMul : Subalgebra L.K (Matrix R.Reg R.Reg L.K) where
  carrier := {M | ∃ x, R.IsCentral x ∧ M = R.leftMul x}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨R.prod x y, isCentral_prod laws hx hy, leftMul_mul_leftMul laws x y⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, ?_, (leftMul_add x y).symm⟩
    unfold IsCentral at hx hy ⊢
    rw [leftMul_add, hx, hy]
    ext i c; simp [rightMul, mul_add, Finset.sum_add_distrib]
  algebraMap_mem' k := by
    refine ⟨k • R.unit, ?_, ?_⟩
    · unfold IsCentral
      rw [leftMul_smul, leftMul_unit laws]
      ext i c
      simp only [rightMul, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [show ∑ b, R.mul i (c, b) * (k * R.unit b) = k * ∑ b, R.unit b * R.mul i (c, b) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, laws.mul_unit]
    · rw [leftMul_smul, leftMul_unit laws, Algebra.algebraMap_eq_smul_one]

/-- **The character `χ(L_x) = ζ_α(x)`** on the central left multiplications. -/
def readingChar : centralMul laws →ₐ[L.K] L.K where
  toFun M := ∑ i, R.reading i * (M.1 *ᵥ R.unit) i
  map_one' := by
    simp only [OneMemClass.coe_one, Matrix.one_mulVec]
    exact laws.reading_unit
  map_mul' M N := by
    obtain ⟨x, hx, hM⟩ := M.2
    obtain ⟨y, hy, hN⟩ := N.2
    simp only [MulMemClass.coe_mul, hM, hN, leftMul_mul_leftMul laws, leftMul_mulVec_unit laws]
    exact laws.reading_mul x y hx hy
  map_zero' := by simp
  map_add' M N := by
    simp only [AddMemClass.coe_add, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  commutes' k := by
    have h : ((algebraMap L.K (centralMul laws) k : centralMul laws) : Matrix R.Reg R.Reg L.K) =
        k • (1 : Matrix R.Reg R.Reg L.K) := by
      rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
    change ∑ i, R.reading i * (((algebraMap L.K (centralMul laws) k : centralMul laws) :
      Matrix R.Reg R.Reg L.K) *ᵥ R.unit) i = algebraMap L.K L.K k
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, R.reading i * (k * R.unit i) = k * ∑ i, R.reading i * R.unit i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, laws.reading_unit, mul_one]

/-- The reading character of a left multiplication is the reading of the element. -/
theorem readingChar_leftMul {x : R.Reg → L.K} (h : R.leftMul x ∈ centralMul laws) :
    readingChar laws ⟨R.leftMul x, h⟩ = ∑ i, R.reading i * x i := by
  change ∑ i, R.reading i * (R.leftMul x *ᵥ R.unit) i = _
  rw [leftMul_mulVec_unit laws]

open scoped ComplexOrder in
/-- **Positivity of the adjoint**: `A^* A = 0` forces `A = 0`. -/
theorem adj_mul_self_eq_zero {m n : Type} [Fintype m] [Fintype n] {A : Matrix m n L.K}
    (h : R.adj A * A = 0) : A = 0 := by
  have hc : (A.map L.complexEmbedding)ᴴ * A.map L.complexEmbedding = 0 := by
    have := congrArg (fun M => M.map L.complexEmbedding) h
    simp only [Matrix.map_zero _ (map_zero L.complexEmbedding)] at this
    rw [← this]
    ext i j
    simp [Matrix.mul_apply, RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp hc
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa using this

/-- **The simple verification component** (Section 15): for a subalgebra `S` of the
central left multiplications, closed under the adjoint and containing `L_h`, there is a
self-adjoint central idempotent `e` below `h` with `ζ_α(e) = 1`, `L_e ∈ S` and
`L_e M = χ(M) L_e` for every `M ∈ S`. -/
theorem exists_component (S : Subalgebra L.K (Matrix R.Reg R.Reg L.K)) (hS : S ≤ centralMul laws)
    (hstar : ∀ M ∈ S, R.adj M ∈ S) (hroot : R.leftMul R.root ∈ S) :
    ∃ e : R.Reg → L.K, R.IsCentral e ∧ R.prod e e = e ∧ R.prod e R.root = e ∧
      ∑ i, R.reading i * e i = 1 ∧ R.star e = e ∧ R.leftMul e ∈ S ∧
      ∀ (M : Matrix R.Reg R.Reg L.K) (hM : M ∈ S),
        R.leftMul e * M = readingChar laws ⟨M, hS hM⟩ • R.leftMul e := by
  have hcomm : ∀ M ∈ S, ∀ N ∈ S, M * N = N * M := by
    intro M hM N hN
    obtain ⟨x, hx, rfl⟩ := hS hM
    obtain ⟨y, hy, rfl⟩ := hS hN
    rw [leftMul_mul_leftMul laws, leftMul_mul_leftMul laws, prod_comm_of_central hx]
  have hsq : ∀ M ∈ S, M * M = 0 → M = 0 := by
    intro M hM hMM
    have hN := hstar M hM
    have hW : R.adj M * M * (R.adj M * M) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hcomm M hM _ hN, Matrix.mul_assoc,
        hMM, Matrix.mul_zero, Matrix.mul_zero]
    have hWa : R.adj (R.adj M * M) = R.adj M * M := by
      rw [adj_mul, R.adj_adj laws]
    have hW0 : R.adj M * M = 0 := adj_mul_self_eq_zero laws (by rw [hWa]; exact hW)
    exact adj_mul_self_eq_zero laws hW0
  let χ : S →ₐ[L.K] L.K := (readingChar laws).comp (Subalgebra.inclusion hS)
  obtain ⟨E, hEE, hχE, hEM⟩ := SymPlGH.Algebra.Matrix.exists_idempotent_of_character S hcomm hsq χ
  obtain ⟨e, he, hEe⟩ := hS E.2
  have hEE' : E.1 * E.1 = E.1 := congrArg Subtype.val hEE
  have hEM' : ∀ (M : Matrix R.Reg R.Reg L.K) (hM : M ∈ S),
      E.1 * M = readingChar laws ⟨M, hS hM⟩ • E.1 := fun M hM =>
    congrArg Subtype.val (hEM ⟨M, hM⟩)
  have hread : ∑ i, R.reading i * e i = 1 := by
    rw [← hχE]
    change _ = readingChar laws ⟨E.1, hS E.2⟩
    simp only [hEe]
    exact (readingChar_leftMul laws _).symm
  have hidem : R.prod e e = e := by
    apply leftMul_injective laws
    rw [← leftMul_mul_leftMul laws, ← hEe, hEE']
  have hroot' : R.prod e R.root = e := by
    apply leftMul_injective laws
    rw [← leftMul_mul_leftMul laws, ← hEe, hEM' _ hroot]
    have hc : readingChar laws ⟨R.leftMul R.root, hS hroot⟩ = 1 := by
      rw [readingChar_leftMul laws]; exact laws.reading_root
    rw [hc, one_smul]
  have hEs : R.adj E.1 ∈ S := hstar E.1 E.2
  have hχs : readingChar laws ⟨R.adj E.1, hS hEs⟩ = 1 := by
    have h1 : R.adj E.1 = R.leftMul (R.star e) := by rw [hEe, adj_leftMul' laws]
    simp only [h1]
    rw [readingChar_leftMul laws, laws.reading_star e he, hread, map_one]
  have hEadj : E.1 * R.adj E.1 = E.1 := by rw [hEM' _ hEs, hχs, one_smul]
  have hadjE : R.adj E.1 = E.1 := by
    calc R.adj E.1 = R.adj (E.1 * R.adj E.1) := by rw [hEadj]
      _ = E.1 * R.adj E.1 := by rw [adj_mul, R.adj_adj laws]
      _ = E.1 := hEadj
  have hstare : R.star e = e := by
    apply leftMul_injective laws
    rw [← adj_leftMul' laws, ← hEe, hadjE]
  refine ⟨e, he, hidem, hroot', hread, hstare, hEe ▸ E.2, fun M hM => ?_⟩
  rw [← hEe]
  exact hEM' M hM

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
