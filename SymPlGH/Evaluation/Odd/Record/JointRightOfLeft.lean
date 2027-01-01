module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right joint weight from the left one

Two inclusions `f g : Matrix J Z ℂ` of a centre into a carrier, natural for a carrier passage, read the
two partial traces of a middle `Q = Σ c E (X ⊗ Xᵀ)` against the same contraction `H`. Hence the left and
right joint weights are `f v` and `g v` for one vector `v`. When both inclusions take a common product
`m (f ⊗ f) = f n`, `m (g ⊗ g) = g n` and `T f = g`, idempotence of the left weight gives idempotence of the
right weight (`right_of_leg_data`, with the terminal `Unit` of the opened letters).
-/


namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData
open Matrix SymPlGH.CopyPartition
open scoped Kronecker
variable {Y J Z : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Z]

/-- For a passage natural along `m` and `A_a = Σ_u m_{u a} H_u`, the sum of the traces of `D A_k` against the code
blocks of `p` is the `m`-combination of the traces of `D H_z` against the code blocks of `r`. -/
theorem rect_trace_pass (p : Matrix (Y × J) (J × Y) ℂ)
    (r : Matrix (Y × Z) (Z × Y) ℂ) (m : Matrix Z J ℂ)
    (nat : MatrixPassNatural p r m) (D : Matrix Y Y ℂ)
    (H : Z → Matrix Y Y ℂ) (A : J → Matrix Y Y ℂ)
    (hm : ∀ a, A a = ∑ u, m u a • H u) (a : J) :
    (∑ k, (D * A k * codeBlock p k a).trace) =
      ∑ t, m t a * ∑ z, (D * H z * codeBlock r z t).trace := by
  have h (z : Z) : ∑ t, m t a • codeBlock r z t = ∑ b, m z b • codeBlock p b a := by
    ext y' y
    have e := congrFun (congrFun nat (y',z)) (a,y)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type_right (f := fun i : Y × J => _)] at e
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, codeBlock, Matrix.of_apply]
    simpa only [mul_comm] using e
  simp_rw [hm, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul] using congrArg (fun v => (D * H z * v).trace) (h z).symm

omit [Fintype J] in
/-- If `Σ_z fᴴ_{z j} ψ_z = b · conj (W_j)` for all `j` with `b ≠ 0`, then `W = f v` with `v_z = conj (ψ_z / b)`. -/
theorem joint_weight (f : Matrix J Z ℂ) (ψ : Z → ℂ) (W : J → ℂ)
    (b : ℂ) (hb : b ≠ 0)
    (h : ∀ j, (∑ z, fᴴ z j * ψ z) = b * Star.star (W j)) :
    W = f *ᵥ (fun z => Star.star (b⁻¹ * ψ z)) := by
  funext j
  have e := congrArg Star.star (h j)
  simp only [Matrix.conjTranspose_apply, star_sum, star_mul, _root_.star_star] at e
  apply mul_right_cancel₀ (star_ne_zero.mpr hb)
  rw [← e, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [star_mul, star_inv₀]
  have hb' : Star.star b ≠ 0 := star_ne_zero.mpr hb
  field_simp

/-- The quadratic map `x ↦ m (x ⊗ x)` of a product `m : K → K × K`. -/
def jointSq {K : Type} [Fintype K] (m : Matrix K (K × K) ℂ) (x : K → ℂ) : K → ℂ :=
  m *ᵥ fun a => x a.1 * x a.2

/-- Entry `j` of `jointSq m x` is `Σ_{a,b} m_{j,(a,b)} x_a x_b`. -/
theorem jointSq_apply (m : Matrix J (J × J) ℂ) (x : J → ℂ) (j : J) :
    jointSq m x j = ∑ a, ∑ b, m j (a,b) * x a * x b := by
  simp only [jointSq, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    mul_assoc]

/-- If `m (f ⊗ f) = f n`, then `jointSq m (f v) = f (jointSq n v)`. -/
theorem jointSq_map (m : Matrix J (J × J) ℂ) (n : Matrix Z (Z × Z) ℂ) (f : Matrix J Z ℂ)
    (hm : m * (f ⊗ₖ f) = f * n) (v : Z → ℂ) :
    jointSq m (f *ᵥ v) = f *ᵥ jointSq n v := by
  unfold jointSq
  rw [mulVec_mulVec, ← hm, ← mulVec_mulVec]
  congr 1
  funext a
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- If `f` and `g` both intertwine the products `m` and `n`, `T f = g`, `L = f v` and `R = g v`, then `L` idempotent
under `m` implies `R` idempotent under `m`. -/
theorem jointSq_right (m : Matrix J (J × J) ℂ) (n : Matrix Z (Z × Z) ℂ)
    (f g : Matrix J Z ℂ) (T : Matrix J J ℂ) (hT : T * f = g)
    (hf : m * (f ⊗ₖ f) = f * n) (hg : m * (g ⊗ₖ g) = g * n)
    (L R : J → ℂ) (v : Z → ℂ) (hL : L = f *ᵥ v) (hR : R = g *ᵥ v)
    (h : jointSq m L = L) : jointSq m R = R := by
  rw [hL, jointSq_map m n f hf] at h
  rw [hR, jointSq_map m n g hg, ← hT, ← mulVec_mulVec, ← mulVec_mulVec, h]

/-- The right joint weight is idempotent when the left one is: both weights are read through inclusions `f`, `g`
natural for the passage, intertwining the products and related by `T f = g`. -/
theorem joint_right_of_left
    (p : Matrix (Y × J) (J × Y) ℂ) (r : Matrix (Y × Z) (Z × Y) ℂ)
    (f g : Matrix J Z ℂ) (nf : MatrixPassNatural p r fᴴ) (ng : MatrixPassNatural p r gᴴ)
    (D : Matrix Y Y ℂ) (H : Z → Matrix Y Y ℂ) (A B : J → Matrix Y Y ℂ)
    (hf : ∀ k, A k = ∑ u, fᴴ u k • H u) (hg : ∀ k, B k = ∑ u, gᴴ u k • H u)
    (L R : J → ℂ) (b : ℂ) (hb : b ≠ 0)
    (hL : ∀ j, ∑ k, (D * A k * codeBlock p k j).trace = b * Star.star (L j))
    (hR : ∀ j, ∑ k, (D * B k * codeBlock p k j).trace = b * Star.star (R j))
    (m : Matrix J (J × J) ℂ) (n : Matrix Z (Z × Z) ℂ)
    (T : Matrix J J ℂ) (hT : T * f = g)
    (mf : m * (f ⊗ₖ f) = f * n) (mg : m * (g ⊗ₖ g) = g * n)
    (hl : ∀ j, ∑ a, ∑ a', m j (a,a') * L a * L a' = L j) :
    ∀ j, ∑ a, ∑ a', m j (a,a') * R a * R a' = R j := by
  let ψ (t : Z) := ∑ z, (D * H z * codeBlock r z t).trace
  have l := joint_weight f ψ L b hb fun j =>
    (rect_trace_pass p r fᴴ nf D H A hf j).symm.trans (hL j)
  have rr := joint_weight g ψ R b hb fun j =>
    (rect_trace_pass p r gᴴ ng D H B hg j).symm.trans (hR j)
  have h : jointSq m L = L := funext fun j => (jointSq_apply m L j).trans (hl j)
  intro j
  exact (jointSq_apply m R j).symm.trans
    (congrFun (jointSq_right m n f g T hT mf mg L R _ l rr h) j)

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData


namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData
open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y J Z K T : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Z]
  [Fintype K] [DecidableEq K] [Fintype T]

omit [Fintype Y] [DecidableEq Y] [Fintype J] in
/-- A sum of letters `X (l a)` with coefficients `c E_{a k} z_a` is rewritten as an `fᴴ`-combination of contracted
letters, when the leg indicator factors through `dᴴ` and `dᴴ E = V fᴴ`. -/
theorem contract_leg_sum (E : Matrix T J ℂ) (V : Matrix K Z ℂ) (f : Matrix J Z ℂ)
    (X : K → Matrix Y Y ℂ) (l : T → K) (z : T → ℂ) (d : Matrix T K ℂ)
    (c t : ℂ) (hd : ∀ a i, (if l a = i then z a else 0) = t * dᴴ i a)
    (hr : dᴴ * E = V * fᴴ) (k : J) :
    (∑ a, (c * E a k * z a) • X (l a)) =
      ∑ u, fᴴ u k • (∑ i, (c * t * V i u) • X i) := by
  calc
    _ = ∑ a, ∑ i, (c * E a k * (t * dᴴ i a)) • X i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [← hd, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    _ = ∑ i, (c * t * (dᴴ * E) i k) • X i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine congrArg (fun t => t • _) ?_
      ring
    _ = _ := by
      rw [hr]
      simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      refine congrArg (fun t => t • _) ?_
      ring

/-- A letter padded by the trivial `Unit` factor. -/
abbrev padLetter (X : Matrix Y Y ℂ) := X ⊗ₖ (1 : Matrix Unit Unit ℂ)
/-- A letter acting on the first factor of a pair of padded strands. -/
abbrev leftLetter (X : Matrix Y Y ℂ) := X ⊗ₖ (1 : Matrix (Y × Unit) (Y × Unit) ℂ)
/-- The transposed letter acting on the second (mate) padded strand. -/
abbrev mateLetter (X : Matrix Y Y ℂ) := (1 : Matrix Y Y ℂ) ⊗ₖ padLetter Xᵀ

/-- The `Unit`-padded form of the two leg traces: with `B` commuting with `D`, the left trace of `X ⊗ Bᵀ` is `tr B ·
tr (D X S)` and the mate trace is `tr X · tr (D B S)`. -/
theorem joint_leg_unit (D X B S : Matrix Y Y ℂ) (hc : B * D = D * B) :
    (leftLetter D * (X ⊗ₖ padLetter Bᵀ) * leftLetter S).trace =
      B.trace * (D * X * S).trace ∧
    (mateLetter D * (X ⊗ₖ padLetter Bᵀ) * mateLetter S).trace =
      X.trace * (D * B * S).trace := by
  unfold leftLetter mateLetter padLetter
  constructor
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
      trace_kronecker, trace_kronecker, trace_transpose, trace_one]
    simp [mul_comm]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul,
      trace_kronecker, trace_kronecker, ← transpose_mul, ← transpose_mul,
      trace_transpose, hc, trace_mul_comm S, trace_one]
    simp

/-- The `Unit`-padded form of `joint_leg_sums`: the left and mate partial traces of `Q` are `tr (D A₁ S)` and `tr (D
A₂ S)`. -/
theorem joint_sum_unit (D S : Matrix Y Y ℂ)
    (X B : T → Matrix Y Y ℂ) (e : T → ℂ) (hc : ∀ a, B a * D = D * B a) :
    let Q := ∑ a, e a • (X a ⊗ₖ padLetter (B a)ᵀ)
    let A₁ := ∑ a, (e a * (B a).trace) • X a
    let A₂ := ∑ a, (e a * (X a).trace) • B a
    (leftLetter D * Q * leftLetter S).trace = (D * A₁ * S).trace ∧
      (mateLetter D * Q * mateLetter S).trace = (D * A₂ * S).trace := by
  dsimp only
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sum, trace_smul, smul_eq_mul,
    fun a => (joint_leg_unit D (X a) (B a) S (hc a)).1,
    fun a => (joint_leg_unit D (X a) (B a) S (hc a)).2]
  simp only [mul_assoc, and_self]

/-- The matrix sending a pair `(a₁, a₂)` to `a₂` with weight `η a₁`: the unit `η` placed in the first factor. -/
def unitInFirst (η : K → ℂ) : Matrix (K × K) K ℂ :=
  Matrix.of fun a i => if a.2 = i then η a.1 else 0

/-- The matrix sending a pair `(a₁, a₂)` to `a₁` with weight `η a₂`: the unit `η` placed in the second factor. -/
def unitInSecond (η : K → ℂ) : Matrix (K × K) K ℂ :=
  Matrix.of fun a i => if a.1 = i then η a.2 else 0

omit [Fintype Y] in
/-- The mate letter of a Hermitian matrix is Hermitian. -/
theorem mateLetter_hermitian (D : Matrix Y Y ℂ) (hD : Dᴴ = D) :
    (mateLetter D)ᴴ = mateLetter D := by
  have e : (Dᵀ)ᴴ = Dᵀ := by
    ext a b
    exact congrFun (congrFun hD b) a
  simp only [mateLetter, padLetter, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, e]

set_option maxHeartbeats 1200000 in
/-- From the leg data of a middle `Q` built from letters `X a` with traces given by the unit `η`, idempotence of the
left joint weight implies idempotence of the right joint weight. -/
theorem right_of_leg_data
    (p : Matrix (Y × J) (J × Y) ℂ) (r : Matrix (Y × Z) (Z × Y) ℂ)
    (f g : Matrix J Z ℂ) (nf : MatrixPassNatural p r fᴴ) (ng : MatrixPassNatural p r gᴴ)
    (D : Matrix Y Y ℂ) (hD : Dᴴ = D) (X : K → Matrix Y Y ℂ) (η : K → ℂ) (t c : ℂ)
    (hX : ∀ a, (X a).trace = t * Star.star (η a)) (hc : ∀ a, X a * D = D * X a)
    (E : Matrix (K × K) J ℂ) (V : Matrix K Z ℂ)
    (h1 : (unitInSecond η)ᴴ * E = V * fᴴ) (h2 : (unitInFirst η)ᴴ * E = V * gᴴ)
    (Q : J → Matrix (Y × (Y × Unit)) (Y × (Y × Unit)) ℂ)
    (hQ : ∀ k, Q k = ∑ a : K × K, (c * E a k) • (X a.1 ⊗ₖ padLetter (X a.2)ᵀ))
    (L R : J → ℂ) (b : ℂ) (hb : b ≠ 0) (hb' : Star.star b = b)
    (hL : ∀ j, ((∑ k, Q k * leftLetter (codeBlock p k j)) * leftLetter D).trace =
      b * Star.star (L j))
    (hR : ∀ j, (mateLetter D * (∑ k, Q k * mateLetter (codeBlock p k j))ᴴ).trace = b * R j)
    (m : Matrix J (J × J) ℂ) (n : Matrix Z (Z × Z) ℂ)
    (T₀ : Matrix J J ℂ) (hT : T₀ * f = g)
    (mf : m * (f ⊗ₖ f) = f * n) (mg : m * (g ⊗ₖ g) = g * n)
    (hl : ∀ j, ∑ a, ∑ a', m j (a,a') * L a * L a' = L j) :
    ∀ j, ∑ a, ∑ a', m j (a,a') * R a * R a' = R j := by
  let H (u : Z) := ∑ i, (c * t * V i u) • X i
  let A (k : J) := ∑ a : K × K, (c * E a k * (X a.2).trace) • X a.1
  let B (k : J) := ∑ a : K × K, (c * E a k * (X a.1).trace) • X a.2
  have hA : ∀ k, A k = ∑ u, fᴴ u k • H u :=
    contract_leg_sum E V f X Prod.fst (fun a => (X a.2).trace) (unitInSecond η) c t
      (by intro a i; by_cases h : a.1 = i <;> simp [unitInSecond, h, hX]) h1
  have hB : ∀ k, B k = ∑ u, gᴴ u k • H u :=
    contract_leg_sum E V g X Prod.snd (fun a => (X a.1).trace) (unitInFirst η) c t
      (by intro a i; by_cases h : a.2 = i <;> simp [unitInFirst, h, hX]) h2
  have hh (j k : J) :
      (leftLetter D * Q k * leftLetter (codeBlock p k j)).trace =
        (D * A k * codeBlock p k j).trace ∧
      (mateLetter D * Q k * mateLetter (codeBlock p k j)).trace =
        (D * B k * codeBlock p k j).trace := by
    rw [hQ]
    exact joint_sum_unit D (codeBlock p k j) (fun a : K × K => X a.1) (fun a => X a.2)
      (fun a => c * E a k) (fun a => hc a.2)
  refine joint_right_of_left p r f g nf ng D H A B hA hB L R b hb ?_ ?_
    m n T₀ hT mf mg hl
  · intro j
    rw [← hL, Matrix.trace_mul_comm, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, (hh j k).1]
  · intro j
    have e := congrArg Star.star (hR j)
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mateLetter_hermitian D hD, Matrix.trace_mul_comm, star_mul', hb'] at e
    rw [← e, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, (hh j k).2]

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
