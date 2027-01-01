module

public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Evaluation.Odd.Record.LiftedTerm

/-!
# Terms of the record are left-linear

Lemma 13.25 (juxtaposition, the outer coring and bimodule maps), Lemma 13.27
(`π_g = m(I ⊗ α_g)`, the bimodule maps `π_g`, `π_g^*`), Lemma 15.24
(`F(z) = ζ_α(v^* u)` with `u, v` bimodule maps).

A map `M : E F(Y) → F(V)` in the coordinates of the reference tree (rows `(i, v)`, columns
`((a, b), y)`) is *left-linear* when it commutes with left multiplication on the first factor of
`E = R ⊗ R` and on the output (`LeftLinear`). A left-linear map is the extension of its value at
the unit: `M = leftExtend (atUnit M)` (`eq_leftExtend_atUnit`). Completions, the two node rules
and the resolutions `Π_g = π_g^* π_g` preserve left-linearity, so every term of the record is
left-linear (`term_leftLinear`). Consequently the composite of two terms is the extension of the
product of their values at the unit (`compNode_eq_leftExtend_mul`), which is the form
`ζ_α(v^* u)` of Lemma 15.24.

* `mul_leftMul`: `m (L_x ⊗ I) = L_x m` (associativity).
* `comul_leftMul`: `m^* L_x = (L_x ⊗ I) m^*` (the Frobenius law).
* `pi_eq`, `adj_pi`: `π_g = m (I ⊗ α_g)` and `π_g^* = (I ⊗ α_g^*) m^*`.
* `resolution_leftMul`: `Π_g (L_x ⊗ I) = (L_x ⊗ I) Π_g`.
* `conjResolution`, `conjResolution_one`, `conjResolution_leftE`: the resolution read through a matrix `B` on the
  second factor, `(1 ⊗ B)^* Π_g (1 ⊗ B)` (at a node of twist `t` of the lifted record, `B = A_t`: Section 14
  and the twisted resolution of the labelled frame); it commutes with left multiplication on the first factor.
* `liftTerm_leftLinear`, `compNode_liftTerm_eq`: every term with lifts (`Expr.liftTerm`) with these resolutions is
  left-linear, and a composite of two of them is the extension of the product of their values at the unit;
  `term_eq_liftTerm`: the term of the record is the term with lifts at the trivial lifts, so `term_leftLinear` and
  `compNode_term_eq` are their cases.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- Left multiplication by `x` on the first factor of `E = R ⊗ R`. -/
def leftE (x : R.Reg → L.K) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K :=
  R.leftMul x ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)

/-- Entries of `M (N ⊗ I)`. -/
theorem mul_kron_one_apply {P Q Q' Z : Type} [Fintype Q] [Fintype Q'] [Fintype Z] [DecidableEq Z]
    (M : Matrix P (Q × Z) L.K) (N : Matrix Q Q' L.K) (p : P) (q : Q') (z : Z) :
    (M * (N ⊗ₖ (1 : Matrix Z Z L.K))) p (q, z) = ∑ q', M p (q', z) * N q' q := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entries of `(N ⊗ I) M`. -/
theorem kron_one_mul_apply {P P' Q Z : Type} [Fintype P'] [Fintype Z] [DecidableEq Z]
    (N : Matrix P P' L.K) (M : Matrix (P' × Z) Q L.K) (p : P) (z : Z) (q : Q) :
    ((N ⊗ₖ (1 : Matrix Z Z L.K)) * M) (p, z) q = ∑ p', N p p' * M (p', z) q := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The entries of left multiplication by `x` in the regular algebra. -/
theorem leftMul_apply (x : R.Reg → L.K) (i b : R.Reg) :
    R.leftMul x i b = ∑ c, R.mul i (c, b) * x c := rfl

/-- `∑_i f_i ∑_k g_{i k} = ∑_k ∑_i f_i g_{i k}`. -/
theorem sum_mul_sum_swap {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → L.K) (g : ι → κ → L.K) :
    ∑ i, f i * ∑ k, g i k = ∑ k, ∑ i, f i * g i k := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- **Associativity with a weight**: `∑_{a'} m_i(a', b) (x a)_{a'} = ∑_j (x)_{i j} m_j(a, b)`,
that is `(x a) b = x (a b)` in coordinates. -/
theorem assoc_weighted (laws : R.Laws) (w : R.Reg → L.K) (i a b : R.Reg) :
    ∑ a', R.mul i (a', b) * ∑ c, R.mul a' (c, a) * w c =
      ∑ j, (∑ c, R.mul i (c, j) * w c) * R.mul j (a, b) := by
  rw [sum_mul_sum_swap]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc ∑ a', R.mul i (a', b) * (R.mul a' (c, a) * w c)
        = (∑ t, R.mul i (t, b) * R.mul t (c, a)) * w c := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ t, R.mul i (c, t) * R.mul t (a, b)) * w c := by rw [laws.mul_assoc i c a b]
    _ = ∑ j, R.mul i (c, j) * w c * R.mul j (a, b) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`m (L_x ⊗ I) = L_x m`** (associativity). -/
theorem mul_leftMul (laws : R.Laws) (x : R.Reg → L.K) :
    R.mul * R.leftE x = R.leftMul x * R.mul := by
  ext i ⟨a, b⟩
  rw [leftE, mul_kron_one_apply, Matrix.mul_apply]
  simp only [leftMul_apply]
  exact R.assoc_weighted laws x i a b

/-- **`m^* L_x = (L_x ⊗ I) m^*`** (the Frobenius law). -/
theorem comul_leftMul (laws : R.Laws) (x : R.Reg → L.K) :
    R.comul * R.leftMul x = R.leftE x * R.comul := by
  ext ⟨i, j⟩ b
  rw [leftE, kron_one_mul_apply, Matrix.mul_apply]
  simp only [leftMul_apply]
  rw [sum_mul_sum_swap]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ t, R.comul (i, j) t * (R.mul t (a, b) * x a)
        = (∑ t, R.comul (i, j) t * R.mul t (a, b)) * x a := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ t, R.mul i (a, t) * R.comul (t, j) b) * x a := by rw [laws.frobenius i j a b]
    _ = ∑ t, R.mul i (a, t) * x a * R.comul (t, j) b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`π_g = m (I ⊗ α_g)`**. -/
theorem pi_eq (g : R.Perms) :
    R.pi g = R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g) := by
  ext i ⟨a, b⟩
  simp only [RecordDatum.pi, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The adjoint reverses products. -/
theorem adj_mul {m k p : Type} [Fintype k] (A : Matrix m k L.K) (B : Matrix k p L.K) :
    R.adj (A * B) = R.adj B * R.adj A := by
  ext i j
  simp only [adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The adjoint of `I ⊗ α`. -/
theorem adj_one_kronecker (A : Matrix R.Reg R.Reg L.K) :
    R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A) = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.adj A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, map_mul]
  by_cases h : c = a
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **`π_g^* = (I ⊗ α_g^*) m^*`**. -/
theorem adj_pi (g : R.Perms) :
    R.adj (R.pi g) = ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.adj (R.slotAction g)) * R.comul := by
  rw [R.pi_eq g, R.adj_mul, R.adj_one_kronecker]
  rfl

/-- `π_g (L_x ⊗ I) = L_x π_g`. -/
theorem pi_leftE (laws : R.Laws) (g : R.Perms) (x : R.Reg → L.K) :
    R.pi g * R.leftE x = R.leftMul x * R.pi g := by
  rw [R.pi_eq g, Matrix.mul_assoc, leftE, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, show (R.leftMul x ⊗ₖ R.slotAction g) =
      (R.leftMul x ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, ← leftE, R.mul_leftMul laws, Matrix.mul_assoc]

/-- `π_g^* L_x = (L_x ⊗ I) π_g^*`. -/
theorem adj_pi_leftMul (laws : R.Laws) (g : R.Perms) (x : R.Reg → L.K) :
    R.adj (R.pi g) * R.leftMul x = R.leftE x * R.adj (R.pi g) := by
  rw [R.adj_pi g, Matrix.mul_assoc, R.comul_leftMul laws, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    leftE, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **`Π_g (L_x ⊗ I) = (L_x ⊗ I) Π_g`**. -/
theorem resolution_leftE (laws : R.Laws) (g : R.Perms) (x : R.Reg → L.K) :
    R.resolution g * R.leftE x = R.leftE x * R.resolution g := by
  unfold resolution
  rw [Matrix.mul_assoc, R.pi_leftE laws, ← Matrix.mul_assoc, R.adj_pi_leftMul laws,
    Matrix.mul_assoc]

/-- The adjoint of the identity of `R`. -/
theorem adj_one_reg : R.adj (1 : Matrix R.Reg R.Reg L.K) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [adj]
  · simp [adj, hij]

/-- **The resolution read through `B` on the second factor** (Lemma 13.27; at a node of twist `t` of the
lifted record `B = A_t`): `(1 ⊗ B)^* Π_g (1 ⊗ B)`. -/
def conjResolution (B : Matrix R.Reg R.Reg L.K) (g : R.Perms) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K :=
  R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.resolution g * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B)

/-- Read through the identity, the resolution is `Π_g`. -/
theorem conjResolution_one (g : R.Perms) : R.conjResolution 1 g = R.resolution g := by
  have h : R.adj (1 : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [adj]
    · simp [adj, hij]
  unfold conjResolution
  rw [Matrix.one_kronecker_one, h, Matrix.one_mul, Matrix.mul_one]

/-- **`(1 ⊗ B)^* Π_g (1 ⊗ B)` commutes with left multiplication on the first factor.** -/
theorem conjResolution_leftE (laws : R.Laws) (B : Matrix R.Reg R.Reg L.K) (g : R.Perms) (x : R.Reg → L.K) :
    R.conjResolution B g * R.leftE x = R.leftE x * R.conjResolution B g := by
  have h1 : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.leftE x = R.leftE x * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
    rw [leftE, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have h2 : R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.leftE x =
      R.leftE x * R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
    rw [R.adj_one_kronecker, leftE, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  unfold conjResolution
  calc R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.resolution g * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.leftE x
      = R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * (R.resolution g * R.leftE x) *
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
        rw [Matrix.mul_assoc _ _ (R.leftE x), h1]
        simp only [Matrix.mul_assoc]
    _ = R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.leftE x * R.resolution g *
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
        rw [R.resolution_leftE laws]
        simp only [Matrix.mul_assoc]
    _ = R.leftE x * (R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.resolution g *
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B)) := by
        rw [h2]
        simp only [Matrix.mul_assoc]

/-! ## Left-linear maps -/

/-- **Left-linear maps** `E F(Y) → F(V)`: they commute with left multiplication on the first
factor of `E` and on the output. -/
def LeftLinear {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) : Prop :=
  ∀ x, M * (R.leftE x ⊗ₖ (1 : Matrix Y Y L.K)) = (R.leftMul x ⊗ₖ (1 : Matrix V V L.K)) * M

variable {R}
variable {Y V W : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

/-- The extension of a map at the unit is left-linear. -/
theorem leftLinear_leftExtend (laws : R.Laws) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.LeftLinear (leftExtend (R.regAlgebra laws) X) := by
  intro x
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  rw [mul_kron_one_apply, kron_one_mul_apply]
  have hE : ∀ q' : R.Reg × R.Reg, R.leftE x q' (a, b) =
      R.leftMul x q'.1 a * (if q'.2 = b then 1 else 0) := by
    intro q'; simp [leftE, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [hE, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [leftExtend, regAlgebra, Matrix.of_apply, leftMul_apply]
  have lhs : ∑ a', (∑ t, R.mul i (a', t) * X (t, v) (b, y)) * ∑ c, R.mul a' (c, a) * x c =
      ∑ t, X (t, v) (b, y) * ∑ a', R.mul i (a', t) * ∑ c, R.mul a' (c, a) * x c := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have rhs : ∑ j, (∑ c, R.mul i (c, j) * x c) * ∑ t, R.mul j (a, t) * X (t, v) (b, y) =
      ∑ t, X (t, v) (b, y) * ∑ j, (∑ c, R.mul i (c, j) * x c) * R.mul j (a, t) := by
    rw [sum_mul_sum_swap]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun t _ => by rw [R.assoc_weighted laws x i a t]

/-- **A left-linear map is the extension of its value at the unit.** -/
theorem eq_leftExtend_atUnit (laws : R.Laws) {M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K}
    (hM : R.LeftLinear M) : M = leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) M) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  have hsingle : ∀ p q : R.Reg, R.leftMul (Pi.single a 1) p q = R.mul p (a, q) := by
    intro p q
    simp [leftMul_apply, Pi.single_apply]
  have hu : ∑ u, R.unit u * ∑ q' : R.Reg × R.Reg, M (i, v) (q', y) * R.leftE (Pi.single a 1) q' (u, b) =
      ∑ u, R.unit u * ∑ p', R.leftMul (Pi.single a 1) i p' * M (p', v) ((u, b), y) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have h := congrFun (congrFun (hM (Pi.single a 1)) (i, v)) ((u, b), y)
    rw [mul_kron_one_apply, kron_one_mul_apply] at h
    rw [h]
  have hE : ∀ (q' : R.Reg × R.Reg) (u : R.Reg), R.leftE (Pi.single a 1) q' (u, b) =
      R.mul q'.1 (a, u) * (if q'.2 = b then 1 else 0) := by
    intro q' u; simp [leftE, Matrix.kroneckerMap_apply, Matrix.one_apply, hsingle]
  simp only [hE, hsingle, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hu
  -- left side: `∑_u 1_u ∑_{a'} M(a', b) m_{a'}(a, u) = M(a, b)` by the right unit law
  have lhs : ∑ u, R.unit u * ∑ a', M (i, v) ((a', b), y) * R.mul a' (a, u) = M (i, v) ((a, b), y) := by
    rw [sum_mul_sum_swap]
    calc ∑ a', ∑ u, R.unit u * (M (i, v) ((a', b), y) * R.mul a' (a, u))
          = ∑ a', M (i, v) ((a', b), y) * ∑ u, R.unit u * R.mul a' (a, u) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = M (i, v) ((a, b), y) := by
            simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
  rw [lhs] at hu
  rw [hu, sum_mul_sum_swap]
  simp only [leftExtend, atUnit, regAlgebra, Matrix.of_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Resolving the reference edge by a map commuting with left multiplication keeps
left-linearity. -/
theorem leftLinear_resolve {M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K}
    (hM : R.LeftLinear M) {Pi : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K}
    (hPi : ∀ x, Pi * R.leftE x = R.leftE x * Pi) : R.LeftLinear (Expr.resolve Pi M) := by
  intro x
  unfold Expr.resolve
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPi x,
    ← Matrix.one_mul (1 : Matrix Y Y L.K), Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hM x,
    Matrix.mul_assoc, Matrix.mul_one]

/-- Composing after a left-linear map gives a left-linear map. -/
theorem leftLinear_compNode (laws : R.Laws) {Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K}
    (hZ : R.LeftLinear Z) (X : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    R.LeftLinear (compNode (R.regAlgebra laws) Z X) := by
  rw [eq_leftExtend_atUnit laws hZ, compNode_leftExtend]
  exact leftLinear_leftExtend laws _

/-- Reindexing the letter coordinates keeps left-linearity. -/
theorem leftLinear_submatrix (laws : R.Laws) {Y' V' : Type} [Fintype Y'] [DecidableEq Y']
    [Fintype V'] [DecidableEq V'] {M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K}
    (hM : R.LeftLinear M) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    R.LeftLinear (M.submatrix (Equiv.prodCongr (Equiv.refl _) eV)
      (Equiv.prodCongr (Equiv.refl _) eY)) := by
  have h : M.submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY) =
      leftExtend (R.regAlgebra laws) ((atUnit (R.regAlgebra laws) M).submatrix
        (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY)) := by
    conv_lhs => rw [eq_leftExtend_atUnit laws hM]
    ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
    rfl
  rw [h]
  exact leftLinear_leftExtend laws _

/-- **Every term with lifts is left-linear** (for Theorem 15.20): with the resolution of every node read through a
matrix on the second factor, as in the lifted record (`Expr.liftTerm`). -/
theorem liftTerm_leftLinear (laws : R.Laws) {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H]
    (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.LeftLinear (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g)
        readers Θ ρ e ℓ)
  | _, _, _, .coupon _, g =>
      leftLinear_resolve (leftLinear_leftExtend laws _) (R.conjResolution_leftE laws _ g)
  | _, _, _, .id _, g =>
      leftLinear_resolve (leftLinear_leftExtend laws _) (R.conjResolution_leftE laws _ g)
  | _, _, _, .read _, ℓ =>
      leftLinear_resolve (leftLinear_leftExtend laws _) (R.conjResolution_leftE laws _ ℓ.1)
  | ρ, _, _, .comp _ g, ℓ =>
      leftLinear_resolve (leftLinear_compNode laws
        (liftTerm_leftLinear laws dim σ P mat B readers Θ ρ g ℓ.2.2) _) (R.conjResolution_leftE laws _ ℓ.1)
  | _, _, _, .tensor _ _, ℓ =>
      leftLinear_resolve (leftLinear_submatrix laws (leftLinear_leftExtend laws _) _ _)
        (R.conjResolution_leftE laws _ ℓ.1)

/-- **The term of the record is the term with lifts at the trivial lifts** (`Expr.liftTerm_const`): one lift, the
passages, resolutions and readers of the datum. -/
theorem term_eq_liftTerm (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat R.resolution R.readerCount
        R.wordReader e ℓ =
      Expr.liftTerm (R.regAlgebra laws) R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
        R.signatureMat (fun _ g => R.conjResolution 1 g) R.readerCount (fun _ => R.wordReader) () e ℓ := by
  have hPi : (fun (_ : Unit) (g : R.Perms) => R.conjResolution 1 g) = fun _ => R.resolution := by
    funext _ g
    exact R.conjResolution_one g
  rw [hPi, Expr.liftTerm_const]

/-- **Every term of the record is left-linear.** -/
theorem term_leftLinear (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.LeftLinear (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
      R.resolution R.readerCount R.wordReader e ℓ) := by
  rw [R.term_eq_liftTerm laws e ℓ]
  exact R.liftTerm_leftLinear laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) R.signatureMat
    (fun _ => 1) R.readerCount (fun _ => R.wordReader) () e ℓ

/-- **The composite of two terms with lifts is the extension of the product of their values at the unit**
(Lemma 15.24: `F(z) = ζ_α(v^* u)`), the second term being left-linear (`liftTerm_leftLinear`). -/
theorem compNode_liftTerm_eq (laws : R.Laws) {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type}
    [Group H] (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (ρ : H) {u v w : List (Fin n)} (g : Expr S v w) (ℓg : Expr.Labels R.Perms readers g)
    (f : Expr S u v) (ℓf : Expr.Labels R.Perms readers f) :
    compNode (R.regAlgebra laws)
        (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g ℓg)
        (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ f ℓf) =
      leftExtend (R.regAlgebra laws)
        (atUnit (R.regAlgebra laws)
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g ℓg) *
        atUnit (R.regAlgebra laws)
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ f ℓf)) := by
  conv_lhs => rw [eq_leftExtend_atUnit laws (R.liftTerm_leftLinear laws dim σ P mat B readers Θ ρ g ℓg)]
  rw [compNode_leftExtend]

/-- **The composite of two terms is the extension of the product of their values at the
unit** (Lemma 15.24: `F(z) = ζ_α(v^* u)`). -/
theorem compNode_term_eq (laws : R.Laws) {u v w : List (Fin R.letters)}
    (g : Expr R.signature v w) (ℓg : Expr.Labels R.Perms R.readerCount g)
    (f : Expr R.signature u v) (ℓf : Expr.Labels R.Perms R.readerCount f) :
    compNode (R.regAlgebra laws)
        (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
          R.resolution R.readerCount R.wordReader g ℓg)
        (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
          R.resolution R.readerCount R.wordReader f ℓf) =
      leftExtend (R.regAlgebra laws)
        (atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim
          (R.refPassage laws) R.signatureMat R.resolution R.readerCount R.wordReader g ℓg) *
        atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim
          (R.refPassage laws) R.signatureMat R.resolution R.readerCount R.wordReader f ℓf)) := by
  rw [R.term_eq_liftTerm laws g ℓg, R.term_eq_liftTerm laws f ℓf]
  exact R.compNode_liftTerm_eq laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) R.signatureMat
    (fun _ => 1) R.readerCount (fun _ => R.wordReader) () g ℓg f ℓf

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
