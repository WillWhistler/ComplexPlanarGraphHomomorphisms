module

public import SymPlGH.Paper.Section14C8Weight

/-!
# The matrix `C₈` on two parallel edges: the channel of the weight and the algebra `span{I, X, X², X³}`

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides,
exact in the Gaussian integers (matrices with a denominator are written cleared of it, `8V_y = Vw y` and
`4E_g = Fg g`).

* `xNext`, `xNext_cycles`, `xNext_rule`: the permutation `X` of the colours that adds `1` to `x₀ + 2x₂` modulo `4`
  if `x₁ = 0`, subtracts `1` if `x₁ = 1`, and keeps `x₁`; its cycles are `0 → 1 → 4 → 5` and `2 → 7 → 6 → 3`;
  `Xm` is its permutation matrix and `Xm ^ 4 = 1` (`Xm_pow_four`);
* `kraus_eq`: every `V_y^* V_{y'}` lies in `span{I, X, X², X³}`, with the coefficients `krausCoeff`;
* `channel_identity`: `(1/64) Σ_{y,y'} V_y^* V_{y'} Y V_{y'}^* V_y = Σ_g E_g Y E_g` for every matrix `Y`, with
  `E_g = ¼ Σ_k i^{-gk} X^k`;
* `Fg_mul`, `Fg_sum`, `Fg_hermitian`, `Fg_trace`, `Fg_zero_parts`, `Xm_mul_Fg`: the `E_g` are orthogonal Hermitian
  idempotents of rank two with sum `I`, `X E_g = i^g E_g`, and `E₀` is the average over the parts `{x₁ = 0}`,
  `{x₁ = 1}` (so `E₀` vanishes between colours that differ in `x₁`);
* `sum_Vw_eq`: `Σ_{c} V_c = V₀ · 4E₀` over the four classes of the weight, so that `𝒥f' = 2√2 X₀` with
  `X₀ = conj(V₀) E₀ / √2`: the weight `1` sits at the base vector of its wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ExamplesC8

open Matrix SymPlGH.Paper.OrderEight SymPlGH.Paper.Examples14

/-! ## The permutation `X` -/

/-- The permutation `X` of the colours. -/
def xNext : Fin 8 → Fin 8 := ![1, 4, 7, 2, 5, 0, 3, 6]

/-- The number `x₀ + 2x₂` of a colour, in `ℤ/4`. -/
def lowHigh (x : Fin 8) : ℕ := x.val % 2 + 2 * (x.val / 4 % 2)

/-- **The rule of `X`**: it keeps `x₁`, and adds `1` to `x₀ + 2x₂` modulo `4` if `x₁ = 0`, subtracts `1` if
`x₁ = 1`. -/
theorem xNext_rule : ∀ x : Fin 8, bit1 (xNext x) = bit1 x ∧
    lowHigh (xNext x) = (if bit1 x = 0 then lowHigh x + 1 else lowHigh x + 3) % 4 := by
  decide

/-- **The cycles of `X`** are `0 → 1 → 4 → 5 → 0` and `2 → 7 → 6 → 3 → 2`. -/
theorem xNext_cycles : xNext 0 = 1 ∧ xNext 1 = 4 ∧ xNext 4 = 5 ∧ xNext 5 = 0 ∧
    xNext 2 = 7 ∧ xNext 7 = 6 ∧ xNext 6 = 3 ∧ xNext 3 = 2 := by
  decide

/-- The permutation matrix of `X`: `X e_z = e_{X z}`. -/
def Xm : Matrix (Fin 8) (Fin 8) GaussianInt := Matrix.of fun x z => if x = xNext z then 1 else 0

/-- The powers `X^k`, `k = 0, 1, 2, 3`. -/
def Xk (k : Fin 4) : Matrix (Fin 8) (Fin 8) GaussianInt := Xm ^ k.val

theorem Xm_pow_four : Xm ^ 4 = 1 := by
  decide +kernel

/-! ## The channel of the weight -/

/-- The coefficients of `64 V_c^* V_{c'}` in the basis `I, X, X², X³`, for the classes `c, c'` of the weight. -/
def krausCoeff : Fin 4 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![64, 0, 0, 0], ![0, 0, 64, 0], ![0, ⟨32, 32⟩, 0, ⟨32, -32⟩], ![0, ⟨32, -32⟩, 0, ⟨32, 32⟩]],
    ![![0, 0, 64, 0], ![64, 0, 0, 0], ![0, ⟨32, -32⟩, 0, ⟨32, 32⟩], ![0, ⟨32, 32⟩, 0, ⟨32, -32⟩]],
    ![![0, ⟨32, 32⟩, 0, ⟨32, -32⟩], ![0, ⟨32, -32⟩, 0, ⟨32, 32⟩], ![64, 0, 0, 0], ![0, 0, 64, 0]],
    ![![0, ⟨32, -32⟩, 0, ⟨32, 32⟩], ![0, ⟨32, 32⟩, 0, ⟨32, -32⟩], ![0, 0, 64, 0], ![64, 0, 0, 0]]]

theorem kraus_eq_lit : ∀ c c' : Fin 4, (Wlit c)ᴴ * Wlit c' = ∑ k : Fin 4, krausCoeff c c' k • Xk k := by
  decide +kernel

/-- **Every `V_y^* V_{y'}` lies in `span{I, X, X², X³}`**: `64 V_y^* V_{y'} = Σ_k u_k X^k`. -/
theorem kraus_eq (y y' : Fin 8) :
    (Vw y)ᴴ * Vw y' = ∑ k : Fin 4, krausCoeff (sqClass y) (sqClass y') k • Xk k := by
  rw [Vw_eq, Vw_eq]
  exact kraus_eq_lit _ _

/-- The phases `i^{-gk}`. -/
def omegaG (g k : Fin 4) : GaussianInt := ipZ (-((g.val * k.val : ℕ) : ZMod 4))

/-- `4E_g = Σ_k i^{-gk} X^k`. -/
def Fg (g : Fin 4) : Matrix (Fin 8) (Fin 8) GaussianInt := ∑ k : Fin 4, omegaG g k • Xk k

/-- A product `A Y Bᴴ` of two combinations is the combination of the products of their terms. -/
theorem combination_sandwich {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] (f : ι → GaussianInt)
    (A : ι → Matrix n n GaussianInt) (Y : Matrix n n GaussianInt) :
    (∑ a, f a • A a) * Y * (∑ b, f b • A b)ᴴ = ∑ a, ∑ b, (f a * star (f b)) • (A a * Y * (A b)ᴴ) := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem kraus_gram : ∀ a b : Fin 4,
    ∑ y : Fin 8, ∑ y' : Fin 8, krausCoeff (sqClass y) (sqClass y') a * star (krausCoeff (sqClass y) (sqClass y') b) =
      if a = b then 65536 else 0 := by
  decide +kernel

theorem omega_gram : ∀ a b : Fin 4, ∑ g : Fin 4, omegaG g a * star (omegaG g b) = if a = b then 4 else 0 := by
  decide +kernel

theorem Fg_hermitian_all : ∀ g : Fin 4, (Fg g)ᴴ = Fg g := by
  decide +kernel

/-- **The `E_g` are Hermitian.** -/
theorem Fg_hermitian (g : Fin 4) : (Fg g)ᴴ = Fg g := Fg_hermitian_all g

/-- A double sum of `[a = b] c • M a b` is `c` times the diagonal sum. -/
theorem sum_ite_diag {M : Type} [AddCommMonoid M] [Module GaussianInt M] (c : GaussianInt) (m : Fin 4 → Fin 4 → M) :
    ∑ a : Fin 4, ∑ b : Fin 4, (if a = b then c else 0) • m a b = c • ∑ a, m a a := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Four sums in the order `a, b, c, d` are the four sums in the order `c, d, a, b`. -/
theorem sum_four_comm {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The composite of the channel of the weight and its adjoint is the twirl over `X`**: for every matrix `Y`,
`Σ_{y,y'} (V_y^* V_{y'}) Y (V_y^* V_{y'})^* = 2^{10} Σ_k X^k Y X^{-k}`, written with `V_y = (Vw y)/8`. -/
theorem channel_twirl (Y : Matrix (Fin 8) (Fin 8) GaussianInt) :
    ∑ y : Fin 8, ∑ y' : Fin 8, ((Vw y)ᴴ * Vw y') * Y * ((Vw y)ᴴ * Vw y')ᴴ =
      (65536 : GaussianInt) • ∑ a : Fin 4, Xk a * Y * (Xk a)ᴴ := by
  simp only [kraus_eq, combination_sandwich]
  rw [sum_four_comm, show (65536 : GaussianInt) • ∑ a : Fin 4, Xk a * Y * (Xk a)ᴴ =
    ∑ a : Fin 4, ∑ b : Fin 4, (if a = b then (65536 : GaussianInt) else 0) • (Xk a * Y * (Xk b)ᴴ) from
      (sum_ite_diag _ fun a b => Xk a * Y * (Xk b)ᴴ).symm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← kraus_gram a b, Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_smul]

/-- **The channel identity of the weight** (Section 14, "The algebras of the sides"): for every matrix `Y`,
`(1/64) Σ_{y,y'} V_y^* V_{y'} Y V_{y'}^* V_y = Σ_g E_g Y E_g`, written with `V_y = (Vw y)/8`, `E_g = (Fg g)/4` and
cleared of denominators. The left side is `Φ^*Φ` for the channel `Φ(Y) = ⅛ Σ_y V_y Y V_y^*` of the weight. Both
sides are `65536 Σ_k X^k Y X^{-k}`. -/
theorem channel_identity (Y : Matrix (Fin 8) (Fin 8) GaussianInt) :
    ∑ y : Fin 8, ∑ y' : Fin 8, ((Vw y)ᴴ * Vw y') * Y * ((Vw y)ᴴ * Vw y')ᴴ =
      (16384 : GaussianInt) • ∑ g : Fin 4, Fg g * Y * Fg g := by
  have lhs : ∑ y : Fin 8, ∑ y' : Fin 8, ((Vw y)ᴴ * Vw y') * Y * ((Vw y)ᴴ * Vw y')ᴴ =
      (65536 : GaussianInt) • ∑ a : Fin 4, Xk a * Y * (Xk a)ᴴ := by
    simp only [kraus_eq, combination_sandwich]
    rw [sum_four_comm, show (65536 : GaussianInt) • ∑ a : Fin 4, Xk a * Y * (Xk a)ᴴ =
      ∑ a : Fin 4, ∑ b : Fin 4, (if a = b then (65536 : GaussianInt) else 0) • (Xk a * Y * (Xk b)ᴴ) from
        (sum_ite_diag _ fun a b => Xk a * Y * (Xk b)ᴴ).symm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← kraus_gram a b, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_smul]
  have rhs : ∑ g : Fin 4, Fg g * Y * Fg g = (4 : GaussianInt) • ∑ a : Fin 4, Xk a * Y * (Xk a)ᴴ := by
    have e : ∀ g, Fg g * Y * Fg g = Fg g * Y * (Fg g)ᴴ := fun g => by rw [Fg_hermitian]
    simp only [e]
    simp only [Fg, combination_sandwich]
    rw [Finset.sum_comm, show (4 : GaussianInt) • ∑ a : Fin 4, Xk a * Y * (Xk a)ᴴ =
      ∑ a : Fin 4, ∑ b : Fin 4, (if a = b then (4 : GaussianInt) else 0) • (Xk a * Y * (Xk b)ᴴ) from
        (sum_ite_diag _ fun a b => Xk a * Y * (Xk b)ᴴ).symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← omega_gram a b, Finset.sum_smul]
  rw [lhs, rhs, smul_smul]
  norm_num

/-! ## The minimal projections -/

/-- **The `E_g` are orthogonal idempotents**: `(4E_g)(4E_h) = [g = h] 4 (4E_g)`. -/
theorem Fg_mul : ∀ g h : Fin 4, Fg g * Fg h = if g = h then (4 : GaussianInt) • Fg g else 0 := by
  decide +kernel

/-- **The `E_g` sum to the identity**: `Σ_g 4E_g = 4`. -/
theorem Fg_sum : ∑ g : Fin 4, Fg g = (4 : GaussianInt) • 1 := by
  decide +kernel

/-- **The `E_g` have rank two**: the trace of `4E_g` is `8`. -/
theorem Fg_trace : ∀ g : Fin 4, (Fg g).trace = 8 := by
  decide +kernel

/-- **`X E_g = i^g E_g`**: `E_g` is the projection onto the eigenvectors of `X` of the eigenvalue `i^g`. -/
theorem Xm_mul_Fg : ∀ g : Fin 4, Xm * Fg g = ipZ (g.val : ZMod 4) • Fg g := by
  decide +kernel

/-- **The parts of `E₀`**: `4E₀` is the indicator of two colours in the same part `{x₁ = 0}` or `{x₁ = 1}`; in
particular `E₀` vanishes between colours that differ in `x₁`. -/
theorem Fg_zero_parts : Fg 0 = Matrix.of fun x z => if bit1 x = bit1 z then 1 else 0 := by
  decide +kernel

/-! ## The weight at its base vector -/

theorem sum_Wlit : ∑ c : Fin 4, Wlit c = Wlit 0 * Fg 0 := by
  decide +kernel

/-- **The weight `1` sits at the base vector of its wire**: `Σ_c V_c = V₀ (4E₀)` over the four classes `c` of the
weight; with `X₀ = conj(V₀) E₀ / √2` this is `𝒥f' = 2√2 X₀`. -/
theorem sum_Vw : ∑ c : Fin 4, Vw (Fin.castLE (by norm_num) c) = Vw 0 * Fg 0 := by
  simp only [Vw_eq]
  rw [show sqClass 0 = (0 : Fin 4) from rfl, ← sum_Wlit]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  revert c
  decide

end SymPlGH.Paper.ExamplesC8
