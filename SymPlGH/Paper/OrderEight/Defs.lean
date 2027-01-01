module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Paper.Example.Defs

/-!
# The matrix of order eight: definitions

Colours are the triples `x = (x₀, x₁, x₂) ∈ 𝔽₂³`, numbered `x₀ + 2 x₁ + 4 x₂`. With values in
`ℤ/4` and the bits read as the integers `0, 1`,

  `f(x) = -x₀ - x₀ x₁ + 2 x₁ x₂`,
  `β(x, y) = 2 x₀ y₀ + x₁ y₁ - x₁ y₀ - x₀ y₁ + 2 (x₂ y₁ + x₁ y₂)`,
  `C(x, y) = i ^ (f(x) + f(y) + β(x, y))`.

`C` is a symmetric complex Hadamard matrix with fourth-root-of-unity entries. Its entries lie in
the Gaussian rationals `ℚ(i)`, which carry the exact presentation used for the problem. Besides
`C` there are its twinned form `C ⊗ ε`, `ε = [[1, -1], [-1, 1]]` (sixteen colours, twins of
opposite sign), and the bipartite doubles of `C` and of `C ⊗ ε`.

The multigraph vocabulary of the proof is defined here as well: vectors of bits on the vertices,
the Laplacian over `𝔽₂`, harmonic vectors, the number of edges cut by several vectors at once,
the pairing of two harmonic vectors read off their common cut, its radical, and the two parity
statements about plane multigraphs on which the value theorem rests.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement

/-! ### The field `ℚ(i)` -/

/-- The Gaussian rationals `ℚ(i) = ℚ[ω]/(ω² + 1)`. -/
abbrev GaussianRat := QuadraticAlgebra ℚ (-1) 0

instance : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨by
    rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]⟩

instance : CharZero GaussianRat :=
  charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ GaussianRat)

instance : NumberField GaussianRat := {}

/-- The square root `i` of `-1` in `ℚ(i)`. -/
abbrev gaussI : GaussianRat := QuadraticAlgebra.omega

open QuadraticAlgebra in
theorem gaussI_sq : gaussI ^ 2 = -1 := by
  ext <;> simp [sq]

/-- A square root of `-1` in `Qbar`. -/
noncomputable def qbarI : Qbar :=
  Classical.choose (IsAlgClosed.isSquare (-1 : Qbar))

theorem qbarI_mul_self : qbarI * qbarI = -1 :=
  (Classical.choose_spec (IsAlgClosed.isSquare (-1 : Qbar))).symm

/-- The embedding of `ℚ(i)` into `Qbar` sending `i` to `qbarI`. -/
noncomputable def toQbar : GaussianRat →ₐ[ℚ] Qbar :=
  QuadraticAlgebra.lift ⟨qbarI, by simp [qbarI_mul_self]⟩

/-- The embedding of `ℚ(i)` into `ℂ` sending `i` to `Complex.I`. -/
noncomputable def toComplex : GaussianRat →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp⟩

/-- The exact presentation of `ℚ(i)`: rational coordinates in a basis, and the embedding into
`Qbar`. -/
noncomputable def gaussianField : ExactFieldPresentation where
  K := GaussianRat
  dimension := Module.finrank ℚ GaussianRat
  coordinates := (Module.finBasis ℚ GaussianRat).equivFun
  intoQbar := toQbar.toRingHom

/-! ### Bits and colours -/

/-- The integer `0` or `1` read from a bit, in `ℤ/4`. -/
def lift (a : ZMod 2) : ZMod 4 := (a.val : ZMod 4)

/-- A colour as its three bits `(x₀, x₁, x₂)`. -/
def bits : Fin 8 ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun a := ((a.val % 2 : ℕ), (a.val / 2 % 2 : ℕ), (a.val / 4 % 2 : ℕ))
  invFun x := ⟨x.1.val + 2 * x.2.1.val + 4 * x.2.2.val, by
    have h1 := x.1.isLt; have h2 := x.2.1.isLt; have h3 := x.2.2.isLt
    change x.1.val < 2 at h1; change x.2.1.val < 2 at h2; change x.2.2.val < 2 at h3
    omega⟩
  left_inv := by decide
  right_inv := by decide

/-- `f(x) = -x₀ - x₀ x₁ + 2 x₁ x₂` in `ℤ/4`. -/
def phaseF (x : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 4 :=
  -lift x.1 - lift x.1 * lift x.2.1 + 2 * lift x.2.1 * lift x.2.2

/-- `β(x, y) = 2 x₀ y₀ + x₁ y₁ - x₁ y₀ - x₀ y₁ + 2 (x₂ y₁ + x₁ y₂)` in `ℤ/4`. -/
def phaseBeta (x y : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 4 :=
  2 * lift x.1 * lift y.1 + lift x.2.1 * lift y.2.1 - lift x.2.1 * lift y.1 - lift
    x.1 * lift y.2.1 +
    2 * (lift x.2.2 * lift y.2.1 + lift x.2.1 * lift y.2.2)

/-- The exponent `f(x) + f(y) + β(x, y)` of the entry `C(x, y)`. -/
def exponent (a b : Fin 8) : ZMod 4 :=
  phaseF (bits a) + phaseF (bits b) + phaseBeta (bits a) (bits b)

/-- `i ^ k` for `k ∈ ℤ/4`. -/
def ipow (k : ZMod 4) : GaussianRat := gaussI ^ k.val

/-- **The matrix of order eight**, `C(x, y) = i ^ (f(x) + f(y) + β(x, y))`. -/
def orderEight : Matrix (Fin 8) (Fin 8) GaussianRat := fun a b => ipow (exponent a b)

/-- The twin sign matrix `ε = [[1, -1], [-1, 1]]`. -/
def twinSign : Matrix (Fin 2) (Fin 2) GaussianRat := fun s t => if s = t then 1 else -1

/-- **The twinned matrix** `C ⊗ ε` on sixteen colours: the colour `(x, s)` is numbered through
`finProdFinEquiv`, and the entry is `(-1)^(s + t) C(x, y)`. -/
def orderEightTwin : Matrix (Fin 16) (Fin 16) GaussianRat :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker orderEight twinSign)

theorem exponent_symm (a b : Fin 8) : exponent a b = exponent b a := by
  revert a b; decide

theorem orderEight_symm (a b : Fin 8) : orderEight a b = orderEight b a := by
  simp only [orderEight, exponent_symm a b]

theorem twinSign_symm (s t : Fin 2) : twinSign s t = twinSign t s := by
  simp only [twinSign, eq_comm]

theorem orderEightTwin_symm (i j : Fin 16) : orderEightTwin i j = orderEightTwin j i := by
  simp only [orderEightTwin, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  rw [orderEight_symm, twinSign_symm]

/-- The presentation of `C` over `ℚ(i)`. -/
noncomputable def orderEightPresentation : SymPlGH.GHStatement.Presentation 8 where
  field := gaussianField
  interaction := { table := orderEight, symmetric := orderEight_symm }

/-- The presentation of `C ⊗ ε` over `ℚ(i)`. -/
noncomputable def orderEightTwinPresentation : SymPlGH.GHStatement.Presentation 16 where
  field := gaussianField
  interaction := { table := orderEightTwin, symmetric := orderEightTwin_symm }

/-- The bipartite double of `C`: sixteen colours on two shores, `C` between them. -/
noncomputable def orderEightDouble : SymPlGH.GHStatement.Presentation (8 + 8) :=
  SymPlGH.Paper.bipartiteDouble gaussianField orderEight

/-- The bipartite double of `C ⊗ ε`: thirty-two colours on two shores. -/
noncomputable def orderEightTwinDouble : SymPlGH.GHStatement.Presentation (16 + 16) :=
  SymPlGH.Paper.bipartiteDouble gaussianField orderEightTwin

/-! ### Multigraphs: harmonic vectors and cuts -/

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- The number of ends of the edge occurrence `e` at `v` (two for a loop at `v`), in `𝔽₂`. -/
def ends (e : E) (v : V) : ZMod 2 :=
  (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)

/-- **The Laplacian over `𝔽₂`**: `(L y)_v = deg(v) y_v + ∑_{u ∼ v} y_u`, summed over the edge
ends at `v`; a loop contributes `y_v + y_v = 0`. -/
def laplacian (y : V → ZMod 2) : V → ZMod 2 :=
  fun v => ∑ e, ends G e v * (y (G.src e) + y (G.dst e))

/-- A vector of bits is **harmonic** when its Laplacian vanishes. -/
def IsHarmonic (y : V → ZMod 2) : Prop := laplacian G y = 0

/-- The number of edges cut by each of the vectors `w 0, …, w (k-1)`: `|δw₀ ∩ ⋯ ∩ δw_{k-1}|`,
where `δh` is the set of edges whose ends carry different bits of `h` (never a loop). -/
def cutCount {k : ℕ} (w : Fin k → V → ZMod 2) : ℕ :=
  (Finset.univ.filter fun e => ∀ j, w j (G.src e) ≠ w j (G.dst e)).card

/-- The pairing of two vectors read off their common cut: `½ |δa ∩ δb| mod 2`. On harmonic
vectors the common cut is even and this is the symmetric bilinear form `P`. -/
def cutPairing (a b : V → ZMod 2) : ZMod 2 := ((cutCount G ![a, b] / 2 : ℕ) : ZMod 2)

/-- A vector in the radical `S` of the pairing on harmonic vectors. -/
def InRadical (y : V → ZMod 2) : Prop :=
  IsHarmonic G y ∧ ∀ r, IsHarmonic G r → cutPairing G r y = 0

end Graph

/-! ### The two parities of plane multigraphs -/

/-- **First parity.** In a plane multigraph, any four harmonic vectors cut an even number of
edges in common. -/
def FourCutsEven : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
    ∀ x y₁ y₂ y₃ : V → ZMod 2, IsHarmonic G x → IsHarmonic G y₁ → IsHarmonic G y₂ →
      IsHarmonic G y₃ → Even (cutCount G ![x, y₁, y₂, y₃])

/-- **Second parity.** In a plane multigraph, any three vectors of the radical cut a number of
edges in common divisible by four. -/
def ThreeCutsDivisible : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
    ∀ y₁ y₂ y₃ : V → ZMod 2, InRadical G y₁ → InRadical G y₂ → InRadical G y₃ →
      4 ∣ cutCount G ![y₁, y₂, y₃]

/-! ### The value set -/

/-- The value set `{0} ∪ {u 2^(k/2) : u⁸ = 1, k ≥ 0}` in `ℂ`. -/
def IsEighthRootValue (z : ℂ) : Prop :=
  z = 0 ∨ ∃ (u : ℂ) (k : ℕ), u ^ 8 = 1 ∧ z = u * (Real.sqrt 2 : ℂ) ^ k

end SymPlGH.Paper.OrderEight
