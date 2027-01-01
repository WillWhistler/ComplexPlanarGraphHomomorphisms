module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryCore
public import SymPlGH.Paper.Section14C8Weight
public import SymPlGH.Paper.TensorPowerRank

/-!
# Corollary 46.8: `C₈` and `bip(H̃₁₂)` fail the property

The property of Corollary 46.8 (`coro:46.no-matchgates`) on a matrix `M`: `M` has no
nonzero eigenvalue, or the number of its nonzero eigenvalues is a power of two and their multiset is
invariant under `λ ↦ κ/λ` for some `κ ≠ 0`.

* `C₈` (`ExamplesC8.c8`, here over `ℂ` as `c8Complex`): `C₈⁸ = 4096` and
  `tr C₈ = 4 + 4i`, `tr C₈² = 32`, `tr C₈⁶ = 2048`, `tr C₈⁷ = 2048 − 2048i`. Every nonzero
  eigenvalue satisfies `λ⁸ = 4096`, so `1/λ = λ⁷/4096`; invariance under `λ ↦ κ/λ` gives
  `tr C₈ = κ tr C₈⁷ / 4096` and `tr C₈² = κ² tr C₈⁶ / 4096`, that is `κ = 8i` and `κ² = 64`
  (`not_property_c8Complex`). The eight eigenvalues are `√8 ω^e`, `e ∈ {0,0,4,4,1,1,3,7}`,
  `ω = e^{iπ/4}`; only the traces are used.
* `bip(H̃₁₂)` (`TensorPowerRank.paleyTwinnedDouble`, of order 48): `M⁴ = 48 M²` and
  `tr M² = 1152`, so every nonzero eigenvalue has `λ² = 48` and there are `24` of them
  (`card_nonzeroSpectrum_paleyTwinnedDouble`), not a power of two
  (`not_property_paleyTwinnedDouble`). The same holds for `M²` (the even cycles alone,
  `not_property_paleyTwinnedDouble_sq`).
* The sided reading: `H̃₁₂` (`paleyTwinned`, the block of `bip(H̃₁₂)` from the side `false` to the
  side `true`, `paleyTwinnedDouble_false_true`) and `N = H̃₁₂ H̃₁₂ᵀ`: `N² = 48 N`, `tr N = 576`,
  twelve nonzero eigenvalues (`card_nonzeroSpectrum_paleyTwinned_mul_transpose`), not a power of two
  (`not_property_paleyTwinned_mul_transpose`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Complex

/-! ## Eigenvalues and polynomial relations -/

variable {n : Type} [Fintype n] [DecidableEq n]

theorem pow_mulVec_of_mulVec_eq (A : Matrix n n ℂ) {x : ℂ} {v : n → ℂ} (hv : A *ᵥ v = x • v)
    (k : ℕ) : (A ^ k) *ᵥ v = x ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]

/-- A nonzero eigenvalue of `A` satisfies every relation `A^j = a A^i`. -/
theorem pow_eq_of_mem_nonzeroSpectrum {A : Matrix n n ℂ} {x : ℂ} (hx : x ∈ nonzeroSpectrum A)
    {i j : ℕ} {a : ℂ} (h : A ^ j = a • A ^ i) : x ^ j = a * x ^ i := by
  obtain ⟨v, hv0, hv⟩ := (SymPlGH.FiniteType.mem_roots_charpoly_iff A x).mp
    (Multiset.mem_filter.mp hx).1
  have e := congrArg (fun B => B *ᵥ v) h
  simp only [Matrix.smul_mulVec, pow_mulVec_of_mulVec_eq A hv, smul_smul] at e
  by_contra hne
  exact hv0 (smul_right_injective _ (sub_ne_zero.mpr hne) (by
    simp only [sub_smul, e, sub_self, smul_zero]))

/-- If `A² = a A` with `a ≠ 0`, every nonzero eigenvalue is `a`, and `a` times their number is
`tr A`. -/
theorem card_nonzeroSpectrum_of_sq_eq (A : Matrix n n ℂ) {a : ℂ}
    (h : A ^ 2 = a • A ^ 1) : a * (Multiset.card (nonzeroSpectrum A) : ℂ) = A.trace := by
  have e := trace_pow_eq_sum_nonzeroSpectrum A (k := 1) one_ne_zero
  rw [pow_one] at e
  rw [e, Multiset.map_congr rfl (g := fun _ => a)]
  · simp [mul_comm]
  · intro x hx
    have h2 := pow_eq_of_mem_nonzeroSpectrum hx h
    have hx0 := mem_nonzeroSpectrum_ne_zero A hx
    have : x * (x - a) = 0 := by linear_combination h2
    simpa [sub_eq_zero] using (mul_eq_zero.mp this).resolve_left hx0

theorem not_powerOfTwo_twentyFour (m : ℕ) : 2 ^ m ≠ 24 := by
  intro h
  rcases m with _ | _ | _ | _ | _ | m
  all_goals norm_num at h
  have : 2 ^ (m + 5) = 32 * 2 ^ m := by ring
  have h1 := Nat.one_le_two_pow (n := m)
  omega

theorem not_powerOfTwo_twelve (m : ℕ) : 2 ^ m ≠ 12 := by
  intro h
  rcases m with _ | _ | _ | _ | m
  all_goals norm_num at h
  have : 2 ^ (m + 4) = 16 * 2 ^ m := by ring
  have h1 := Nat.one_le_two_pow (n := m)
  omega

/-! ## `C₈` -/

section C8

open SymPlGH.Paper.ExamplesC8

/-- `C₈` read over the Gaussian integers. -/
def c8Mat : Matrix (Fin 8) (Fin 8) GaussianInt := Matrix.of c8

/-- `C₈` over `ℂ`: `C₈(x, x') = i^{f(x)+f(x')+β(x,x')}`. -/
def c8Complex : Matrix (Fin 8) (Fin 8) ℂ := c8Mat.map GaussianInt.toComplex

theorem c8Complex_apply (x y : Fin 8) : c8Complex x y = (c8 x y : ℂ) := rfl

/-- `C₈²`. -/
def c8Sq : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, -4⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨-4, 0⟩;
    ⟨-4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, -4⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩]

/-- `C₈⁴`. -/
def c8Fourth : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-64, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-64, 0⟩;
    ⟨-64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨-64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨-64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

theorem c8Mat_mul_self : c8Mat * c8Mat = c8Sq := by decide +kernel

theorem c8Sq_mul_self : c8Sq * c8Sq = c8Fourth := by decide +kernel

theorem c8Fourth_mul_self : c8Fourth * c8Fourth = Matrix.diagonal fun _ => 4096 := by
  decide +kernel

theorem trace_c8Mat : c8Mat.trace = ⟨4, 4⟩ := by decide +kernel

theorem trace_c8Sq : c8Sq.trace = 32 := by decide +kernel

theorem trace_c8Fourth_mul_c8Sq : (c8Fourth * c8Sq).trace = 2048 := by decide +kernel

theorem trace_c8Fourth_mul_c8Sq_mul_c8Mat :
    (c8Fourth * c8Sq * c8Mat).trace = ⟨2048, -2048⟩ := by decide +kernel

theorem c8Mat_pow_two : c8Mat ^ 2 = c8Sq := by rw [sq, c8Mat_mul_self]

theorem c8Mat_pow_four : c8Mat ^ 4 = c8Fourth := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, c8Mat_pow_two, sq, c8Sq_mul_self]

theorem c8Mat_pow_six : c8Mat ^ 6 = c8Fourth * c8Sq := by
  rw [show 6 = 4 + 2 from rfl, pow_add, c8Mat_pow_four, c8Mat_pow_two]

theorem c8Mat_pow_seven : c8Mat ^ 7 = c8Fourth * c8Sq * c8Mat := by
  rw [pow_succ, c8Mat_pow_six]

theorem c8Mat_pow_eight : c8Mat ^ 8 = Matrix.diagonal fun _ => 4096 := by
  calc c8Mat ^ 8 = c8Mat ^ 4 * c8Mat ^ 4 := by rw [← pow_add]
    _ = _ := by rw [c8Mat_pow_four, c8Fourth_mul_self]

theorem c8Complex_pow (k : ℕ) : c8Complex ^ k = (c8Mat ^ k).map GaussianInt.toComplex := by
  exact (map_pow (GaussianInt.toComplex.mapMatrix (m := Fin 8)) c8Mat k).symm

theorem trace_map_toComplex (A : Matrix (Fin 8) (Fin 8) GaussianInt) :
    (A.map GaussianInt.toComplex).trace = GaussianInt.toComplex A.trace := by
  simp [Matrix.trace, map_sum]

theorem trace_c8Complex_pow (k : ℕ) :
    (c8Complex ^ k).trace = GaussianInt.toComplex (c8Mat ^ k).trace := by
  rw [c8Complex_pow, trace_map_toComplex]

theorem c8Complex_pow_eight : c8Complex ^ 8 = (4096 : ℂ) • c8Complex ^ 0 := by
  rw [c8Complex_pow, c8Mat_pow_eight, pow_zero]
  ext i j
  by_cases h : i = j
  · simp [h]
    exact map_ofNat _ 4096
  · simp [h]

theorem trace_c8Complex_pow_one : (c8Complex ^ 1).trace = 4 + 4 * I := by
  rw [trace_c8Complex_pow, pow_one, trace_c8Mat, GaussianInt.toComplex_def']
  push_cast
  ring

theorem trace_c8Complex_pow_two : (c8Complex ^ 2).trace = 32 := by
  rw [trace_c8Complex_pow, c8Mat_pow_two, trace_c8Sq]
  exact map_ofNat _ 32

theorem trace_c8Complex_pow_six : (c8Complex ^ 6).trace = 2048 := by
  rw [trace_c8Complex_pow, c8Mat_pow_six, trace_c8Fourth_mul_c8Sq]
  exact map_ofNat _ 2048

theorem trace_c8Complex_pow_seven : (c8Complex ^ 7).trace = 2048 - 2048 * I := by
  rw [trace_c8Complex_pow, c8Mat_pow_seven, trace_c8Fourth_mul_c8Sq_mul_c8Mat,
    GaussianInt.toComplex_def']
  push_cast
  ring

/-- **`C₈` fails the property of Corollary 46.8**: it has nonzero eigenvalues, and
their multiset is invariant under `λ ↦ κ/λ` for no `κ ≠ 0` (whatever their number). -/
theorem not_reciprocal_c8Complex :
    ¬ ∃ κ : ℂ, κ ≠ 0 ∧ (nonzeroSpectrum c8Complex).map (fun x => κ / x) =
      nonzeroSpectrum c8Complex := by
  rintro ⟨κ, _, hκ⟩
  set s := nonzeroSpectrum c8Complex with hs
  have h8 : ∀ x ∈ s, x ^ 8 = 4096 := fun x hx => by
    simpa using pow_eq_of_mem_nonzeroSpectrum hx c8Complex_pow_eight
  have hsum : ∀ k, k ≠ 0 → (s.map (· ^ k)).sum = (c8Complex ^ k).trace := fun k hk =>
    (trace_pow_eq_sum_nonzeroSpectrum c8Complex hk).symm
  -- first power
  have e1 : (s.map (· ^ 1)).sum = κ / 4096 * (s.map (· ^ 7)).sum := by
    conv_lhs => rw [← hκ]
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
    have hx0 : x ≠ 0 := mem_nonzeroSpectrum_ne_zero _ hx
    have := h8 x hx
    simp only [Function.comp_apply, pow_one]
    rw [div_eq_iff hx0]
    linear_combination (-κ / 4096) * this
  have e2 : (s.map (· ^ 2)).sum = κ ^ 2 / 4096 * (s.map (· ^ 6)).sum := by
    conv_lhs => rw [← hκ]
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
    have hx0 : x ≠ 0 := mem_nonzeroSpectrum_ne_zero _ hx
    have := h8 x hx
    simp only [Function.comp_apply]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hx0)]
    linear_combination (-κ ^ 2 / 4096) * this
  rw [hsum 1 one_ne_zero, hsum 7 (by norm_num), trace_c8Complex_pow_one,
    trace_c8Complex_pow_seven] at e1
  rw [hsum 2 two_ne_zero, hsum 6 (by norm_num), trace_c8Complex_pow_two,
    trace_c8Complex_pow_six] at e2
  have hk1 : κ * (2048 - 2048 * I) = 4096 * (4 + 4 * I) := by linear_combination (-4096) * e1
  have hk : κ = 8 * I := by linear_combination (1 + I) / 4096 * hk1 + (κ / 2 + 4) * I_sq
  have hk2 : κ ^ 2 * 2048 = 32 * 4096 := by linear_combination (-4096) * e2
  rw [hk] at hk2
  have h0 : (262144 : ℂ) = 0 := by linear_combination (-1) * hk2 + 131072 * I_sq
  norm_num at h0

theorem nonzeroSpectrum_c8Complex_ne_zero : nonzeroSpectrum c8Complex ≠ 0 := by
  intro h
  have e := trace_pow_eq_sum_nonzeroSpectrum c8Complex (k := 1) one_ne_zero
  rw [trace_c8Complex_pow_one, h] at e
  have := congrArg Complex.re e
  norm_num at this

/-- **`C₈` fails the property of Corollary 46.8.** -/
theorem not_property_c8Complex :
    ¬ (nonzeroSpectrum c8Complex = 0 ∨ PowerOfTwoReciprocal (nonzeroSpectrum c8Complex)) := by
  rintro (h | ⟨_, h⟩)
  · exact nonzeroSpectrum_c8Complex_ne_zero h
  · exact not_reciprocal_c8Complex h

end C8

/-! ## `bip(H̃₁₂)` and the sided reading -/

section Paley

open SymPlGH.Paper.TensorPowerRank (paleyTwinnedDouble)
open SymPlGH.Paper.Example (Colour)

/-- If `TᵀT = 2` and `G Gᵀ = q`, then `K = (T G Tᵀ)(T G Tᵀ)ᵀ` is `2q T Tᵀ`, `K² = 4q K` and
`tr K = 4q |Y|`. -/
theorem sandwich_facts {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (T : Matrix X Y ℂ) (G : Matrix Y Y ℂ) (q : ℂ) (hT : Tᵀ * T = (2 : ℂ) • 1)
    (hG : G * Gᵀ = q • 1) :
    (T * G * Tᵀ) * (T * G * Tᵀ)ᵀ = (2 * q) • (T * Tᵀ) ∧
      ((T * G * Tᵀ) * (T * G * Tᵀ)ᵀ) ^ 2 = (4 * q) • ((T * G * Tᵀ) * (T * G * Tᵀ)ᵀ) ^ 1 ∧
      ((T * G * Tᵀ) * (T * G * Tᵀ)ᵀ).trace = 4 * q * Fintype.card Y := by
  have hK : (T * G * Tᵀ) * (T * G * Tᵀ)ᵀ = (2 * q) • (T * Tᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc T * G * Tᵀ * (T * (Gᵀ * Tᵀ)) = T * (G * (Tᵀ * T) * Gᵀ) * Tᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (2 * q) • (T * Tᵀ) := by
          rw [hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hG, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
  refine ⟨hK, ?_, ?_⟩
  · rw [hK, pow_one, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    calc ((2 * q) * (2 * q)) • (T * Tᵀ * (T * Tᵀ)) = ((2 * q) * (2 * q)) • (T * (Tᵀ * T) * Tᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (4 * q) • ((2 * q) • (T * Tᵀ)) := by
          rw [hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          simp only [smul_smul]
          congr 1
          ring
  · rw [hK, Matrix.trace_smul, Matrix.trace_mul_comm, hT, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, smul_eq_mul]
    ring

theorem map_intCast_mul {X Y Z : Type} [Fintype Y] (A : Matrix X Y ℤ) (B : Matrix Y Z ℤ) :
    A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map (Int.cast : ℤ → ℂ) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.map_apply]
  push_cast
  rfl

theorem map_intCast_diagonal {Y : Type} [Fintype Y] [DecidableEq Y] (d : ℤ) :
    (Matrix.diagonal fun _ : Y => d).map (Int.cast : ℤ → ℂ) = (d : ℂ) • (1 : Matrix Y Y ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The twin signs of `bip(H̃₁₂)` over `ℤ`. -/
def twinSignZ : Matrix (Colour 12) (Bool × Fin 12) ℤ :=
  Matrix.of fun x z => if (x.1, x.2.1) = z then (-1) ^ x.2.2.toNat else 0

theorem twinSign_eq_map : TensorPowerRank.twinSign 12 = twinSignZ.map (Int.cast : ℤ → ℂ) := by
  ext x z
  simp only [TensorPowerRank.twinSign, twinSignZ, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> push_cast <;> rfl

theorem twinSignZ_transpose_mul_self :
    twinSignZᵀ * twinSignZ = Matrix.diagonal fun _ => 2 := by decide +kernel

theorem twinSign_transpose_mul_self :
    (TensorPowerRank.twinSign 12)ᵀ * TensorPowerRank.twinSign 12 =
      (2 : ℂ) • (1 : Matrix (Bool × Fin 12) (Bool × Fin 12) ℂ) := by
  rw [twinSign_eq_map, ← Matrix.transpose_map, map_intCast_mul, twinSignZ_transpose_mul_self,
    map_intCast_diagonal]
  norm_num

theorem bipartiteDouble_transpose (H : Matrix (Fin 12) (Fin 12) ℤ) :
    (TensorPowerRank.bipartiteDouble H)ᵀ = TensorPowerRank.bipartiteDouble H := by
  ext ⟨s, a⟩ ⟨t, b⟩
  cases s <;> cases t <;> simp [TensorPowerRank.bipartiteDouble]

theorem paleyTwinnedDouble_eq :
    paleyTwinnedDouble = TensorPowerRank.twinSign 12 *
      TensorPowerRank.bipartiteDouble RealHadamard.paley * (TensorPowerRank.twinSign 12)ᵀ :=
  TensorPowerRank.twinnedDouble_eq _

theorem paleyTwinnedDouble_transpose : paleyTwinnedDoubleᵀ = paleyTwinnedDouble := by
  rw [paleyTwinnedDouble_eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, bipartiteDouble_transpose, Matrix.mul_assoc]

theorem paleyTwinnedDouble_facts :
    paleyTwinnedDouble * paleyTwinnedDouble =
        ((2 : ℂ) * 12) • (TensorPowerRank.twinSign 12 * (TensorPowerRank.twinSign 12)ᵀ) ∧
      (paleyTwinnedDouble * paleyTwinnedDouble) ^ 2 =
        (4 * 12 : ℂ) • (paleyTwinnedDouble * paleyTwinnedDouble) ^ 1 ∧
      (paleyTwinnedDouble * paleyTwinnedDouble).trace = 4 * 12 * 24 := by
  have hG : TensorPowerRank.bipartiteDouble RealHadamard.paley *
      (TensorPowerRank.bipartiteDouble RealHadamard.paley)ᵀ = (12 : ℂ) • 1 := by
    simpa using TensorPowerRank.bipartiteDouble_mul_transpose RealHadamard.paley_isRealHadamard
  have := sandwich_facts (TensorPowerRank.twinSign 12)
    (TensorPowerRank.bipartiteDouble RealHadamard.paley) 12 twinSign_transpose_mul_self hG
  rw [← paleyTwinnedDouble_eq, paleyTwinnedDouble_transpose] at this
  refine ⟨this.1, this.2.1, ?_⟩
  rw [this.2.2]
  simp [Fintype.card_prod, Fintype.card_bool]

/-- `bip(H̃₁₂)`, the even cycles alone: `M²` has `24` nonzero eigenvalues. -/
theorem card_nonzeroSpectrum_paleyTwinnedDouble_sq :
    Multiset.card (nonzeroSpectrum (paleyTwinnedDouble ^ 2)) = 24 := by
  obtain ⟨_, h2, htr⟩ := paleyTwinnedDouble_facts
  have := card_nonzeroSpectrum_of_sq_eq (paleyTwinnedDouble * paleyTwinnedDouble)
    (a := 4 * 12) h2
  rw [htr, ← sq] at this
  have h' : (Multiset.card (nonzeroSpectrum (paleyTwinnedDouble ^ 2)) : ℂ) = 24 := by
    linear_combination this / 48
  exact_mod_cast h'

/-- `bip(H̃₁₂)` has `24` nonzero eigenvalues (all `±√48`). -/
theorem card_nonzeroSpectrum_paleyTwinnedDouble :
    Multiset.card (nonzeroSpectrum paleyTwinnedDouble) = 24 := by
  obtain ⟨_, h2, htr⟩ := paleyTwinnedDouble_facts
  have h4 : paleyTwinnedDouble ^ 4 = (48 : ℂ) • paleyTwinnedDouble ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq paleyTwinnedDouble, h2, pow_one]
    norm_num
  have e := trace_pow_eq_sum_nonzeroSpectrum paleyTwinnedDouble (k := 2) two_ne_zero
  rw [sq, htr, Multiset.map_congr rfl (g := fun _ => (48 : ℂ))] at e
  · simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at e
    have h' : (Multiset.card (nonzeroSpectrum paleyTwinnedDouble) : ℂ) = 24 := by
      linear_combination -e / 48
    exact_mod_cast h'
  · intro x hx
    have h := pow_eq_of_mem_nonzeroSpectrum hx h4
    have hx0 := mem_nonzeroSpectrum_ne_zero _ hx
    have : x ^ 2 * (x ^ 2 - 48) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx0))

/-- **`bip(H̃₁₂)` fails the property of Corollary 46.8**: 24 nonzero eigenvalues. -/
theorem not_property_paleyTwinnedDouble :
    ¬ (nonzeroSpectrum paleyTwinnedDouble = 0 ∨
      PowerOfTwoReciprocal (nonzeroSpectrum paleyTwinnedDouble)) := by
  rintro (h | ⟨⟨m, hm⟩, _⟩)
  · have := card_nonzeroSpectrum_paleyTwinnedDouble
    rw [h] at this
    simp at this
  · rw [card_nonzeroSpectrum_paleyTwinnedDouble] at hm
    exact not_powerOfTwo_twentyFour m hm.symm

/-- **`bip(H̃₁₂)²` (the even cycles) fails the property of Corollary 46.8.** -/
theorem not_property_paleyTwinnedDouble_sq :
    ¬ (nonzeroSpectrum (paleyTwinnedDouble ^ 2) = 0 ∨
      PowerOfTwoReciprocal (nonzeroSpectrum (paleyTwinnedDouble ^ 2))) := by
  rintro (h | ⟨⟨m, hm⟩, _⟩)
  · have := card_nonzeroSpectrum_paleyTwinnedDouble_sq
    rw [h] at this
    simp at this
  · rw [card_nonzeroSpectrum_paleyTwinnedDouble_sq] at hm
    exact not_powerOfTwo_twentyFour m hm.symm

/-- The signs of the twins of one side: `(a, u) ↦ (-1)^u e_a`. -/
def sideSign : Matrix (Fin 12 × Bool) (Fin 12) ℂ :=
  Matrix.of fun x a => if x.1 = a then (-1) ^ x.2.toNat else 0

/-- The twinned Paley matrix `H̃₁₂ = H₁₂ ⊗ [[1, -1], [-1, 1]]`, of order 24. -/
def paleyTwinned : Matrix (Fin 12 × Bool) (Fin 12 × Bool) ℂ :=
  sideSign * (RealHadamard.paley.map (Int.cast : ℤ → ℂ)) * sideSignᵀ

theorem paleyTwinned_apply (x y : Fin 12 × Bool) :
    paleyTwinned x y = (-1) ^ (x.2.toNat + y.2.toNat) * (RealHadamard.paley x.1 y.1 : ℂ) := by
  simp only [paleyTwinned, sideSign, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.map_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite,
    mul_zero, pow_add]
  ring

/-- `H̃₁₂` is the block of `bip(H̃₁₂)` from the side `false` to the side `true`. -/
theorem paleyTwinnedDouble_false_true (a b : Fin 12) (u v : Bool) :
    paleyTwinnedDouble (false, a, u) (true, b, v) = paleyTwinned (a, u) (b, v) := by
  rw [paleyTwinned_apply]
  simp [paleyTwinnedDouble, SymPlGH.Paper.Example.twinnedDouble]

/-- The signs of the twins of one side, over `ℤ`. -/
def sideSignZ : Matrix (Fin 12 × Bool) (Fin 12) ℤ :=
  Matrix.of fun x a => if x.1 = a then (-1) ^ x.2.toNat else 0

theorem sideSign_eq_map : sideSign = sideSignZ.map (Int.cast : ℤ → ℂ) := by
  ext x a
  simp only [sideSign, sideSignZ, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> push_cast <;> rfl

theorem sideSignZ_transpose_mul_self :
    sideSignZᵀ * sideSignZ = Matrix.diagonal fun _ => 2 := by decide +kernel

theorem sideSign_transpose_mul_self :
    sideSignᵀ * sideSign = (2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) := by
  rw [sideSign_eq_map, ← Matrix.transpose_map, map_intCast_mul, sideSignZ_transpose_mul_self,
    map_intCast_diagonal]
  norm_num

theorem paleyTwinned_facts :
    (paleyTwinned * paleyTwinnedᵀ) ^ 2 = (4 * 12 : ℂ) • (paleyTwinned * paleyTwinnedᵀ) ^ 1 ∧
      (paleyTwinned * paleyTwinnedᵀ).trace = 4 * 12 * 12 := by
  have hG : RealHadamard.paley.map (Int.cast : ℤ → ℂ) *
      (RealHadamard.paley.map (Int.cast : ℤ → ℂ))ᵀ = (12 : ℂ) • 1 := by
    rw [← Matrix.transpose_map, map_intCast_mul, RealHadamard.paley_mul_transpose]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have := sandwich_facts sideSign _ 12 sideSign_transpose_mul_self hG
  refine ⟨this.2.1, ?_⟩
  rw [paleyTwinned, this.2.2]
  simp

/-- The sided reading of `bip(H̃₁₂)`: `H̃₁₂ H̃₁₂ᵀ` has twelve nonzero eigenvalues (all `48`). -/
theorem card_nonzeroSpectrum_paleyTwinned_mul_transpose :
    Multiset.card (nonzeroSpectrum (paleyTwinned * paleyTwinnedᵀ)) = 12 := by
  obtain ⟨h2, htr⟩ := paleyTwinned_facts
  have := card_nonzeroSpectrum_of_sq_eq _ (a := 4 * 12) h2
  rw [htr] at this
  have h' : (Multiset.card (nonzeroSpectrum (paleyTwinned * paleyTwinnedᵀ)) : ℂ) = 12 := by
    linear_combination this / 48
  exact_mod_cast h'

/-- **The sided reading of `bip(H̃₁₂)` fails the property of Corollary 46.8.** -/
theorem not_property_paleyTwinned_mul_transpose :
    ¬ (nonzeroSpectrum (paleyTwinned * paleyTwinnedᵀ) = 0 ∨
      PowerOfTwoReciprocal (nonzeroSpectrum (paleyTwinned * paleyTwinnedᵀ))) := by
  rintro (h | ⟨⟨m, hm⟩, _⟩)
  · have := card_nonzeroSpectrum_paleyTwinned_mul_transpose
    rw [h] at this
    simp at this
  · rw [card_nonzeroSpectrum_paleyTwinned_mul_transpose] at hm
    exact not_powerOfTwo_twelve m hm.symm

end Paley

end SymPlGH.Paper.MatchgateCycles
