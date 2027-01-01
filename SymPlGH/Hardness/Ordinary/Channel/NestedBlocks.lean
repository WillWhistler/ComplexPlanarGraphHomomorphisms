module

public import SymPlGH.Problem.HadamardUniformDualSaturation
public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Hardness.Ordinary.Channel.NestedScalar

@[expose] public section

attribute [local simp] Function.swap

/-!
# Nested blocks at even ports

Lemma 32.7 (including singular principal blocks). Let `H` be a
symmetric complex Hadamard matrix, `X` a uniform equivalence with
`X ⊆ D(X)` (`hadamardColumnDual`), and `T` a real symmetric positive
semidefinite matrix vanishing off `X`. Put `L = H ∘ T` (`nestedEdge`) and
`v_z = Lᴴ h_z` (`nestedVec`), `h_z` the column `z` of `H`. For the `X`-class
`b` of `y₀` the disc values of Section 32 are

* `A_b(z, z') = ∑_{y ∈ b} conj(v_z(y)) v_{z'}(y)` (`nestedEntry`);
* `N_b = |A_b|^{∘2}` (`nestedNorm`), the two-projector loop;
* `∑_b A_b(z,z) A_b(z',z')` (`nestedProfile`, summed over representatives),
  the outer Gram of the profiles;
* `∑_y |v_z(y)|²` (`nestedUnary`), the even unary of the odd path `Hᴴ L Lᴴ H`.

The crossed nonnegative tests give the rank-one equation on the positive
entries of `N_b` and of the profile Gram (`LocalRankOne`).

**Theorem** (`nestedBlocks_projection`): from the crossed tests and the even
unary tests at `T` and at `T²`, every `X`-block of `T` is a nonnegative
multiple of a projection. With definite blocks it is a positive scalar
(`nestedBlocks_scalar`), and on a twin blow-up `J_h ⊗ Q` with `Q` definite,
`Q` is scalar (`twinBlowUp_scalar`).

Proof. Since `X ⊆ D(X)`, the principal block of `H` at `b` is
`H(y₀,y₀) ρ ρᵀ` with `ρ = ρ(·, y₀)` of modulus one (`block_eq`, the
coordinates of Lemma 32.3), so `A_b(z, z') = ⟨T u_z, T u_{z'}⟩` for the vectors
`u_z = conj ρ · h_z` on `b` (`nestedEntry_eq`). These form a tight frame:
`∑_z u_z u_zᴴ = q` on `b` by the orthogonal rows of `H` (`frame_sum`). The
rank-one equation makes parallel the Gram vectors meeting at a nonzero entry;
the profile test (`profile_eq`) makes the positive diagonal entries of `A_b`
one number and, at `T²`, those of `A_b²` one number, so `A_b² = c A_b`
(`gram_sq_eq_smul`). By the frame, `q T⁴ = c T²` on `b`, and a symmetric
positive semidefinite `T` with `T⁴ = λ T²` has `T² = √λ T`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

/-- `L = H ∘ T`. -/
def nestedEdge (H : Matrix ι ι ℂ) (T : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  fun y y' => H y y' * (T y y' : ℂ)

/-- `v_z = Lᴴ h_z`. -/
def nestedVec (H : Matrix ι ι ℂ) (T : Matrix ι ι ℝ) (z : ι) : ι → ℂ :=
  (nestedEdge H T)ᴴ *ᵥ (fun y => H y z)

/-- The disc Gram entry `A_b(z, z')` at the `X`-class `b` of `y₀`. -/
def nestedEntry (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ z z' : ι) : ℂ :=
  ∑ y, if X.r y₀ y then star (nestedVec H T z y) * nestedVec H T z' y else 0

/-- The disc value `N_b = |A_b|^{∘2}` of the two-projector loop. -/
def nestedNorm (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ : ι) : Matrix ι ι ℝ :=
  fun z z' => Complex.normSq (nestedEntry H X T y₀ z z')

/-- The outer Gram of the profiles `(A_b(z,z))_b`, summed over representatives. -/
def nestedProfile (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun z z' => ∑ y₀, (nestedEntry H X T y₀ z z).re * (nestedEntry H X T y₀ z' z').re

/-- The even unary of the odd path `Hᴴ L Lᴴ H`: `∑_y |v_z(y)|²`. -/
def nestedUnary (H : Matrix ι ι ℂ) (T : Matrix ι ι ℝ) (z : ι) : ℝ :=
  ∑ y, Complex.normSq (nestedVec H T z y)

/-- Every positive entry satisfies the rank-one equation (the conclusion of
the crossed nonnegative test on a positive component). -/
def LocalRankOne {κ : Type} (N : Matrix κ κ ℝ) : Prop :=
  ∀ i j, N i j ≠ 0 → N i j ^ 2 = N i i * N j j

/-! ### Unit entries -/

section Units

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard)
include hH

/-- Every entry of `H` times its conjugate is one. -/
theorem unit_mul_star (i j : ι) : H i j * star (H i j) = 1 :=
  Unitary.mul_star_self_of_mem (hH.apply_mem i j)

/-- The conjugate of every entry of `H` times that entry is one. -/
theorem star_mul_unit (i j : ι) : star (H i j) * H i j = 1 :=
  Unitary.star_mul_self_of_mem (hH.apply_mem i j)

end Units

/-! ### The ratio `ρ` and the vectors `ψ` -/

/-- `ρ(y, z) = H(y, z) conj H(y₀, z)`. -/
def ratio (H : Matrix ι ι ℂ) (y₀ y z : ι) : ℂ := H y z * star (H y₀ z)

section Structure

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard)
include hH
variable {X : Setoid ι}

/-- Every frame ratio has unit modulus. -/
theorem ratio_unit (y₀ y z : ι) : star (ratio H y₀ y z) * ratio H y₀ y z = 1 := by
  simp only [ratio, star_mul', star_star]
  calc star (H y z) * H y₀ z * (H y z * star (H y₀ z))
      = (star (H y z) * H y z) * (H y₀ z * star (H y₀ z)) := by ring
    _ = 1 := by rw [star_mul_unit hH, unit_mul_star hH, one_mul]

/-- A column `z` read on the class of `y₀`: `H(y, z) = ρ(y, z) H(y₀, z)`. -/
theorem entry_eq_ratio (y₀ y z : ι) : H y z = ratio H y₀ y z * H y₀ z := by
  rw [ratio, mul_assoc, star_mul_unit hH, mul_one]

/-- **(Lemma 32.3, row ratios)** On an `X`-class the ratio `ρ(y, ·)` is constant on
the classes of `E = D(X)`. -/
theorem ratio_eq_of_dual (hsym : ∀ i j, H i j = H j i) {y₀ y z z' : ι} (hy : X.r y₀ y)
    (hz : (hadamardColumnDual H hH X).r z z') : ratio H y₀ y z = ratio H y₀ y z' := by
  have dd := le_hadamardColumnDual_dual H hH hsym X hy z z' hz
  simp only [diamondColumnPhase] at dd
  simp only [ratio]
  rw [hsym y z, hsym y₀ z, hsym y z', hsym y₀ z']
  exact dd

/-- **The principal block** of `H` at the class of `y₀`, when `X ⊆ D(X)`:
`H(y', y) = H(y₀, y₀) ρ(y', y₀) ρ(y, y₀)`. -/
theorem block_eq (hsym : ∀ i j, H i j = H j i) (incl : X ≤ hadamardColumnDual H hH X) {y₀ y y' : ι} (hy : X.r y₀ y)
    (hy' : X.r y₀ y') : H y' y = H y₀ y₀ * ratio H y₀ y' y₀ * ratio H y₀ y y₀ := by
  have e1 : H y' y = ratio H y₀ y' y * H y₀ y := entry_eq_ratio hH y₀ y' y
  have hyy : (hadamardColumnDual H hH X).r y y₀ := incl (X.symm hy)
  rw [ratio_eq_of_dual hH hsym hy' hyy] at e1
  have e2 : H y₀ y = ratio H y₀ y y₀ * H y₀ y₀ := by
    rw [hsym y₀ y]; exact entry_eq_ratio hH y₀ y y₀
  rw [e1, e2]; ring

end Structure

/-! ### The frame of a class and the Gram of the disc values -/

/-- A real matrix read over `ℂ`. -/
def toC (T : Matrix ι ι ℝ) : Matrix ι ι ℂ := T.map Complex.ofRealHom

/-- The frame vector `u_z = conj ρ(·, y₀) · h_z` on the class of `y₀`, zero elsewhere. -/
def frameVec (H : Matrix ι ι ℂ) (X : Setoid ι) (y₀ z : ι) : ι → ℂ :=
  fun y => if X.r y₀ y then star (ratio H y₀ y y₀) * H y z else 0

/-- A vector supported on the class of `y₀`. -/
def OnClass (X : Setoid ι) (y₀ : ι) (f : ι → ℂ) : Prop := ∀ y, ¬ X.r y₀ y → f y = 0

/-- The complexification of real matrices is multiplicative. -/
theorem toC_mul (S T : Matrix ι ι ℝ) : toC (S * T) = toC S * toC T := by
  simp only [toC]; exact Matrix.map_mul

/-- The complexification of a symmetric real matrix is self-adjoint. -/
theorem toC_conjTranspose {T : Matrix ι ι ℝ} (hT : T.IsSymm) : (toC T)ᴴ = toC T := by
  ext i j
  simp [toC, Matrix.conjTranspose_apply, hT.apply]

/-- Moving a Hermitian matrix across the inner product. -/
theorem inner_move {M : Matrix ι ι ℂ} (hM : Mᴴ = M) (a c : ι → ℂ) :
    star (M *ᵥ a) ⬝ᵥ c = star a ⬝ᵥ (M *ᵥ c) := by
  rw [Matrix.star_mulVec, hM, Matrix.dotProduct_mulVec]

/-- A matrix vanishing off the relation maps vectors supported on a class to vectors supported on
    it. -/
theorem onClass_mulVec {X : Setoid ι} {T : Matrix ι ι ℝ}
    (off : ∀ y y', ¬ X.r y y' → T y y' = 0) {y₀ : ι} {f : ι → ℂ} (hf : OnClass X y₀ f) :
    OnClass X y₀ (toC T *ᵥ f) := by
  intro y hy
  simp only [Matrix.mulVec, dotProduct, toC, Matrix.map_apply]
  refine Finset.sum_eq_zero fun y' _ => ?_
  by_cases h : X.r y₀ y'
  · rw [off y y' (fun h' => hy (X.trans h (X.symm h'))), map_zero, zero_mul]
  · rw [hf y' h, mul_zero]

/-- The frame vector is supported on the class of the base point. -/
theorem frameVec_onClass (H : Matrix ι ι ℂ) (X : Setoid ι) (y₀ z : ι) :
    OnClass X y₀ (frameVec H X y₀ z) := fun y hy => by simp [frameVec, hy]

section Frame

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard)
include hH
variable {X : Setoid ι}

/-- **The frame identity** `∑_z u_z u_zᴴ = q` on the class. -/
theorem frame_entry (y₀ y y' : ι) :
    ∑ z, frameVec H X y₀ z y * star (frameVec H X y₀ z y') =
      if X.r y₀ y ∧ y = y' then (Fintype.card ι : ℂ) else 0 := by
  by_cases hy : X.r y₀ y
  · by_cases hy' : X.r y₀ y'
    · have row : ∑ z, H y z * star (H y' z) = if y = y' then (Fintype.card ι : ℂ) else 0 := by
        have := congrFun (congrFun hH.mul_conjTranspose y) y'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
        exact this
      have e : ∑ z, frameVec H X y₀ z y * star (frameVec H X y₀ z y') =
          star (ratio H y₀ y y₀) * ratio H y₀ y' y₀ * ∑ z, H y z * star (H y' z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [frameVec, hy, hy', ite_true, star_mul', star_star]
        ring
      rw [e, row]
      by_cases hyy : y = y'
      · subst hyy
        simp only [hy, and_self, ite_true]
        rw [ratio_unit hH, one_mul]
      · simp [hyy]
    · simp [frameVec, hy', show ¬ (X.r y₀ y ∧ y = y') from fun h => hy' (h.2 ▸ h.1)]
  · simp [frameVec, hy]

/-- **The frame sum** `∑_z ⟨f, u_z⟩⟨u_z, g⟩ = q ⟨f, g⟩` for `f` on the class. -/
theorem frame_sum (y₀ : ι) {f : ι → ℂ} (hf : OnClass X y₀ f) (g : ι → ℂ) :
    ∑ z, (star f ⬝ᵥ frameVec H X y₀ z) * (star (frameVec H X y₀ z) ⬝ᵥ g) =
      (Fintype.card ι : ℂ) * (star f ⬝ᵥ g) := by
  simp only [dotProduct, Pi.star_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have step : ∀ y, ∑ z, ∑ y', star (f y) * frameVec H X y₀ z y *
      (star (frameVec H X y₀ z y') * g y') =
      star (f y) * g y * (if X.r y₀ y then (Fintype.card ι : ℂ) else 0) := by
    intro y
    rw [Finset.sum_comm]
    have : ∀ y', ∑ z, star (f y) * frameVec H X y₀ z y * (star (frameVec H X y₀ z y') * g y') =
        star (f y) * g y' * ∑ z, frameVec H X y₀ z y * star (frameVec H X y₀ z y') := by
      intro y'; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; ring
    simp only [this, frame_entry hH]
    rw [Finset.sum_eq_single y]
    · by_cases hy : X.r y₀ y <;> simp [hy]
    · intro y' _ hne; simp [Ne.symm hne]
    · simp
  rw [Finset.sum_congr rfl fun y _ => step y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : X.r y₀ y
  · simp [hy]; ring
  · simp [hy, hf y hy]

/-- A vector on the class orthogonal to every frame vector is zero. -/
theorem eq_zero_of_frame (y₀ : ι) {f : ι → ℂ} (hf : OnClass X y₀ f)
    (h : ∀ z, star (frameVec H X y₀ z) ⬝ᵥ f = 0) : f = 0 := by
  have s := frame_sum hH y₀ hf f
  simp only [h, mul_zero, Finset.sum_const_zero] at s
  have q0 : (Fintype.card ι : ℂ) ≠ 0 := by
    by_cases hι : Nonempty ι
    · exact_mod_cast Fintype.card_ne_zero
    · exact absurd (funext fun y => absurd ⟨y⟩ hι) (fun _ : f = 0 => False.elim (hι ⟨y₀⟩))
  exact dotProduct_star_self_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_left q0)

end Frame

/-! ### The disc values as a Gram matrix of the frame -/

section Disc

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
variable {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X)
variable {T : Matrix ι ι ℝ} (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
include hH hsym incl hT off

/-- On the class, `v_z(y) = conj H(y₀,y₀) · conj ρ(y,y₀) · (T u_z)(y)`. -/
theorem nestedVec_eq (y₀ z : ι) {y : ι} (hy : X.r y₀ y) :
    nestedVec H T z y =
      star (H y₀ y₀) * star (ratio H y₀ y y₀) * (toC T *ᵥ frameVec H X y₀ z) y := by
  simp only [nestedVec, nestedEdge, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, toC,
    Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  by_cases hy' : X.r y₀ y'
  · rw [block_eq hH hsym incl hy hy']
    have hTyy : T y' y = T y y' := hT.apply y y'
    simp only [frameVec, hy', ite_true, star_mul', Complex.ofRealHom_eq_coe, Complex.star_def,
      Complex.conj_ofReal, hTyy]
    ring
  · have h0 : T y' y = 0 := off y' y (fun h => hy' (X.trans hy (X.symm h)))
    simp [frameVec, hy', h0]

/-- **The disc Gram** `A_b(z, z') = ⟨T u_z, T u_{z'}⟩`. -/
theorem nestedEntry_eq (y₀ z z' : ι) :
    nestedEntry H X T y₀ z z' = gramOf (fun z => toC T *ᵥ frameVec H X y₀ z) z z' := by
  simp only [nestedEntry, gramOf, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : X.r y₀ y
  · simp only [hy, ite_true]
    rw [nestedVec_eq hH hsym incl hT off y₀ z hy,
      nestedVec_eq hH hsym incl hT off y₀ z' hy]
    simp only [star_mul', star_star]
    have u1 := unit_mul_star hH y₀ y₀
    have u2 := ratio_unit hH y₀ y y₀
    linear_combination (ratio H y₀ y y₀ * star (ratio H y₀ y y₀) *
        star ((toC T *ᵥ frameVec H X y₀ z) y) * (toC T *ᵥ frameVec H X y₀ z') y) * u1 +
      (star ((toC T *ᵥ frameVec H X y₀ z) y) * (toC T *ᵥ frameVec H X y₀ z') y) * u2
  · simp only [hy, ite_false]
    rw [onClass_mulVec off (frameVec_onClass H X y₀ z) y hy]
    simp

end Disc

/-! ### The profile test -/

section Profile

variable {H : Matrix ι ι ℂ} {X : Setoid ι} {T : Matrix ι ι ℝ}

/-- The real part of a diagonal nested entry is the sum of the squared moduli of the nested vector
    over the class of the base point. -/
theorem nestedEntry_self_re (y₀ z : ι) :
    (nestedEntry H X T y₀ z z).re =
      ∑ y, if X.r y₀ y then Complex.normSq (nestedVec H T z y) else 0 := by
  simp only [nestedEntry, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  · rfl

/-- The real part of a diagonal nested entry is nonnegative. -/
theorem nestedEntry_self_nonneg (y₀ z : ι) : 0 ≤ (nestedEntry H X T y₀ z z).re := by
  rw [nestedEntry_self_re]
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp [Complex.normSq_nonneg]

/-- A diagonal nested entry is real. -/
theorem nestedEntry_self_eq (y₀ z : ι) :
    nestedEntry H X T y₀ z z = ((nestedEntry H X T y₀ z z).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [nestedEntry, Complex.im_sum, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs
    · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    · rfl

/-- The profiles sum to the even unary times the class size. -/
theorem sum_nestedEntry_self {a : ℕ} (wX : ClassAverageWidth X a) (z : ι) :
    ∑ y₀, (nestedEntry H X T y₀ z z).re = a * nestedUnary H T z := by
  simp only [nestedEntry_self_re, nestedUnary]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ∀ y₀, (if X.r y₀ y then Complex.normSq (nestedVec H T z y) else 0) =
      if y₀ ∈ matrixAverageClass X y then Complex.normSq (nestedVec H T z y) else 0 := by
    intro y₀
    simp only [mem_matrixAverageClass]
    exact if_congr ⟨X.symm, X.symm⟩ rfl rfl
  rw [Finset.sum_congr rfl fun y₀ _ => e y₀, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, wX y, nsmul_eq_mul]

/-- **The profile test** (for Lemma 32.8): two colours with positive disc values at one
class have equal disc values there. -/
theorem profile_eq {a : ℕ} (wX : ClassAverageWidth X a)
    (hβ : ∀ z z', nestedUnary H T z = nestedUnary H T z')
    (hγ : LocalRankOne (nestedProfile H X T)) {y₀ z z' : ι}
    (hz : (nestedEntry H X T y₀ z z).re ≠ 0) (hz' : (nestedEntry H X T y₀ z' z').re ≠ 0) :
    (nestedEntry H X T y₀ z z).re = (nestedEntry H X T y₀ z' z').re := by
  set u : ι → ℝ := fun y => (nestedEntry H X T y z z).re
  set v : ι → ℝ := fun y => (nestedEntry H X T y z' z').re
  have hu : ∀ y, 0 ≤ u y := fun y => nestedEntry_self_nonneg y z
  have hv : ∀ y, 0 ≤ v y := fun y => nestedEntry_self_nonneg y z'
  have pu : 0 < u y₀ := (hu y₀).lt_of_ne (Ne.symm hz)
  have pv : 0 < v y₀ := (hv y₀).lt_of_ne (Ne.symm hz')
  have single : ∀ (f : ι → ℝ), (∀ y, 0 ≤ f y) → f y₀ ≤ ∑ y, f y := fun f hf =>
    Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ y₀)
  have Puv : nestedProfile H X T z z' ≠ 0 := by
    have : u y₀ * v y₀ ≤ nestedProfile H X T z z' :=
      single (fun y => u y * v y) (fun y => mul_nonneg (hu y) (hv y))
    exact (lt_of_lt_of_le (mul_pos pu pv) this).ne'
  have cs := eq_smul_of_sq_dot_eq (u := u) (v := v) (by
    have := hγ z z' Puv
    simpa only [nestedProfile] using this)
  set V := ∑ j, v j * v j
  set W := ∑ j, u j * v j
  have sumu : ∑ y, u y = a * nestedUnary H T z := sum_nestedEntry_self wX z
  have sumv : ∑ y, v y = a * nestedUnary H T z' := sum_nestedEntry_self wX z'
  have su : 0 < ∑ y, u y := lt_of_lt_of_le pu (single u hu)
  have total : V * ∑ y, u y = W * ∑ y, v y := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => cs y
  rw [sumv, ← hβ z z', ← sumu] at total
  have VW : V = W := mul_right_cancel₀ su.ne' total
  have Vpos : 0 < V := lt_of_lt_of_le (mul_pos pv pv) (single (fun y => v y * v y)
    (fun y => mul_nonneg (hv y) (hv y)))
  have := cs y₀
  rw [← VW] at this
  exact mul_left_cancel₀ Vpos.ne' this

end Profile

/-! ### Nested blocks at even ports -/

section Main

/-- The square of a symmetric matrix is symmetric. -/
theorem isSymm_mul_self {T : Matrix ι ι ℝ} (hT : T.IsSymm) : (T * T).IsSymm := by
  unfold Matrix.IsSymm; rw [Matrix.transpose_mul, hT.eq]

/-- If two matrices vanish off the relation, so does their product. -/
theorem off_mul {X : Setoid ι} {S U : Matrix ι ι ℝ} (offS : ∀ y y', ¬ X.r y y' → S y y' = 0)
    (offU : ∀ y y', ¬ X.r y y' → U y y' = 0) : ∀ y y', ¬ X.r y y' → (S * U) y y' = 0 := by
  intro y y' h
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y'' _ => ?_
  by_cases h1 : X.r y y''
  · rw [offU y'' y' (fun h2 => h (X.trans h1 h2)), mul_zero]
  · rw [offS y y'' h1, zero_mul]

/-- A combination of two matrices vanishing off the relation vanishes off it. -/
theorem off_sub_smul {X : Setoid ι} {S U : Matrix ι ι ℝ} (offS : ∀ y y', ¬ X.r y y' → S y y' = 0)
    (offU : ∀ y y', ¬ X.r y y' → U y y' = 0) (c d : ℝ) :
    ∀ y y', ¬ X.r y y' → (c • S - d • U) y y' = 0 := by
  intro y y' h
  simp [offS y y' h, offU y y' h]

/-- On a class, products of matrices vanishing off `X` are computed on the class. -/
theorem submatrix_mul_of_off {X : Setoid ι} {S U : Matrix ι ι ℝ} (y₀ : ι)
    (offS : ∀ y y', ¬ X.r y y' → S y y' = 0) :
    (S.submatrix (Subtype.val : {y // X.r y₀ y} → ι) (Subtype.val : {y // X.r y₀ y} → ι)) *
        (U.submatrix (Subtype.val : {y // X.r y₀ y} → ι) (Subtype.val : {y // X.r y₀ y} → ι)) =
      (S * U).submatrix (Subtype.val : {y // X.r y₀ y} → ι) (Subtype.val : {y // X.r y₀ y} → ι) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => X.r y₀ y)
    (fun y => S i.1 y * U y j.1)]
  have : ∑ y : {y // ¬ X.r y₀ y}, S i.1 y.1 * U y.1 j.1 = 0 :=
    Finset.sum_eq_zero fun y _ => by
      rw [offS i.1 y.1 (fun h => y.2 (X.trans i.2 h)), zero_mul]
  rw [this, add_zero]

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
variable {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X)

include hH in
/-- The index set is nonempty, so its cardinality is nonzero. -/
theorem card_ne_zero_of (y₀ : ι) : (Fintype.card ι : ℂ) ≠ 0 := by
  have : Nonempty ι := ⟨y₀⟩
  exact_mod_cast Fintype.card_ne_zero

include hH hsym incl in
/-- **Nested blocks at even ports** (Lemma 32.7 including singular
principal blocks): from the crossed tests at `T` and `T²` and the even unary
tests, every `X`-block of `T` is a nonnegative multiple of a projection. -/
theorem nestedBlocks_projection {a : ℕ} (wX : ClassAverageWidth X a) {T : Matrix ι ι ℝ}
    (hT : T.IsSymm) (hpsd : T.PosSemidef) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
    (hα : ∀ y₀, LocalRankOne (nestedNorm H X T y₀))
    (hβ : ∀ z z', nestedUnary H T z = nestedUnary H T z')
    (hγ : LocalRankOne (nestedProfile H X T))
    (hβ₂ : ∀ z z', nestedUnary H (T * T) z = nestedUnary H (T * T) z')
    (hγ₂ : LocalRankOne (nestedProfile H X (T * T))) :
    ∀ y₀, ∃ s : ℝ, 0 ≤ s ∧ ∀ y y', X.r y₀ y → X.r y₀ y' → (T * T) y y' = s * T y y' := by
  intro y₀
  set q : ℂ := (Fintype.card ι : ℂ)
  have hq : q ≠ 0 := card_ne_zero_of hH y₀
  have hT2 := isSymm_mul_self hT
  have off2 := off_mul off off
  set M := toC T
  have hM : Mᴴ = M := toC_conjTranspose hT
  set u := frameVec H X y₀
  have hu : ∀ z, OnClass X y₀ (u z) := frameVec_onClass H X y₀
  set w : ι → ι → ℂ := fun z => M *ᵥ u z
  set w2 : ι → ι → ℂ := fun z => toC (T * T) *ᵥ u z
  set G := gramOf w
  set G2 := gramOf w2
  have hMM : ∀ v, toC (T * T) *ᵥ v = M *ᵥ (M *ᵥ v) := fun v => by
    rw [toC_mul, Matrix.mulVec_mulVec]
  have onM : ∀ {f}, OnClass X y₀ f → OnClass X y₀ (M *ᵥ f) := fun hf => onClass_mulVec off hf
  -- the entries of the disc Grams
  have entry : ∀ z m, nestedEntry H X T y₀ z m = G z m :=
    nestedEntry_eq hH hsym incl hT off y₀
  have entry2 : ∀ z m, nestedEntry H X (T * T) y₀ z m = G2 z m :=
    nestedEntry_eq hH hsym incl hT2 off2 y₀
  have Gform : ∀ z m, G z m = star (u z) ⬝ᵥ (M *ᵥ (M *ᵥ u m)) := fun z m => inner_move hM _ _
  have G2form : ∀ z m, G2 z m = star (M *ᵥ (M *ᵥ u z)) ⬝ᵥ (M *ᵥ (M *ᵥ u m)) := fun z m => by
    simp only [G2, gramOf, w2, hMM]
  -- (A) `G² = q G₂`
  have square : ∀ z m, ∑ l, G z l * G l m = q * G2 z m := by
    intro z m
    have left : ∀ l, G z l = star (M *ᵥ (M *ᵥ u z)) ⬝ᵥ u l := fun l =>
      (inner_move hM (M *ᵥ u z) (u l)).symm
    have right : ∀ l, G l m = star (u l) ⬝ᵥ (M *ᵥ (M *ᵥ u m)) := fun l => Gform l m
    simp only [left, right]
    rw [frame_sum hH y₀ (onM (onM (hu z))), G2form]
  -- the rank-one equation on `G`
  have selfReal : ∀ z, G z z = ((G z z).re : ℂ) := fun z => by
    rw [← entry]; exact nestedEntry_self_eq y₀ z
  have selfNonneg : ∀ z, 0 ≤ (G z z).re := fun z => by
    rw [← entry]; exact nestedEntry_self_nonneg y₀ z
  have hr : ∀ z m, G z m ≠ 0 → (Complex.normSq (G z m) : ℂ) = G z z * G m m := by
    intro z m h
    have N := hα y₀ z m (by
      simp only [nestedNorm, entry]; exact (Complex.normSq_pos.mpr h).ne')
    simp only [nestedNorm, entry] at N
    rw [selfReal z, selfReal m, Complex.normSq_ofReal, Complex.normSq_ofReal] at N
    have key : Complex.normSq (G z m) = (G z z).re * (G m m).re := by
      have h1 : 0 ≤ Complex.normSq (G z m) := Complex.normSq_nonneg _
      have h2 : 0 ≤ (G z z).re * (G m m).re := mul_nonneg (selfNonneg z) (selfNonneg m)
      nlinarith [sq_nonneg (Complex.normSq (G z m) - (G z z).re * (G m m).re),
        sq_nonneg (Complex.normSq (G z m) + (G z z).re * (G m m).re)]
    rw [key]; push_cast
    rw [← selfReal z, ← selfReal m]
  -- (C) the constant `c ≥ 0` with `G² = c G`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ z m, ∑ l, G z l * G l m = c * G z m := by
    by_cases hall : ∀ z, G z z = 0
    · refine ⟨0, le_rfl, fun z m => ?_⟩
      have h0 : ∀ l, G z l = 0 := gramOf_eq_zero_left w (hall z)
      simp [h0]
    simp only [not_forall] at hall
    obtain ⟨z₀, hz₀⟩ := hall
    have dz₀ : (G z₀ z₀).re ≠ 0 := fun h => hz₀ (by rw [selfReal z₀, h, Complex.ofReal_zero])
    -- `G₂(z,z) ≠ 0` wherever `G(z,z) ≠ 0`
    have G2ne : ∀ z, G z z ≠ 0 → G2 z z ≠ 0 := by
      intro z hz h2
      apply hz
      have v0 : M *ᵥ (M *ᵥ u z) = 0 := by
        rw [G2form] at h2; exact dotProduct_star_self_eq_zero.mp h2
      have : star (M *ᵥ u z) ⬝ᵥ (M *ᵥ u z) = 0 := by
        rw [inner_move hM, v0, dotProduct_zero]
      exact this
    have G2real : ∀ z, G2 z z = ((G2 z z).re : ℂ) := fun z => by
      rw [← entry2]; exact nestedEntry_self_eq y₀ z
    have G2nonneg : ∀ z, 0 ≤ (G2 z z).re := fun z => by
      rw [← entry2]; exact nestedEntry_self_nonneg y₀ z
    have hd : ∀ z, G z z = 0 ∨ G z z = G z₀ z₀ := by
      intro z
      by_cases hz : G z z = 0
      · exact Or.inl hz
      · right
        have dz : (G z z).re ≠ 0 := fun h => hz (by rw [selfReal z, h, Complex.ofReal_zero])
        have := profile_eq wX hβ hγ (y₀ := y₀) (by rw [entry]; exact dz)
          (by rw [entry]; exact dz₀)
        rw [entry, entry] at this
        rw [selfReal z, selfReal z₀, this]
    have hd₂ : ∀ z, G z z ≠ 0 → ∑ l, G z l * G l z = q * G2 z₀ z₀ := by
      intro z hz
      rw [square]
      congr 1
      have n1 : (G2 z z).re ≠ 0 := fun h => G2ne z hz (by rw [G2real z, h, Complex.ofReal_zero])
      have n2 : (G2 z₀ z₀).re ≠ 0 :=
        fun h => G2ne z₀ hz₀ (by rw [G2real z₀, h, Complex.ofReal_zero])
      have := profile_eq wX hβ₂ hγ₂ (y₀ := y₀) (by rw [entry2]; exact n1) (by rw [entry2]; exact n2)
      rw [entry2, entry2] at this
      rw [G2real z, G2real z₀, this]
    have main := gram_sq_eq_smul w hz₀ hr hd hd₂
    obtain ⟨d, hdd⟩ : ∃ d : ℝ, G z₀ z₀ = d := ⟨_, selfReal z₀⟩
    obtain ⟨d2, hdd2⟩ : ∃ d2 : ℝ, G2 z₀ z₀ = d2 := ⟨_, G2real z₀⟩
    have dn : 0 ≤ d := by have := selfNonneg z₀; rwa [hdd, Complex.ofReal_re] at this
    have d2n : 0 ≤ d2 := by have := G2nonneg z₀; rwa [hdd2, Complex.ofReal_re] at this
    refine ⟨(Fintype.card ι : ℝ) * d2 / d, div_nonneg (mul_nonneg (Nat.cast_nonneg _) d2n) dn,
      fun z m => ?_⟩
    have mzm := main z m
    rw [hdd, hdd2] at mzm
    rw [mzm]
    push_cast
    ring
  -- (D) the matrix `E = q T⁴ − c T²` vanishes on the frame
  set E : Matrix ι ι ℝ := (Fintype.card ι : ℝ) • (T * T * (T * T)) - c • (T * T)
  have offE : ∀ y y', ¬ X.r y y' → E y y' = 0 := off_sub_smul (off_mul off2 off2) off2 _ _
  have hE : (toC E)ᴴ = toC E :=
    toC_conjTranspose ((isSymm_mul_self hT2).smul _ |>.sub (hT2.smul _))
  have hEC : toC E = q • toC (T * T * (T * T)) - (c : ℂ) • toC (T * T) := by
    ext i j
    simp only [E, toC, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, q,
      Complex.ofRealHom_eq_coe]
    push_cast
    ring
  have Eform : ∀ v, toC E *ᵥ v = q • (M *ᵥ (M *ᵥ (M *ᵥ (M *ᵥ v)))) - (c : ℂ) • (M *ᵥ (M *ᵥ v)) := by
    intro v
    rw [hEC, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [toC_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, M]
  have frameE : ∀ z m, star (u z) ⬝ᵥ (toC E *ᵥ u m) = 0 := by
    intro z m
    rw [Eform, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have g1 : star (u z) ⬝ᵥ (M *ᵥ (M *ᵥ (M *ᵥ (M *ᵥ u m)))) = G2 z m := by
      rw [G2form, ← inner_move hM, ← inner_move hM]
    rw [g1, ← Gform, ← square, hc]
    ring
  have Eu : ∀ m, toC E *ᵥ u m = 0 := fun m =>
    eq_zero_of_frame hH y₀ (onClass_mulVec offE (hu m)) fun z => frameE z m
  have Ecol : ∀ y, X.r y₀ y → ∀ y', E y' y = 0 := by
    intro y hy y'
    have hf : OnClass X y₀ (toC E *ᵥ Pi.single y 1) :=
      onClass_mulVec offE (fun y'' hy'' => by
        have hne : y'' ≠ y := fun h => hy'' (by rw [h]; exact hy)
        simp [hne])
    have f0 := eq_zero_of_frame hH y₀ hf fun z => by
      rw [← inner_move hE, Eu z, star_zero, zero_dotProduct]
    have := congrFun f0 y'
    simpa [Matrix.mulVec_single, toC] using this
  -- (E) the block
  let Tb : Matrix {y // X.r y₀ y} {y // X.r y₀ y} ℝ := T.submatrix Subtype.val Subtype.val
  have hTb : Tb.IsSymm := hT.submatrix _
  have hpsdb : Tb.PosSemidef := hpsd.submatrix _
  have sq : Tb * Tb = (T * T).submatrix Subtype.val Subtype.val := submatrix_mul_of_off y₀ off
  have four : Tb * Tb * (Tb * Tb) = (c / (Fintype.card ι : ℝ)) • (Tb * Tb) := by
    rw [sq, submatrix_mul_of_off y₀ off2]
    ext i j
    have e := Ecol j.1 j.2 i.1
    simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e
    have hqR : (Fintype.card ι : ℝ) ≠ 0 := by
      have : Nonempty ι := ⟨y₀⟩; exact_mod_cast Fintype.card_ne_zero
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linarith
  have res := mul_self_eq_smul_of_fourth hTb hpsdb
    (div_nonneg hc0 (Nat.cast_nonneg _)) four
  refine ⟨Real.sqrt (c / (Fintype.card ι : ℝ)), Real.sqrt_nonneg _, fun y y' hy hy' => ?_⟩
  have := congrFun (congrFun res ⟨y, hy⟩) ⟨y', hy'⟩
  rw [sq] at this
  simpa [Tb] using this

end Main

/-! ### Corollaries: definite blocks and twin blow-ups -/

section Corollaries

variable {X : Setoid ι} {T : Matrix ι ι ℝ}

/-- On a class, `(T²)(y, y') = ∑_{y'' in the class} T(y, y'') T(y'', y')`. -/
theorem mul_self_apply_onClass (off : ∀ y y', ¬ X.r y y' → T y y' = 0) {y₀ y y' : ι}
    (hy : X.r y₀ y) :
    (T * T) y y' = ∑ y'', if X.r y₀ y'' then T y y'' * T y'' y' else 0 := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y'' _ => ?_
  split_ifs with h
  · rfl
  · rw [off y y'' (fun h' => h (X.trans hy h')), zero_mul]

/-- **A positive definite block that is a multiple of a projection is scalar**
(the form of Lemma 32.7 used in Lemma 33.5). -/
theorem block_scalar_of_projection (off : ∀ y y', ¬ X.r y y' → T y y' = 0) (y₀ : ι)
    (posdef : ∀ v : ι → ℝ, (∀ y, ¬ X.r y₀ y → v y = 0) → v ≠ 0 → 0 < v ⬝ᵥ (T *ᵥ v))
    {s : ℝ} (hs : ∀ y y', X.r y₀ y → X.r y₀ y' → (T * T) y y' = s * T y y') :
    0 < s ∧ ∀ y y', X.r y₀ y → X.r y₀ y' → T y y' = if y = y' then s else 0 := by
  -- the column of `T − s` at `y'` restricted to the class is killed by `T`
  have col : ∀ y', X.r y₀ y' →
      (fun y => if X.r y₀ y then T y y' - (if y = y' then s else 0) else 0) = 0 := by
    intro y' hy'
    by_contra hne
    set v : ι → ℝ := fun y => if X.r y₀ y then T y y' - (if y = y' then s else 0) else 0
    have hv : ∀ y, ¬ X.r y₀ y → v y = 0 := fun y hy => by simp [v, hy]
    have Tv : T *ᵥ v = 0 := by
      funext y''
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hy'' : X.r y₀ y''
      · have e := hs y'' y' hy'' hy'
        rw [mul_self_apply_onClass off hy''] at e
        have : ∑ y, T y'' y * v y =
            (∑ y, if X.r y₀ y then T y'' y * T y y' else 0) - s * T y'' y' := by
          have split : ∀ y, T y'' y * v y = (if X.r y₀ y then T y'' y * T y y' else 0) -
              (if y = y' then s * T y'' y' else 0) := by
            intro y
            by_cases hy : X.r y₀ y
            · by_cases hyy : y = y'
              · subst hyy; simp [v, hy]; ring
              · simp [v, hy, hyy]
            · have hyy : y ≠ y' := fun h => hy (h ▸ hy')
              simp [v, hy, hyy]
          rw [Finset.sum_congr rfl fun y _ => split y, Finset.sum_sub_distrib,
            Finset.sum_ite_eq']
          simp
        rw [this, e, sub_self]
      · refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : X.r y₀ y
        · rw [off y'' y (fun h => hy'' (X.trans hy (X.symm h))), zero_mul]
        · simp [v, hy]
    have := posdef v hv hne
    rw [Tv, dotProduct_zero] at this
    exact lt_irrefl _ this
  have entry : ∀ y y', X.r y₀ y → X.r y₀ y' → T y y' = if y = y' then s else 0 := by
    intro y y' hy hy'
    have := congrFun (col y' hy') y
    simp only [hy, ite_true, Pi.zero_apply] at this
    linarith
  refine ⟨?_, entry⟩
  -- `s > 0` from the positive diagonal
  have d := posdef (Pi.single y₀ 1) (fun y hy => by
      have : y ≠ y₀ := fun h => hy (h ▸ X.refl y₀)
      simp [this]) (fun h => by simpa using congrFun h y₀)
  have : (Pi.single y₀ (1 : ℝ)) ⬝ᵥ (T *ᵥ Pi.single y₀ 1) = T y₀ y₀ := by
    simp [Matrix.mulVec_single]
  rw [this, entry y₀ y₀ (X.refl y₀) (X.refl y₀), ite_eq_left rfl] at d
  exact d

/-- **Nested blocks with definite blocks** (Lemma 32.7 as used in Lemma 33.5). -/
theorem nestedBlocks_scalar {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
    (incl : X ≤ hadamardColumnDual H hH X) {a : ℕ} (wX : ClassAverageWidth X a)
    (hT : T.IsSymm) (hpsd : T.PosSemidef) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
    (posdef : ∀ y₀ (v : ι → ℝ), (∀ y, ¬ X.r y₀ y → v y = 0) → v ≠ 0 → 0 < v ⬝ᵥ (T *ᵥ v))
    (hα : ∀ y₀, LocalRankOne (nestedNorm H X T y₀))
    (hβ : ∀ z z', nestedUnary H T z = nestedUnary H T z')
    (hγ : LocalRankOne (nestedProfile H X T))
    (hβ₂ : ∀ z z', nestedUnary H (T * T) z = nestedUnary H (T * T) z')
    (hγ₂ : LocalRankOne (nestedProfile H X (T * T))) :
    ∀ y₀, ∃ s : ℝ, 0 < s ∧ ∀ y y', X.r y₀ y → X.r y₀ y' → T y y' = if y = y' then s else 0 := by
  intro y₀
  obtain ⟨s, -, hs⟩ :=
    nestedBlocks_projection hH hsym incl wX hT hpsd off hα hβ hγ hβ₂ hγ₂ y₀
  exact ⟨s, block_scalar_of_projection off y₀ (posdef y₀) hs⟩

end Corollaries

end SymPlGH.Hardness.Ordinary.Channel
