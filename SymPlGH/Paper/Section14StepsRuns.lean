module

public import SymPlGH.Evaluation.Odd.Structure.GaloisHadamard

@[expose] public section

attribute [local simp] Function.swap

/-!
# Running from one exponent to another, and exchanging the sides (Lemma 14.16)

Let `C` be a complex Hadamard matrix of order `n`, its rows the left colours and its columns the right
colours (both indexed by `ι`). For an integer `u` the entrywise power `C^{∘u}` is `pw C u`; when the
entries are roots of unity of an order prime to `u` it is again a Hadamard matrix (`pw_isHadamard`).
The *coefficients of the passage of `C^{∘u}`* are
`⟨z, ŷ | y, x⟩_u = n⁻¹ C^u(x, ŷ) conj C^u(z, ŷ) conj C^u(x, y) C^u(z, y)` (`coef`), for left colours
`z, x` and right colours `ŷ, y`; read as the map `e_y ⊗ e_x ↦ ∑ ⟨z, ŷ | y, x⟩_u e_z ⊗ e_ŷ` they form a
unitary (`coef_col_orth`, `coef_row_orth`), with the symmetries (14.coefsym) (`coef_symm`,
`coef_neg`).

A wire `X` (operators `Matrix X X ℂ`) with arrays `L z x` (the passage of the left colour) and `R ŷ y`
(the passage of the right colour) *runs from `a` to `b`* (`RunsFrom`) when (14.yb) holds:
`∑_{x', y'} ⟨x', y' | y, x⟩_a L_{z x'} R_{ŷ y'} = ∑_{z', ŷ'} ⟨z, ŷ | ŷ', z'⟩_b R_{ŷ' y} L_{z' x}`.

* `runsFrom_transpose_iff` (**Lemma 14.16**, Step 3: exchanging the sides): read for the transposed
  matrix `Cᵀ`, with `R` as the passage of its left colour and `L` as that of its right colour, the wire
  runs from `a` to `b` if and only if it runs from `-a` to `-b` for `C`; here `C` is a Hadamard matrix
  whose entries are roots of unity of an order `N` prime to `a` and to `b` (a power of two, `a` and `b`
  odd, in Section 14). The relation holds for arbitrary arrays `L`, `R`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsRuns

open Matrix
open scoped BigOperators ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The entrywise power** `C^{∘u}` of a matrix, for an integer exponent `u`. -/
def pw (C : Matrix ι ι ℂ) (u : ℤ) : Matrix ι ι ℂ := Matrix.of fun x y => C x y ^ u

theorem pw_apply (C : Matrix ι ι ℂ) (u : ℤ) (x y : ι) : pw C u x y = C x y ^ u := rfl

theorem pw_transpose (C : Matrix ι ι ℂ) (u : ℤ) : pw Cᵀ u = (pw C u)ᵀ := rfl

/-- The inverse of an entry of modulus one is its conjugate. -/
theorem inv_eq_conj_of_unitary {w : ℂ} (h : w ∈ unitary ℂ) : w⁻¹ = conj w := by
  have h1 : conj w * w = 1 := Unitary.star_mul_self_of_mem h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h1
  exact inv_eq_of_mul_eq_one_left h1

/-- **The entrywise power of a Hadamard matrix by an exponent prime to the order of its entries is
Hadamard.** -/
theorem pw_isHadamard {C : Matrix ι ι ℂ} (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N)
    (roots : ∀ x y, C x y ^ N = 1) (u : ℤ) (cop : u.natAbs.Coprime N) : (pw C u).IsHadamard := by
  have hnat := SymPlGH.Evaluation.Odd.Structure.isHadamard_map_pow_coprime hC N hN roots u.natAbs cop
  rcases Int.natAbs_eq u with hu | hu
  · have : pw C u = C.map (· ^ u.natAbs) := by
      ext x y
      simp only [pw_apply, map_apply]
      conv_lhs => rw [hu]
      exact zpow_natCast _ _
    rw [this]
    exact hnat
  · have : pw C u = (C.map (· ^ u.natAbs))ᴴᵀ := by
      ext x y
      simp only [pw_apply, transpose_apply, conjTranspose_apply, map_apply]
      conv_lhs => rw [hu]
      rw [zpow_neg, zpow_natCast]
      exact inv_eq_conj_of_unitary (pow_mem (hC.apply_mem x y) _)
    rw [this]
    exact hnat.conjTranspose.transpose

/-- The order of a matrix, as a complex number. -/
local notation "nn" => (Fintype.card ι : ℂ)

/-- **The coefficients of the passage of `C^{∘u}`**:
`⟨z, ŷ | y, x⟩_u = n⁻¹ C^u(x, ŷ) conj C^u(z, ŷ) conj C^u(x, y) C^u(z, y)`. -/
def coef (C : Matrix ι ι ℂ) (u : ℤ) (z yh y x : ι) : ℂ :=
  nn⁻¹ * pw C u x yh * conj (pw C u z yh) * conj (pw C u x y) * pw C u z y

/-- **The first identity of (14.coefsym)**: `⟨z, ŷ | y, x⟩_u = ⟨x, y | ŷ, z⟩_u`. -/
theorem coef_symm (C : Matrix ι ι ℂ) (u : ℤ) (z yh y x : ι) : coef C u z yh y x = coef C u x y yh z := by
  unfold coef
  ring

/-- **The coefficients of the transposed matrix** are those of `C` with the sides exchanged. -/
theorem coef_transpose (C : Matrix ι ι ℂ) (u : ℤ) (z yh y x : ι) :
    coef Cᵀ u yh z x y = coef C u z yh y x := by
  unfold coef
  simp only [pw_transpose, transpose_apply]
  ring

/-- **The second identity of (14.coefsym)**: the coefficients at `-u` are the conjugates of those at `u`,
when the entries have modulus one. -/
theorem coef_neg {C : Matrix ι ι ℂ} (hC : ∀ x y, C x y ∈ unitary ℂ) (u : ℤ) (z yh y x : ι) :
    coef C (-u) z yh y x = conj (coef C u z yh y x) := by
  have key : ∀ x y, pw C (-u) x y = conj (pw C u x y) := fun x y => by
    rw [pw_apply, pw_apply, zpow_neg, ← inv_zpow, inv_eq_conj_of_unitary (hC x y), map_zpow₀]
  unfold coef
  simp only [key, map_mul, map_inv₀, Complex.conj_conj, Complex.conj_natCast]

section Hadamard

variable {A : Matrix ι ι ℂ}

theorem had_row (hA : A.IsHadamard) (x x' : ι) :
    ∑ y, A x y * conj (A x' y) = if x = x' then nn else 0 := by
  have h := congrFun (congrFun hA.mul_conjTranspose x) x'
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

theorem had_col (hA : A.IsHadamard) (y y' : ι) :
    ∑ x, conj (A x y) * A x y' = if y = y' then nn else 0 := by
  have h := congrFun (congrFun hA.conjTranspose_mul y) y'
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

theorem had_abs (hA : A.IsHadamard) (x y : ι) : conj (A x y) * A x y = 1 :=
  Unitary.star_mul_self_of_mem (hA.apply_mem x y)

theorem card_ne_zero_of_had (x : ι) : nn ≠ 0 := by
  have : Nonempty ι := ⟨x⟩
  exact_mod_cast Fintype.card_ne_zero

end Hadamard

theorem sum_sum_mul (c : ℂ) (P Q : ι → ℂ) :
    ∑ z, ∑ yh, c * (P z * Q yh) = c * ((∑ z, P z) * ∑ yh, Q yh) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]

/-- The coefficients of a function `A` of two colours (`coef C u` is `coefOf` of the entries of `C^{∘u}`). -/
def coefOf (A : ι → ι → ℂ) (z yh y x : ι) : ℂ := nn⁻¹ * A x yh * conj (A z yh) * conj (A x y) * A z y

theorem coef_eq_coefOf (C : Matrix ι ι ℂ) (u : ℤ) : coef C u = coefOf (fun x y => C x y ^ u) := rfl

theorem coefOf_col_orth (A : ι → ι → ℂ) (hrow : ∀ x x', ∑ y, A x y * conj (A x' y) = if x = x' then nn else 0)
    (hcol : ∀ y y', ∑ x, conj (A x y) * A x y' = if y = y' then nn else 0)
    (habs : ∀ x y, conj (A x y) * A x y = 1) (y x y₁ x₁ : ι) :
    ∑ z, ∑ yh, conj (coefOf A z yh y x) * coefOf A z yh y₁ x₁ = if y = y₁ ∧ x = x₁ then 1 else 0 := by
  have hn := card_ne_zero_of_had x
  have term : ∀ z yh, conj (coefOf A z yh y x) * coefOf A z yh y₁ x₁ =
      (nn⁻¹ * nn⁻¹ * (A x y * conj (A x₁ y₁))) * ((conj (A z y) * A z y₁) * (conj (A x yh) * A x₁ yh)) :=
    fun z yh => by
      have h1 := habs z yh
      simp only [coefOf, map_mul, map_inv₀, Complex.conj_conj, Complex.conj_natCast]
      linear_combination (nn⁻¹ * nn⁻¹ * A x y * conj (A x₁ y₁) * conj (A x yh) * A x₁ yh *
        conj (A z y) * A z y₁) * h1
  simp_rw [term]
  rw [sum_sum_mul]
  have r1 : ∑ yh, conj (A x yh) * A x₁ yh = if x = x₁ then nn else 0 := by
    rw [show (∑ yh, conj (A x yh) * A x₁ yh) = ∑ yh, A x₁ yh * conj (A x yh) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, hrow x₁ x]
    exact if_congr eq_comm rfl rfl
  rw [r1, hcol y y₁]
  by_cases hx : x = x₁ <;> by_cases hy : y = y₁
  · subst hx hy
    simp only [and_self, ite_true]
    have := habs x y
    field_simp
    linear_combination this
  all_goals simp [hx, hy]

theorem coefOf_row_orth (A : ι → ι → ℂ) (hrow : ∀ x x', ∑ y, A x y * conj (A x' y) = if x = x' then nn else 0)
    (hcol : ∀ y y', ∑ x, conj (A x y) * A x y' = if y = y' then nn else 0)
    (habs : ∀ x y, conj (A x y) * A x y = 1) (z yh z₁ yh₁ : ι) :
    ∑ y, ∑ x, coefOf A z yh y x * conj (coefOf A z₁ yh₁ y x) = if z = z₁ ∧ yh = yh₁ then 1 else 0 := by
  have hn := card_ne_zero_of_had z
  have term : ∀ y x, coefOf A z yh y x * conj (coefOf A z₁ yh₁ y x) =
      (nn⁻¹ * nn⁻¹ * (conj (A z yh) * A z₁ yh₁)) * ((A x yh * conj (A x yh₁)) * (A z y * conj (A z₁ y))) :=
    fun y x => by
      have h1 := habs x y
      simp only [coefOf, map_mul, map_inv₀, Complex.conj_conj, Complex.conj_natCast]
      linear_combination (nn⁻¹ * nn⁻¹ * conj (A z yh) * A z₁ yh₁ * A x yh * conj (A x yh₁) *
        A z y * conj (A z₁ y)) * h1
  simp_rw [term]
  rw [Finset.sum_comm, sum_sum_mul]
  have r1 : ∑ x, A x yh * conj (A x yh₁) = if yh = yh₁ then nn else 0 := by
    rw [show (∑ x, A x yh * conj (A x yh₁)) = ∑ x, conj (A x yh₁) * A x yh from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, hcol yh₁ yh]
    exact if_congr eq_comm rfl rfl
  rw [r1, hrow z z₁]
  by_cases hz : z = z₁ <;> by_cases hy : yh = yh₁
  · subst hz hy
    simp only [and_self, ite_true]
    have := habs z yh
    field_simp
    linear_combination this
  all_goals simp [hz, hy]

/-- **The columns of the coefficient array are orthonormal**. -/
theorem coef_col_orth {C : Matrix ι ι ℂ} {u : ℤ} (hA : (pw C u).IsHadamard) (y x y₁ x₁ : ι) :
    ∑ z, ∑ yh, conj (coef C u z yh y x) * coef C u z yh y₁ x₁ =
      if y = y₁ ∧ x = x₁ then 1 else 0 :=
  coefOf_col_orth _ (had_row hA) (had_col hA) (had_abs hA) y x y₁ x₁

/-- **The rows of the coefficient array are orthonormal**. -/
theorem coef_row_orth {C : Matrix ι ι ℂ} {u : ℤ} (hA : (pw C u).IsHadamard) (z yh z₁ yh₁ : ι) :
    ∑ y, ∑ x, coef C u z yh y x * conj (coef C u z₁ yh₁ y x) =
      if z = z₁ ∧ yh = yh₁ then 1 else 0 :=
  coefOf_row_orth _ (had_row hA) (had_col hA) (had_abs hA) z yh z₁ yh₁

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A wire runs from `a` to `b`** (14.yb): for all left colours `z, x` and right colours `ŷ, y`,
`∑_{x', y'} ⟨x', y' | y, x⟩_a L_{z x'} R_{ŷ y'} = ∑_{z', ŷ'} ⟨z, ŷ | ŷ', z'⟩_b R_{ŷ' y} L_{z' x}`. -/
def RunsFrom (C : Matrix ι ι ℂ) (L R : ι → ι → Matrix X X ℂ) (a b : ℤ) : Prop :=
  ∀ z yh y x, ∑ x', ∑ y', coef C a x' y' y x • (L z x' * R yh y') =
    ∑ z', ∑ yh', coef C b z yh yh' z' • (R yh' y * L z' x)

/-- Four finite sums in another order. -/
theorem sum4_swap {M : Type} [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    ∑ y, ∑ x, ∑ x₁, ∑ y₁, f y x x₁ y₁ = ∑ x₁, ∑ y₁, ∑ y, ∑ x, f y x x₁ y₁ := by
  calc _ = ∑ y, ∑ x₁, ∑ y₁, ∑ x, f y x x₁ y₁ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ x₁, ∑ y, ∑ y₁, ∑ x, f y x x₁ y₁ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A double sum against the indicator of one pair of colours. -/
theorem collapse {M : Type} [AddCommMonoid M] [Module ℂ M] (V : ι → ι → M) (a₀ b₀ : ι) :
    ∑ a, ∑ b, (if a₀ = a ∧ b₀ = b then (1 : ℂ) else 0) • V a b = V a₀ b₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun b _ => by
    simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- Moving two scalar double sums past each other. -/
theorem smul_sum4_swap {M : Type} [AddCommMonoid M] [Module ℂ M] (c d : ι → ι → ℂ)
    (W : ι → ι → ι → ι → M) :
    ∑ z, ∑ yh, c z yh • ∑ y, ∑ x, d y x • W z yh y x = ∑ y, ∑ x, d y x • ∑ z, ∑ yh, c z yh • W z yh y x := by
  simp only [Finset.smul_sum]
  rw [sum4_swap (fun z yh y x => c z yh • d y x • W z yh y x)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- **Inverting the coefficient array on the left**: with the rows of the array at `-a` orthonormal,
`∑_{y,x} ⟨x', y' | y, x⟩_a ∑_{x₁, y₁} ⟨x₁, y₁ | y, x⟩_{-a} F_{x₁ y₁} = F_{x' y'}`. -/
theorem invert_row {C : Matrix ι ι ℂ} (hC : ∀ x y, C x y ∈ unitary ℂ) {a : ℤ} (hA : (pw C (-a)).IsHadamard)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (F : ι → ι → M) (x' y' : ι) :
    ∑ y, ∑ x, coef C a x' y' y x • ∑ x₁, ∑ y₁, coef C (-a) x₁ y₁ y x • F x₁ y₁ = F x' y' := by
  simp only [Finset.smul_sum, smul_smul]
  rw [sum4_swap (fun y x x₁ y₁ => (coef C a x' y' y x * coef C (-a) x₁ y₁ y x) • F x₁ y₁)]
  have : ∀ x₁ y₁, ∑ y, ∑ x, (coef C a x' y' y x * coef C (-a) x₁ y₁ y x) • F x₁ y₁ =
      (if x' = x₁ ∧ y' = y₁ then (1 : ℂ) else 0) • F x₁ y₁ := fun x₁ y₁ => by
    simp only [← Finset.sum_smul]
    congr 1
    have orth := coef_row_orth hA x₁ y₁ x' y'
    have e : ∀ y x, coef C a x' y' y x * coef C (-a) x₁ y₁ y x =
        coef C (-a) x₁ y₁ y x * conj (coef C (-a) x' y' y x) := fun y x => by
      rw [coef_neg hC a x' y' y x, Complex.conj_conj, mul_comm]
    simp_rw [e, orth]
    by_cases h1 : x' = x₁ <;> by_cases h2 : y' = y₁ <;> simp [h1, h2, eq_comm]
  simp_rw [this]
  exact collapse F x' y'

/-- **Inverting the coefficient array on the right**: with the columns of the array at `-b`
orthonormal, `∑_{z,ŷ} ⟨z, ŷ | ŷ'', z''⟩_b ∑_{z',ŷ'} ⟨z, ŷ | ŷ', z'⟩_{-b} V_{ŷ' z'} = V_{ŷ'' z''}`. -/
theorem invert_col {C : Matrix ι ι ℂ} (hC : ∀ x y, C x y ∈ unitary ℂ) {b : ℤ} (hB : (pw C (-b)).IsHadamard)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (V : ι → ι → M) (yh'' z'' : ι) :
    ∑ z, ∑ yh, coef C b z yh yh'' z'' • ∑ yh', ∑ z', coef C (-b) z yh yh' z' • V yh' z' = V yh'' z'' := by
  simp only [Finset.smul_sum, smul_smul]
  rw [sum4_swap (fun z yh yh' z' => (coef C b z yh yh'' z'' * coef C (-b) z yh yh' z') • V yh' z')]
  have : ∀ yh' z', ∑ z, ∑ yh, (coef C b z yh yh'' z'' * coef C (-b) z yh yh' z') • V yh' z' =
      (if yh'' = yh' ∧ z'' = z' then (1 : ℂ) else 0) • V yh' z' := fun yh' z' => by
    simp only [← Finset.sum_smul]
    congr 1
    have orth := coef_col_orth hB yh'' z'' yh' z'
    have e : ∀ z yh, coef C b z yh yh'' z'' * coef C (-b) z yh yh' z' =
        conj (coef C (-b) z yh yh'' z'') * coef C (-b) z yh yh' z' := fun z yh => by
      rw [coef_neg hC b z yh yh'' z'', Complex.conj_conj]
    simp_rw [e, orth]
  simp_rw [this]
  exact collapse V yh'' z''

/-- **Inverting the relation**: from (14.yb) from `-a` to `-b`, for all colours,
`∑_{z, ŷ} ⟨z, ŷ | ŷ'', z''⟩_b L_{z x'} R_{ŷ y'} = ∑_{y, x} ⟨x', y' | y, x⟩_a R_{ŷ'' y} L_{z'' x}`. -/
theorem inverted_relation {C : Matrix ι ι ℂ} (hC : ∀ x y, C x y ∈ unitary ℂ) {a b : ℤ}
    (ha : (pw C (-a)).IsHadamard) (hb : (pw C (-b)).IsHadamard) {L R : ι → ι → Matrix X X ℂ}
    (H : RunsFrom C L R (-a) (-b)) (x' y' yh'' z'' : ι) :
    ∑ z, ∑ yh, coef C b z yh yh'' z'' • (L z x' * R yh y') =
      ∑ y, ∑ x, coef C a x' y' y x • (R yh'' y * L z'' x) := by
  have one : ∀ z yh, L z x' * R yh y' = ∑ y, ∑ x, coef C a x' y' y x •
      ∑ yh', ∑ z', coef C (-b) z yh yh' z' • (R yh' y * L z' x) := fun z yh => by
    rw [← invert_row hC ha (fun x₁ y₁ => L z x₁ * R yh y₁) x' y']
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [H z yh y x, Finset.sum_comm]
  simp_rw [one]
  rw [smul_sum4_swap]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [invert_col hC hb (fun yh' z' => R yh' y * L z' x) yh'' z'']

/-- **Lemma 14.16 (Step 3: exchanging the sides)**, one direction for every matrix: if the wire runs from
`-a` to `-b` for `C`, then, read for `Cᵀ` with `R` as the passage of its left colour and `L` as that of its
right colour, it runs from `a` to `b`. -/
theorem runsFrom_transpose_of_neg {C : Matrix ι ι ℂ} (hC : ∀ x y, C x y ∈ unitary ℂ) {a b : ℤ}
    (ha : (pw C (-a)).IsHadamard) (hb : (pw C (-b)).IsHadamard) {L R : ι → ι → Matrix X X ℂ}
    (H : RunsFrom C L R (-a) (-b)) : RunsFrom Cᵀ R L a b := by
  intro z yh y x
  simp_rw [coef_transpose]
  have two := inverted_relation hC ha hb H y x z yh
  have lhs : ∑ x', ∑ y', coef C a y' x' x y • (R z x' * L yh y') =
      ∑ y₁, ∑ x₁, coef C a y x y₁ x₁ • (R z y₁ * L yh x₁) := by
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [coef_symm C a y x x' y']
  have rhs : ∑ z', ∑ yh', coef C b yh z z' yh' • (L yh' y * R z' x) =
      ∑ z₀, ∑ yh₀, coef C b z₀ yh₀ z yh • (L z₀ y * R yh₀ x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun yh₀ _ => ?_
    rw [coef_symm C b z₀ yh₀ z yh]
  have tr : ∀ u z yh y x, coef Cᵀ u x yh y z = coef C u yh x z y := fun u z yh y x =>
    coef_transpose C u yh x z y
  rw [lhs, rhs, two]

/-- **Lemma 14.16 (Step 3: exchanging the sides).** Let `C` be a Hadamard matrix whose entries are roots
of unity of an order `N` prime to `a` and to `b`, and let a wire `X` carry an array `L` (the passage of
the left colour) and an array `R` (the passage of the right colour). Read for the transposed matrix `Cᵀ`,
whose left colours are the right colours of `C`, with `R` as the passage of its left colour and `L` as
that of its right colour, the wire runs from `a` to `b` if and only if it runs from `-a` to `-b` for
`C`. -/
theorem runsFrom_transpose_iff {C : Matrix ι ι ℂ} (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N)
    (roots : ∀ x y, C x y ^ N = 1) {a b : ℤ} (ha : a.natAbs.Coprime N) (hb : b.natAbs.Coprime N)
    (L R : ι → ι → Matrix X X ℂ) : RunsFrom Cᵀ R L a b ↔ RunsFrom C L R (-a) (-b) := by
  have rootsT : ∀ x y, Cᵀ x y ^ N = 1 := fun x y => roots y x
  have ha' : (-a).natAbs.Coprime N := by rwa [Int.natAbs_neg]
  have hb' : (-b).natAbs.Coprime N := by rwa [Int.natAbs_neg]
  constructor
  · intro H
    have := runsFrom_transpose_of_neg (C := Cᵀ) (fun x y => hC.apply_mem y x)
      (pw_isHadamard hC.transpose hN rootsT _ (by rwa [neg_neg]))
      (pw_isHadamard hC.transpose hN rootsT _ (by rwa [neg_neg]))
      (a := -a) (b := -b) (by simpa only [neg_neg] using H)
    simpa only [transpose_transpose] using this
  · exact runsFrom_transpose_of_neg hC.apply_mem (pw_isHadamard hC hN roots _ ha')
      (pw_isHadamard hC hN roots _ hb')

end SymPlGH.Paper.StepsRuns
