module

public import SymPlGH.Structure.Rectangular.ProfilePaid

@[expose] public section

attribute [local simp] Function.swap

/-!
# Values of the profile labels on the rows of a block

Theorem 20.2: the values of the labels of
`exists_profileUnary` at a block `A₀ = φ · c` with root-of-unity `φ` and
nonnegative rational `c`, zero between colours of the column domain and
without zeros between a row and a column.

* `PolarBlock`: these data.
* `PolarBlock.normT_value`: the normalized squared Gram is the complex
  normalized Gram ratio of the rows (Cauchy–Schwarz).
* `PolarBlock.normT_eq_one_iff`: it is one exactly on proportional rows.
* `PolarBlock.phaseT_spec`: on a class the phase of the Gram is
  `θ_x / θ_y`, `θ` the phase of a fixed column.
* `PolarBlock.unaryW_value`: `W(x) = θ_x^{-m} ∑_{x' ∼ x} θ_{x'}^m l_{x'}^k`.
-/

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarCounting.Statement SymPlGH.Structure
open PlanarHom PlanarHom.PrescribedDomains
open scoped BigOperators Classical ComplexConjugate Matrix

variable {K : Type} [Field K] {q l r : ℕ}

/-- A block `A₀ = φ · c` on a row domain `D s` and a column domain `D t`
with root-of-unity `φ` and nonnegative rational `c`, zero inside the
column domain and without zeros between rows and columns. -/
structure PolarBlock (ι : K →+* ℂ) (D : Fin 2 → Set (Fin q)) (s t : Fin 2) (e : Fin l ≃ D s)
    (f : Fin r ≃ D t) (A₀ : Matrix (Fin q) (Fin q) K) where
  φ : Fin q → Fin q → ℂ
  c : Fin q → Fin q → ℚ
  finOrder : ∀ x y, IsOfFinOrder (φ x y)
  nonneg : ∀ x y, 0 ≤ c x y
  polar : ∀ x y, ι (A₀ x y) = φ x y * c x y
  cover : ∀ x, x ∈ D s ∨ x ∈ D t
  sameShore : ∀ x y, x ∈ D t → y ∈ D t → A₀ x y = 0
  live : ∀ a b, A₀ (e a) (f b) ≠ 0
  cols : 0 < r

namespace PolarBlock

variable {ι : K →+* ℂ} {D : Fin 2 → Set (Fin q)} {s t : Fin 2} {e : Fin l ≃ D s}
  {f : Fin r ≃ D t} {A₀ : Matrix (Fin q) (Fin q) K} (B : PolarBlock ι D s t e f A₀)

/-- The complex block on the numbered rows and columns. -/
def arr (_B : PolarBlock ι D s t e f A₀) : Fin l → Fin r → ℂ := fun a b => ι (A₀ (e a) (f b))

/-- Every phase of the block has absolute value one. -/
theorem unit (x y : Fin q) : ‖B.φ x y‖ = 1 := (B.finOrder x y).norm_eq_one

/-- Phases are nonzero. -/
theorem φ_ne (x y : Fin q) : B.φ x y ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [B.unit]; exact one_ne_zero)

/-- The conjugate of a phase is its inverse. -/
theorem φ_conj (x y : Fin q) : conj (B.φ x y) = (B.φ x y)⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, B.unit]
  simp

/-- Every modulus of the block is positive. -/
theorem c_pos (a : Fin l) (b : Fin r) : 0 < B.c (e a) (f b) := by
  rcases (B.nonneg (e a) (f b)).lt_or_eq with h | h
  · exact h
  · exfalso
    apply B.live a b
    apply ι.injective
    rw [B.polar, ← h, map_zero]
    simp

/-- Under the embedding `ι`, the conjugate table at `(x, y)` is the complex conjugate of the entry
    of `A₀`. -/
theorem conjT_value (x y : Fin q) : ι (conjT A₀ B.c x y) = conj (ι (A₀ x y)) := by
  by_cases hc0 : B.c x y = 0
  · have zero : A₀ x y = 0 := (map_eq_zero_iff ι ι.injective).mp (by rw [B.polar, hc0]; simp)
    simp [conjT, zero]
  · have hcC : ((B.c x y : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hc0
    simp only [conjT, map_div₀, map_pow, map_ratCast, B.polar, map_mul,
      B.φ_conj]
    field_simp [B.φ_ne x y]

/-- Under the embedding `ι`, the squared table at `(x, y)` is the squared modulus of the entry of
    `A₀`. -/
theorem sqT_value (x y : Fin q) : ι (sqT B.c x y) = normSqHom (ι (A₀ x y)) := by
  rw [normSqHom_apply, B.polar, Complex.normSq_mul, Complex.normSq_eq_norm_sq (B.φ x y), B.unit,
    Complex.normSq_ratCast]
  simp [sqT, sq]

/-- The Gram `A₀ Ā₀ᵀ` over the column domain. -/
abbrev G : Matrix (Fin q) (Fin q) K := gramT (D t) A₀ (conjT A₀ B.c)

/-- The levels `l_x`. -/
abbrev Lv : Fin q → K := levelT (D t) (sqT B.c)

/-- The Gram label vanishes on the left domain. -/
theorem g_left (x y : Fin q) (hx : x ∈ D t) : B.G x y = 0 :=
  Finset.sum_eq_zero fun z _ => by
    by_cases hz : z ∈ D t
    · simp [B.sameShore x z hx hz]
    · simp [indicator, hz]

/-- The Gram label vanishes on the right domain. -/
theorem g_right (x y : Fin q) (hy : y ∈ D t) : B.G x y = 0 :=
  Finset.sum_eq_zero fun z _ => by
    by_cases hz : z ∈ D t
    · simp [conjT, B.sameShore y z hy hz]
    · simp [indicator, hz]

/-- The Gram label is the row Gram entry. -/
theorem g_value (a a' : Fin l) :
    ι (B.G (e a) (e a')) = ∑ b, B.arr a b * conj (B.arr a' b) := by
  change ι (∑ z, indicator (D t) z * (A₀ (e a) z * conjT A₀ B.c (e a') z)) = _
  rw [sum_indicator_equiv (D t) f, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, B.conjT_value]
  rfl

/-- The Gram label is conjugate symmetric. -/
theorem g_conj (a a' : Fin l) : ι (B.G (e a') (e a)) = conj (ι (B.G (e a) (e a'))) := by
  rw [B.g_value, B.g_value, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Under the embedding `ι`, the level table at `e a` is the row level of `a`. -/
theorem lv_value (a : Fin l) : ι (B.Lv (e a)) = ((rowLevel B.arr a : ℝ) : ℂ) := by
  change ι (∑ y, indicator (D t) y * sqT B.c (e a) y) = _
  rw [sum_indicator_equiv (D t) f, map_sum, rowLevel, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [B.sqT_value, normSqHom_apply]
  rfl

/-- The rectangular block has no zero entries. -/
theorem arr_ne (a : Fin l) (b : Fin r) : B.arr a b ≠ 0 := (map_ne_zero ι).mpr (B.live a b)

/-- Row levels are positive. -/
theorem level_pos (a : Fin l) : 0 < rowLevel B.arr a :=
  rowLevel_pos (fun a b => B.arr_ne a b) B.cols a

/-- Every row has a nonzero entry. -/
theorem row_live (a : Fin l) : ∃ b, B.arr a b ≠ 0 := ⟨⟨0, B.cols⟩, B.arr_ne _ _⟩

/-- The normalized squared Gram. -/
abbrev S : Matrix (Fin q) (Fin q) K := normT B.G B.Lv

/-- The normalized label is the normalized Gram entry. -/
theorem s_value (a a' : Fin l) :
    ι (B.S (e a) (e a')) = ((SymPlGH.finiteComplexNormalizedGram B.arr a a' : ℝ) : ℂ) := by
  rw [SymPlGH.finiteComplexNormalizedGram_formula]
  change ι (B.G (e a) (e a') * B.G (e a') (e a) * (B.Lv (e a))⁻¹ * (B.Lv (e a'))⁻¹) = _
  rw [map_mul, map_mul, map_mul, map_inv₀, map_inv₀, B.g_conj a a', B.lv_value, B.lv_value,
    Complex.mul_conj]
  have lev (a : Fin l) : rowLevel B.arr a = ∑ b, ‖B.arr a b‖ ^ 2 :=
    Finset.sum_congr rfl fun b _ => Complex.normSq_eq_norm_sq _
  rw [lev, lev, Complex.normSq_eq_norm_sq, B.g_value]
  push_cast
  rw [div_eq_mul_inv, mul_inv, mul_assoc]
  rfl

include B in
/-- Colours off the domain are rows. -/
theorem rows_of (x : Fin q) (hx : x ∉ D t) : ∃ a, (e a).val = x := by
  rcases B.cover x with h | h
  · exact ⟨e.symm ⟨x, h⟩, by simp⟩
  · exact absurd h hx

/-- The normalized label vanishes on the domain. -/
theorem S_zero (x y : Fin q) (h : x ∈ D t ∨ y ∈ D t) : B.S x y = 0 := by
  show B.G x y * B.G y x * (B.Lv x)⁻¹ * (B.Lv y)⁻¹ = 0
  rcases h with h | h
  · rw [B.g_left x y h]; ring
  · rw [B.g_right x y h]; ring

/-- Every normalized entry embeds into the unit interval. -/
theorem s_range (p : Fin q × Fin q) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ι (B.S p.1 p.2) = (ρ : ℂ) := by
  by_cases h : p.1 ∈ D t ∨ p.2 ∈ D t
  · exact ⟨0, le_rfl, zero_le_one, by rw [B.S_zero _ _ h]; simp⟩
  · push Not at h
    obtain ⟨a, ha⟩ := B.rows_of p.1 h.1
    obtain ⟨a', ha'⟩ := B.rows_of p.2 h.2
    refine ⟨SymPlGH.finiteComplexNormalizedGram B.arr a a',
      SymPlGH.finiteComplexNormalizedGram_nonneg _ _ _,
      SymPlGH.finiteComplexNormalizedGram_le_one _ _ _, ?_⟩
    rw [← ha, ← ha']
    exact B.s_value a a'

/-- The normalized label is one exactly when the rows are proportional. -/
theorem s_eq_one_iff (a a' : Fin l) :
    B.S (e a) (e a') = 1 ↔ RowsProportional B.arr a' a := by
  have iff := SymPlGH.finiteComplexNormalizedGram_eq_one_iff B.arr a a' (B.row_live a)
    (B.row_live a')
  constructor
  · intro one
    have := congrArg ι one
    rw [B.s_value, map_one] at this
    exact iff.mp (by exact_mod_cast this)
  · intro h
    apply ι.injective
    rw [B.s_value, map_one]
    exact_mod_cast iff.mpr h

/-- The Gram on classes, `G ∘ E`. -/
abbrev Q : Matrix (Fin q) (Fin q) K := fun x y => B.G x y * maskT B.S x y

/-- A nonzero quotient label joins proportional rows. -/
theorem q_live (x y : Fin q) (h : B.Q x y ≠ 0) :
    ∃ a a', (e a).val = x ∧ (e a').val = y ∧ RowsProportional B.arr a' a := by
  have hG : B.G x y ≠ 0 := left_ne_zero_of_mul h
  have hE : maskT B.S x y ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨a, rfl⟩ := B.rows_of x (fun hx => hG (B.g_left x y hx))
  obtain ⟨a', rfl⟩ := B.rows_of y (fun hy => hG (B.g_right _ y hy))
  refine ⟨a, a', rfl, rfl, (B.s_eq_one_iff a a').mp ?_⟩
  by_contra ne
  exact hE (by simp [maskT, SymPlGH.TwoSorted.unitValueMask, ne])

/-- On proportional rows, the quotient label is the Gram label. -/
theorem q_value (a a' : Fin l) (h : RowsProportional B.arr a' a) :
    B.Q (e a) (e a') = B.G (e a) (e a') := by
  have one : maskT B.S (e a) (e a') = 1 := by
    simp only [maskT, SymPlGH.TwoSorted.unitValueMask, (B.s_eq_one_iff a a').mpr h, ite_true]
  show B.G (e a) (e a') * maskT B.S (e a) (e a') = _
  rw [one, mul_one]

/-- If row `a'` is `μ` times row `a`, the Gram label at `(a, a')` embeds as `conj μ` times the row
    level of `a`. -/
theorem g_class (a a' : Fin l) {μ : ℂ} (rows : ∀ b, B.arr a' b = μ * B.arr a b) :
    ι (B.G (e a) (e a')) = conj μ * ((rowLevel B.arr a : ℝ) : ℂ) := by
  rw [B.g_value, rowLevel, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rows b, map_mul, ← Complex.mul_conj]
  ring

/-- On proportional rows, the quotient label is nonzero. -/
theorem Q_ne (a a' : Fin l) (h : RowsProportional B.arr a' a) : B.Q (e a) (e a') ≠ 0 := by
  rw [B.q_value a a' h]
  obtain ⟨μ, hμ, rows⟩ := h
  intro zero
  have := B.g_class a a' rows
  rw [zero, map_zero] at this
  exact mul_ne_zero ((map_ne_zero _).mpr hμ) (by exact_mod_cast (B.level_pos a).ne') this.symm

/-- The phase of a fixed column `z₀ = f b₀`. -/
def θ : Fin q → K := fun x => A₀ x (f ⟨0, B.cols⟩) / ((B.c x (f ⟨0, B.cols⟩) : ℚ) : K)

/-- The row phase is the phase at the first column. -/
theorem θ_value (a : Fin l) : ι (B.θ (e a)) = B.φ (e a) (f ⟨0, B.cols⟩) := by
  have hcC : ((B.c (e a) (f ⟨0, B.cols⟩) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (B.c_pos a _).ne'
  simp only [θ, map_div₀, map_ratCast, B.polar]
  field_simp

/-- Row phases have finite order. -/
theorem θ_finOrder (a : Fin l) : IsOfFinOrder (B.θ (e a)) :=
  isOfFinOrder_of_complexEmbedding ι (by rw [B.θ_value]; exact B.finOrder _ _)

/-- The phase label `Ψ`. -/
abbrev Ψ : Matrix (Fin q) (Fin q) K := phaseT B.Q B.θ

/-- Under the embedding `ι`, the phase table at `(x, y)` is the phase of the entry of `B.Q`. -/
theorem phaseT_spec (x y : Fin q) : ι (B.Ψ x y) = phaseHom (ι (B.Q x y)) := by
  by_cases hQ : B.Q x y = 0
  · simp [phaseT, hQ]
  obtain ⟨a, a', rfl, rfl, μ, hμ, rows⟩ := B.q_live x y hQ
  simp only [phaseT, hQ, ite_false]
  rw [B.q_value a a' ⟨μ, hμ, rows⟩, B.g_class a a' rows, map_mul,
    phaseHom_ofReal_pos (B.level_pos a), mul_one, phaseHom_conj, map_div₀, B.θ_value,
    B.θ_value]
  set b₀ : Fin r := ⟨0, B.cols⟩
  have hb := rows b₀
  simp only [arr, B.polar] at hb
  have cb : (0 : ℝ) < B.c (e a) (f b₀) := by exact_mod_cast B.c_pos a b₀
  have cb' : (0 : ℝ) < B.c (e a') (f b₀) := by exact_mod_cast B.c_pos a' b₀
  have μval : μ = B.φ (e a') (f b₀) / B.φ (e a) (f b₀) *
      ((B.c (e a') (f b₀) / B.c (e a) (f b₀) : ℝ) : ℂ) := by
    have hcC : ((B.c (e a) (f b₀) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (B.c_pos a b₀).ne'
    have hφ := B.φ_ne (e a) (f b₀)
    have hden : B.φ (e a) (f b₀) * ((B.c (e a) (f b₀) : ℚ) : ℂ) ≠ 0 := mul_ne_zero hφ hcC
    push_cast
    rw [div_mul_div_comm, eq_div_iff hden]
    exact hb.symm
  rw [μval, map_mul, phaseHom_ofReal_pos (div_pos cb' cb), mul_one, map_div₀,
    phaseHom_of_norm_one (B.unit _ _), phaseHom_of_norm_one (B.unit _ _), map_div₀, B.φ_conj,
    B.φ_conj]
  field_simp [B.φ_ne (e a) (f b₀), B.φ_ne (e a') (f b₀)]

/-- The class sum `∑_{x' ∼ x} θ_{x'}^m l_{x'}^k` in the field. -/
def V (m k : ℕ) (a : Fin l) : K :=
  ∑ a'', if RowsProportional B.arr a a'' then B.θ (e a'') ^ m * B.Lv (e a'') ^ k else 0

/-- The unary profile weight at positive degree is the inverse phase power times the profile value. -/
theorem unaryW_value (m k : ℕ) (hm : m ≠ 0) (a : Fin l) :
    unaryW (D s) B.Ψ B.Lv m k (e a) = (B.θ (e a))⁻¹ ^ m * B.V m k a := by
  change ∑ y, indicator (D s) y * (B.Ψ y (e a) ^ m * B.Lv y ^ k) = _
  rw [sum_indicator_equiv (D s) e, V, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  by_cases hp : RowsProportional B.arr a a''
  · have hQ := B.Q_ne a'' a hp
    simp only [phaseT, hQ, ite_false, hp, ite_true, div_pow, inv_pow]
    ring
  · have hQ : B.Q (e a'') (e a) = 0 := by
      by_contra hQ
      obtain ⟨b, b', hb, hb', hprop⟩ := B.q_live _ _ hQ
      have h1 := e.injective (Subtype.ext hb)
      have h2 := e.injective (Subtype.ext hb')
      subst h1 h2
      exact hp hprop
    simp [phaseT, hQ, hp, zero_pow hm]

/-- Proportional rows have the same profile values. -/
theorem v_congr (m k : ℕ) {a a' : Fin l} (h : RowsProportional B.arr a a') :
    B.V m k a = B.V m k a' := by
  unfold V
  refine Finset.sum_congr rfl fun a'' _ => ?_
  have iff : RowsProportional B.arr a a'' ↔ RowsProportional B.arr a' a'' :=
    ⟨fun h' => rowsProportional_trans (rowsProportional_symm h) h',
      fun h' => rowsProportional_trans h h'⟩
  simp only [iff]

end PolarBlock

end SymPlGH.Structure.Rectangular
