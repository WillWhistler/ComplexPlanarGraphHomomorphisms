module

public import SymPlGH.Hardness.Sorted.PumpChannel
public import SymPlGH.Hardness.Sorted.PumpExtremes

/-!
# The weighted cube and the column classes

Lemma 28.2 and Lemma 28.8. The rows of
the moment problem are labelled `(i, u)` with `i = (g, x) ∈ [k] × 𝔽₂^e`
(the type `Lab k e`) and `u ∈ [a]`, through an equivalence
`lab : ι ≃ Lab k e × Fin a`. The weighted cube is the matrix

`R((g,x,u),(g',x',u')) = [g = g'] ∏_t ρ_t^{[x_t ≠ x'_t]}`,

that is `R = I_k ⊗ D ⊗ J_a` with `D = ⊗ W(ρ_t)` (`cubeR`). We assume that
`R` is diagonal in every ratio basis (every `w_cd` is an eigenvector, as
for `Π X` by `piMat_mulVec_w`).

* `frameInv`, `frame_mul_inv`: `D` is invertible, `W(ρ)⁻¹ = W(-ρ)/(1-ρ²)`
  on each axis.
* `Flat f`: `f` does not depend on `u` (the range of the fibre average `H = P_0 / a`, which fixes the vectors
  of the first kind and kills those of the second). `cubeR_mulVec`: `R` applied to any vector;
  `flat_of_eigen`: an eigenvector with nonzero eigenvalue is flat; `fiberSum_eq_zero_of_ker`: a
  vector killed by `R` has zero sum on every fibre `{(i,u) : u ∈ [a]}`.
* `Equivalent c d`: `w_cd` is flat (`c∼d` when `w_cd` is independent of `u`, an
  equivalence relation).
* `card_equivalent`: every class has exactly `n = k 2^e` columns, by the trace of the fibre average
  in the orthogonal basis `(w_cd)_d` (its trace `n` is the number of `d` equivalent to `c`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate BigOperators

/-- An `if` with a true condition takes its first branch. -/
theorem iteT {α : Sort*} {p : Prop} [Decidable p] (h : p) (x y : α) : (if p then x else y) = x := by
  simp [h]

/-- An `if` with a false condition takes its second branch. -/
theorem iteF {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) (x y : α) : (if p then x else y) = y := by
  simp [h]

/-- Row labels `i = (g, x)` of the weighted cube. -/
abbrev Lab (k e : ℕ) := Fin k × (Fin e → Bool)

variable {k e a : ℕ}

/-! ### The frame `D` and its inverse -/

/-- The inverse table of `D = ⊗ W(ρ_t)`. -/
def frameInv (ρ : Fin e → ℝ) (x y : Fin e → Bool) : ℂ :=
  ∏ t, (if x t = y t then (1 : ℂ) else -(ρ t : ℂ)) / (1 - (ρ t : ℂ) ^ 2)

/-- For `ρ_t ^ 2 ≠ 1`, the frame table times the inverse frame table `frameInv` is the identity. -/
theorem frame_mul_inv (ρ : Fin e → ℝ) (hρ : ∀ t, ρ t ^ 2 ≠ 1) (x z : Fin e → Bool) :
    ∑ y, (frameTable ρ x y : ℂ) * frameInv ρ y z = if x = z then 1 else 0 := by
  have h1 : ∀ t, (1 - (ρ t : ℂ) ^ 2) ≠ 0 := fun t h => hρ t (by exact_mod_cast (sub_eq_zero.mp h).symm)
  have e1 : ∀ y, (frameTable ρ x y : ℂ) * frameInv ρ y z =
      ∏ t, ((if x t = y t then (1 : ℂ) else ρ t) *
        ((if y t = z t then (1 : ℂ) else -(ρ t : ℂ)) / (1 - (ρ t : ℂ) ^ 2))) := by
    intro y
    rw [frameTable, frameInv, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs <;> simp
  simp_rw [e1]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset univ (fun t (b : Bool) =>
    (if x t = b then (1 : ℂ) else ρ t) *
      ((if b = z t then (1 : ℂ) else -(ρ t : ℂ)) / (1 - (ρ t : ℂ) ^ 2)))]
  have e2 : ∀ t, ∑ b : Bool, (if x t = b then (1 : ℂ) else ρ t) *
      ((if b = z t then (1 : ℂ) else -(ρ t : ℂ)) / (1 - (ρ t : ℂ) ^ 2)) =
      if x t = z t then 1 else 0 := by
    intro t
    have := h1 t
    cases hx : x t <;> cases hz : z t <;> simp <;> field_simp <;> ring
  simp_rw [e2]
  by_cases h : x = z
  · subst h; simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (mem_univ t) (by simp [ht])]
    simp [h]

/-- The table `R̃ = I_k ⊗ D` on row labels. -/
def cubeT (ρ : Fin e → ℝ) (i i' : Lab k e) : ℂ :=
  if i.1 = i'.1 then (frameTable ρ i.2 i'.2 : ℂ) else 0

/-- Its inverse. -/
def cubeTInv (ρ : Fin e → ℝ) (i i' : Lab k e) : ℂ :=
  if i.1 = i'.1 then frameInv ρ i.2 i'.2 else 0

/-- For `ρ_t ^ 2 ≠ 1`, the weighted cube table times the inverse table `cubeTInv` is the identity. -/
theorem cubeT_mul_inv (ρ : Fin e → ℝ) (hρ : ∀ t, ρ t ^ 2 ≠ 1) (i i' : Lab k e) :
    ∑ b, cubeT ρ i b * cubeTInv ρ b i' = if i = i' then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [cubeT, cubeTInv]
  rw [Finset.sum_eq_single i.1]
  · simp only [↓reduceIte]
    by_cases hg : i.1 = i'.1
    · simp only [hg, ↓reduceIte]
      rw [frame_mul_inv ρ hρ]
      by_cases hx : i.2 = i'.2
      · simp [hx, Prod.ext hg hx]
      · simp [hx, Prod.ext_iff]
    · simp only [hg, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      simp [Prod.ext_iff, hg]
  · intro g _ hg
    simp [Ne.symm hg]
  · simp

/-- The inverse frame table is symmetric. -/
theorem frameInv_symm (ρ : Fin e → ℝ) (x y : Fin e → Bool) : frameInv ρ x y = frameInv ρ y x := by
  simp only [frameInv]
  exact Finset.prod_congr rfl fun t _ => by simp [eq_comm]

/-- For `ρ_t ^ 2 ≠ 1`, the inverse table `cubeTInv` times the weighted cube table is the identity. -/
theorem cubeTInv_mul (ρ : Fin e → ℝ) (hρ : ∀ t, ρ t ^ 2 ≠ 1) (i i' : Lab k e) :
    ∑ b, cubeTInv ρ i b * cubeT ρ b i' = if i = i' then 1 else 0 := by
  have : ∀ b, cubeTInv ρ i b * cubeT ρ b i' = cubeT ρ i' b * cubeTInv ρ b i := by
    intro b
    rw [mul_comm]
    simp only [cubeT, cubeTInv, frameTable]
    by_cases h1 : b.1 = i'.1 <;> by_cases h2 : i.1 = b.1
    · simp only [h1, h2, ↓reduceIte, frameInv_symm ρ i.2 b.2]
      congr 1
      exact_mod_cast Finset.prod_congr rfl fun t _ => by simp [eq_comm]
    · have h3 : ¬ i.1 = i'.1 := fun h => h2 (h.trans h1.symm)
      simp [h1, h2, h3, Ne.symm h3]
    · have h3 : ¬ i.1 = i'.1 := fun h => h1 (h2.symm.trans h)
      simp [h1, Ne.symm h1, h2, h3, Ne.symm h3]
    · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  simp_rw [this]
  rw [cubeT_mul_inv ρ hρ]
  simp [eq_comm]

/-- The weighted cube table is symmetric. -/
theorem cubeT_symm (ρ : Fin e → ℝ) (i i' : Lab k e) : cubeT ρ i i' = cubeT ρ i' i := by
  simp only [cubeT, frameTable]
  by_cases h : i.1 = i'.1
  · simp only [h, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by simp [eq_comm]
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- The weighted cube table is real. -/
theorem cubeT_conj (ρ : Fin e → ℝ) (i i' : Lab k e) : conj (cubeT ρ i i') = cubeT ρ i i' := by
  simp only [cubeT]
  split_ifs <;> simp

/-! ### The cube on rows -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ)

/-- The weighted cube `R = I_k ⊗ D ⊗ J_a`. -/
def cubeR : Matrix ι ι ℂ := Matrix.of fun r r' => cubeT ρ (lab r).1 (lab r').1

/-- Independence of the coordinate `u`. -/
def Flat (f : ι → ℂ) : Prop := ∀ r r', (lab r).1 = (lab r').1 → f r = f r'

/-- The fibre sum `∑_u f(i, u)`. -/
def fiberSum (f : ι → ℂ) (i : Lab k e) : ℂ := ∑ u, f (lab.symm (i, u))

/-- A sum over rows splits as a sum over labels of the fibre sums. -/
theorem sum_lab (f : ι → ℂ) : ∑ r, f r = ∑ i, fiberSum lab f i := by
  rw [← Equiv.sum_comp lab.symm, Fintype.sum_prod_type]
  rfl

/-- The weighted cube matrix acts on a vector through its fibre sums. -/
theorem cubeR_mulVec (f : ι → ℂ) (r : ι) :
    (cubeR lab ρ *ᵥ f) r = ∑ i, cubeT ρ (lab r).1 i * fiberSum lab f i := by
  simp only [Matrix.mulVec, dotProduct, cubeR, Matrix.of_apply]
  rw [sum_lab lab (fun r' => cubeT ρ (lab r).1 (lab r').1 * f r')]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fiberSum, Equiv.apply_symm_apply, Finset.mul_sum]

/-- The image of the weighted cube matrix is flat on the fibres. -/
theorem flat_cubeR_mulVec (f : ι → ℂ) : Flat lab (cubeR lab ρ *ᵥ f) := by
  intro r r' h
  rw [cubeR_mulVec, cubeR_mulVec, h]

/-- An eigenvector of the weighted cube matrix with nonzero eigenvalue is flat on the fibres. -/
theorem flat_of_eigen {f : ι → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (h : cubeR lab ρ *ᵥ f = μ • f) :
    Flat lab f := by
  intro r r' hr
  have := flat_cubeR_mulVec lab ρ f r r' hr
  rw [h] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hμ this

/-- A vector killed by `R` has zero fibre sums (`D` is invertible). -/
theorem fiberSum_eq_zero_of_ker (hρ : ∀ t, ρ t ^ 2 ≠ 1) {f : ι → ℂ} (h : cubeR lab ρ *ᵥ f = 0)
    (i : Lab k e) : fiberSum lab f i = 0 := by
  rcases isEmpty_or_nonempty (Fin a) with ha | ⟨⟨u⟩⟩
  · simp [fiberSum]
  have hrow : ∀ b : Lab k e, ∑ i', cubeT ρ b i' * fiberSum lab f i' = 0 := by
    intro b
    have := congrFun h (lab.symm (b, u))
    rw [cubeR_mulVec, Equiv.apply_symm_apply] at this
    exact this
  calc fiberSum lab f i = ∑ i', (if i = i' then 1 else 0) * fiberSum lab f i' := by simp
    _ = ∑ i', (∑ b, cubeTInv ρ i b * cubeT ρ b i') * fiberSum lab f i' := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [cubeTInv_mul ρ hρ]
    _ = ∑ b, cubeTInv ρ i b * ∑ i', cubeT ρ b i' * fiberSum lab f i' := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i' _ => ?_
        ring
    _ = 0 := by simp [hrow]

/-! ### Ratio vectors and the column classes -/

variable {K : Matrix ι ι ℂ}

/-- Every ratio vector entry has unit modulus. -/
theorem w_unimodular (hK : K.IsHadamard) (c d r : ι) : conj (w K c d r) * w K c d r = 1 := by
  simp only [w, map_mul, Complex.conj_conj]
  have h1 := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r c
  have h2 := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r d
  linear_combination (conj (K r d) * K r d) * h1 + h2

/-- The ratio vectors of a column are complete, with squared norm `q`. -/
theorem w_complete (hK : K.IsHadamard) [Nonempty ι] (c r r' : ι) :
    ∑ d, w K c d r' * conj (w K c d r) = if r' = r then (Fintype.card ι : ℂ) else 0 := by
  have := congrFun (congrFun (sum_L hK c) r') r
  simp only [Matrix.sum_apply, L, Matrix.of_apply, Matrix.one_apply] at this
  rw [← Finset.mul_sum] at this
  have hq := (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))
  split_ifs at this ⊢ with h
  · field_simp at this; linear_combination this
  · rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (inv_ne_zero hq)
    · exact h'

/-- The ratio vector of a column with itself is constant one. -/
theorem w_self (hK : K.IsHadamard) (c r : ι) : w K c c r = 1 := by
  simp only [w]; exact (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK)) r c

/-- Ratio vectors compose multiplicatively. -/
theorem w_mul (hK : K.IsHadamard) (c d f r : ι) : w K c d r * w K d f r = w K c f r := by
  simp only [w]
  have := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r d
  linear_combination (K r c * conj (K r f)) * this

/-- Exchanging the two columns conjugates the ratio vector. -/
theorem w_swap (c d r : ι) : w K d c r = conj (w K c d r) := by
  simp [w, mul_comm]

/-- The hypothesis that `R` is diagonal in every ratio basis (as `Π X`
is, `piMat_mulVec_w`). -/
def RatioDiagonal (R : Matrix ι ι ℂ) (K : Matrix ι ι ℂ) : Prop :=
  ∀ c d, ∃ μ : ℂ, R *ᵥ w K c d = μ • w K c d

/-- `c ∼ d` (Section 28): `w_cd` does not depend on `u`. -/
def Equivalent (K : Matrix ι ι ℂ) (c d : ι) : Prop := Flat lab (w K c d)

/-- Column equivalence is reflexive. -/
theorem equivalent_refl (hK : K.IsHadamard) (c : ι) : Equivalent lab K c c := by
  intro r r' _; rw [w_self hK, w_self hK]

/-- Column equivalence is symmetric. -/
theorem equivalent_symm {c d : ι} (h : Equivalent lab K c d) : Equivalent lab K d c := by
  intro r r' hr; rw [w_swap c d r, w_swap c d r', h r r' hr]

/-- Column equivalence is transitive. -/
theorem equivalent_trans (hK : K.IsHadamard) {c d f : ι} (h1 : Equivalent lab K c d)
    (h2 : Equivalent lab K d f) : Equivalent lab K c f := by
  intro r r' hr
  rw [← w_mul hK c d f, ← w_mul hK c d f, h1 r r' hr, h2 r r' hr]

/-- For a flat vector, the fibre sum at the label of a row is `a` times its value there. -/
theorem fiberSum_of_flat {f : ι → ℂ} (hf : Flat lab f) (r : ι) :
    fiberSum lab f (lab r).1 = (a : ℂ) * f r := by
  simp only [fiberSum]
  rw [Finset.sum_congr rfl fun u _ => hf (lab.symm ((lab r).1, u)) r (by simp)]
  simp

include lab in
/-- The number of rows is `k 2 ^ e a`. -/
theorem card_eq : Fintype.card ι = k * 2 ^ e * a := by
  rw [Fintype.card_congr lab]; simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]

open scoped Classical in
/-- **Exactly `n` columns in each class** (Lemma 28.8: for fixed `c` the normalized ratios are an
orthonormal basis; fibre averaging `H=P_0/a` fixes the first kind of vector and kills the second, so
its trace `n` counts exactly the `d` equivalent to `c`). The proof reads the trace of the fibre
average `P = (I_k ⊗ I ⊗ J_a)/a` in the orthogonal basis `(w_cd)_d`: a flat `w_cd` contributes one, a
non-flat one is killed by `R`, hence by `P`. -/
theorem card_equivalent (hK : K.IsHadamard) [Nonempty ι] (hρ : ∀ t, ρ t ^ 2 ≠ 1)
    (hfix : RatioDiagonal (cubeR lab ρ) K) (c : ι) :
    (univ.filter fun d => Equivalent lab K c d).card = k * 2 ^ e := by
  classical
  have hq := (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))
  have hcard := card_eq lab
  have ha : (a : ℂ) ≠ 0 := by
    intro h0
    have : a = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hcard
    exact (Fintype.card_pos (α := ι)).ne' hcard
  -- the contribution of one basis vector
  have term : ∀ d, (Fintype.card ι : ℂ)⁻¹ * (a : ℂ)⁻¹ *
      ∑ r, conj (w K c d r) * fiberSum lab (w K c d) (lab r).1 =
      if Equivalent lab K c d then 1 else 0 := by
    intro d
    split_ifs with h
    · simp_rw [fiberSum_of_flat lab h]
      have : ∑ r, conj (w K c d r) * ((a : ℂ) * w K c d r) = (a : ℂ) * Fintype.card ι := by
        simp_rw [show ∀ r, conj (w K c d r) * ((a : ℂ) * w K c d r) = a by
          intro r; rw [mul_left_comm, w_unimodular hK, mul_one]]
        simp [mul_comm]
      rw [this]; field_simp
    · obtain ⟨μ, hμ⟩ := hfix c d
      have h0 : μ = 0 := by
        by_contra hμ0; exact h (flat_of_eigen lab ρ hμ0 hμ)
      rw [h0, zero_smul] at hμ
      simp [fiberSum_eq_zero_of_ker lab ρ hρ hμ]
  have total : ∑ d, (Fintype.card ι : ℂ)⁻¹ * (a : ℂ)⁻¹ *
      ∑ r, conj (w K c d r) * fiberSum lab (w K c d) (lab r).1 = (k * 2 ^ e : ℂ) := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ r, ∑ d, conj (w K c d r) * fiberSum lab (w K c d) (lab r).1 =
        (Fintype.card ι : ℂ) := by
      intro r
      simp only [fiberSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [show ∀ u d, conj (w K c d r) * w K c d (lab.symm ((lab r).1, u)) =
        w K c d (lab.symm ((lab r).1, u)) * conj (w K c d r) from fun _ _ => mul_comm _ _]
      simp_rw [w_complete hK]
      rw [Finset.sum_eq_single (lab r).2]
      · simp
      · intro u _ hu
        have : lab.symm ((lab r).1, u) ≠ r := by
          intro h'
          apply hu
          have := congrArg (fun x => (lab x).2) h'
          simpa using this
        simp [this]
      · simp
    simp_rw [inner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    push_cast
    field_simp
  simp_rw [term] at total
  rw [Finset.sum_boole] at total
  exact_mod_cast total

end SymPlGH.Hardness.Sorted.Channel
