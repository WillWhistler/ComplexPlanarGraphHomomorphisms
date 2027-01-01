module

public import SymPlGH.Hardness.Sorted.PumpCube

/-!
# Row ratios in one column class: the pairing and the antipode

Lemmas 28.8, 28.9 and 28.10, up to the
antipode identity. One column class is a set `C` of `n = k 2^e` columns
with a unimodular table `V(i, c)` (`i ∈ Lab k e`, `c ∈ C`) whose columns
and rows are orthogonal (`V_j^* V_j = n I`), and with the eigenvalues
`Λ(c,c')` of the cube on the ratio vectors `y_cc'(i) = V(i,c) conj V(i,c')`
(`ClassData`; the eigenvalue equation carries the factor `a` from the
summed coordinate `u`).

* `ClassData.lam_conj`, `lam_real`, `lam_symm`: `Λ` is real symmetric
  ("This matrix is real symmetric").
* `ClassData.lam_ratio`: `Λ r_ii' = a n R̃(i',i) r_ii'` for
  `r_ii'(c) = V(i,c) conj V(i',c)`.
* `ClassData.pairing`: **the ratio pairing**. `∑_c r_{i₁i₂}(c) r_{i₃i₄}(c)
  = 0` unless `R̃(i₂,i₁) = R̃(i₄,i₃)`; within blocks this is equality of the
  weights of the bit differences.
* `ClassData.antipode`: **the antipode identity**
  `V(S i, c) = ε(i) s(c) V(i, c)` with `s(c) = ±1` and unimodular `ε(i)`,
  `S(g,x) = (g, x + 1)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate BigOperators

variable {k e : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The antipode `S(g, x) = (g, x + 1)`. -/
def anti (i : Lab k e) : Lab k e := (i.1, fun t => !i.2 t)

/-- The antipode is an involution. -/
theorem anti_anti (i : Lab k e) : anti (anti i) = i := by
  simp [anti]


/-- The cube table attains the full product `∏ ρ_t` only at the antipode
(the eigenvalue `n ∏ ρ_i` occurs exactly once, at `i = S i'`; the other
blocks give zero and every proper subproduct is strictly larger). -/
theorem eq_anti_of_cubeT {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {i₀ i : Lab k e}
    (h : cubeT ρ i₀ i = ((∏ t, ρ t : ℝ) : ℂ)) : i = anti i₀ := by
  have hpos : 0 < ∏ t, ρ t := Finset.prod_pos fun t _ => (hρ t).1
  simp only [cubeT] at h
  split_ifs at h with hg
  · have hr : frameTable ρ i₀.2 i.2 = ∏ t, ρ t := by exact_mod_cast h
    have hall : ∀ t, i.2 t = !i₀.2 t := by
      intro t
      by_contra ht
      have heq : i₀.2 t = i.2 t := by cases h1 : i₀.2 t <;> cases h2 : i.2 t <;> simp_all
      have hlt : ∏ t, ρ t < frameTable ρ i₀.2 i.2 := by
        unfold frameTable
        refine Finset.prod_lt_prod₀ (fun t _ => (hρ t).1) (fun t' _ => ?_) ⟨t, mem_univ t, ?_⟩
        · split_ifs
          · exact (hρ t').2.le
          · exact le_rfl
        · rw [iteT heq]; exact (hρ t).2
      linarith
    exact Prod.ext hg.symm (funext hall)
  · exfalso
    have : ((∏ t, ρ t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact this h.symm

/-- The weighted cube table at a label and its antipode is `∏ ρ_t`. -/
theorem cubeT_anti (ρ : Fin e → ℝ) (i : Lab k e) : cubeT ρ i (anti i) = ((∏ t, ρ t : ℝ) : ℂ) := by
  simp only [cubeT, anti, ↓reduceIte, frameTable]
  push_cast
  refine Finset.prod_congr rfl fun t _ => ?_
  have : i.2 t ≠ !i.2 t := by cases i.2 t <;> decide
  simp [this]

/-- The data of one column class (Section 28). -/
structure ClassData (ρ : Fin e → ℝ) (C : Finset ι) (V : Lab k e → ι → ℂ) (Λ : ι → ι → ℂ)
    (a : ℕ) : Prop where
  k_pos : 0 < k
  a_pos : 0 < a
  unit : ∀ i c, conj (V i c) * V i c = 1
  card : C.card = k * 2 ^ e
  orth_col : ∀ c ∈ C, ∀ c' ∈ C,
    ∑ i, conj (V i c) * V i c' = if c = c' then ((k * 2 ^ e : ℕ) : ℂ) else 0
  orth_row : ∀ i i', ∑ c ∈ C, V i c * conj (V i' c) = if i = i' then ((k * 2 ^ e : ℕ) : ℂ) else 0
  eig : ∀ c ∈ C, ∀ c' ∈ C, ∀ i,
    Λ c c' * (V i c * conj (V i c')) = a * ∑ b, cubeT ρ i b * (V b c * conj (V b c'))

namespace ClassData

variable {ρ : Fin e → ℝ} {C : Finset ι} {V : Lab k e → ι → ℂ} {Λ : ι → ι → ℂ} {a : ℕ}
  (D : ClassData ρ C V Λ a)
include D

/-- Every ratio entry has unit modulus. -/
theorem unit' (i : Lab k e) (c : ι) : V i c * conj (V i c) = 1 := by
  rw [mul_comm]; exact D.unit i c

/-- The class size `k 2 ^ e` is nonzero. -/
theorem n_ne_zero : ((k * 2 ^ e : ℕ) : ℂ) ≠ 0 := by
  have : 0 < k * 2 ^ e := Nat.mul_pos D.k_pos (pow_pos two_pos e)
  exact_mod_cast this.ne'

/-- The class width `a` is nonzero. -/
theorem a_ne_zero : (a : ℂ) ≠ 0 := by exact_mod_cast D.a_pos.ne'

/-- Within a column class, `Λ` is conjugate symmetric. -/
theorem lam_conj {c c' : ι} (hc : c ∈ C) (hc' : c' ∈ C) : Λ c' c = conj (Λ c c') := by
  obtain ⟨i⟩ : Nonempty (Lab k e) := ⟨(⟨0, D.k_pos⟩, fun _ => false)⟩
  have h1 := D.eig c hc c' hc' i
  have h2 := D.eig c' hc' c hc i
  have h3 := congrArg conj h1
  simp only [map_mul, map_sum, Complex.conj_conj, cubeT_conj, Complex.conj_natCast] at h3
  -- `conj y_cc' = y_c'c`
  have e1 : ∀ b, conj (V b c) * V b c' = V b c' * conj (V b c) := fun b => mul_comm _ _
  simp_rw [e1] at h3
  rw [← h3] at h2
  have hy : V i c' * conj (V i c) ≠ 0 := by
    intro h0
    have := D.unit' i c'
    have h4 : V i c' * conj (V i c) * (V i c * conj (V i c')) = 0 := by rw [h0, zero_mul]
    have h5 : V i c' * conj (V i c) * (V i c * conj (V i c')) = 1 := by
      have := D.unit i c
      linear_combination (V i c' * conj (V i c')) * this + D.unit' i c'
    rw [h4] at h5; exact zero_ne_one h5
  exact mul_right_cancel₀ hy h2

/-- Within a column class, `Λ` is real. -/
theorem lam_real {c c' : ι} (hc : c ∈ C) (hc' : c' ∈ C) : conj (Λ c c') = Λ c c' := by
  -- `Λ n = a ∑_{i,b} conj y(i) R̃(i,b) y(b)`, a real quadratic form
  have hsum : Λ c c' * ((k * 2 ^ e : ℕ) : ℂ) =
      a * ∑ i, ∑ b, conj (V i c * conj (V i c')) * cubeT ρ i b * (V b c * conj (V b c')) := by
    have : ∀ i, conj (V i c * conj (V i c')) * (Λ c c' * (V i c * conj (V i c'))) = Λ c c' := by
      intro i
      simp only [map_mul, Complex.conj_conj]
      have h1 := D.unit i c
      have h2 := D.unit' i c'
      linear_combination (Λ c c' * (V i c' * conj (V i c'))) * h1 + Λ c c' * h2
    calc Λ c c' * ((k * 2 ^ e : ℕ) : ℂ) = ∑ _i : Lab k e, Λ c c' := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, mul_comm]
      _ = ∑ i, conj (V i c * conj (V i c')) * (Λ c c' * (V i c * conj (V i c'))) := by
          simp_rw [this]
      _ = _ := by
          simp_rw [D.eig c hc c' hc', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  have hQ : conj (∑ i, ∑ b, conj (V i c * conj (V i c')) * cubeT ρ i b * (V b c * conj (V b c'))) =
      ∑ i, ∑ b, conj (V i c * conj (V i c')) * cubeT ρ i b * (V b c * conj (V b c')) := by
    simp only [map_sum, map_mul, Complex.conj_conj, cubeT_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [cubeT_symm]; ring
  have hn := D.n_ne_zero
  have := congrArg conj hsum
  rw [map_mul, map_mul, Complex.conj_natCast, Complex.conj_natCast, hQ, ← hsum] at this
  exact mul_right_cancel₀ hn this

/-- Within a column class, `Λ` is symmetric. -/
theorem lam_symm {c c' : ι} (hc : c ∈ C) (hc' : c' ∈ C) : Λ c' c = Λ c c' := by
  rw [D.lam_conj hc hc', D.lam_real hc hc']

/-- **`Λ r_ii' = a n R̃(i',i) r_ii'`** (Lemma 28.9). -/
theorem lam_ratio (i i' : Lab k e) {c : ι} (hc : c ∈ C) :
    ∑ c' ∈ C, Λ c c' * (V i c' * conj (V i' c')) =
      a * ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i' i * (V i c * conj (V i' c)) := by
  have hl : ∀ c' ∈ C, Λ c c' =
      a * ∑ b, cubeT ρ i' b * (V b c * conj (V b c')) * (conj (V i' c) * V i' c') := by
    intro c' hc'
    have h := D.eig c hc c' hc' i'
    have hu : (V i' c * conj (V i' c')) * (conj (V i' c) * V i' c') = 1 := by
      have h1 := D.unit i' c
      have h2 := D.unit' i' c'
      linear_combination (V i' c' * conj (V i' c')) * h1 + h2
    calc Λ c c' = Λ c c' * ((V i' c * conj (V i' c')) * (conj (V i' c) * V i' c')) := by
          rw [hu, mul_one]
      _ = _ := by
          rw [← mul_assoc, h, mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun c' hc' => by rw [hl c' hc']]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner : ∀ b, ∑ c' ∈ C, ↑a * (cubeT ρ i' b * (V b c * conj (V b c')) *
      (conj (V i' c) * V i' c')) * (V i c' * conj (V i' c')) =
      a * cubeT ρ i' b * V b c * conj (V i' c) * ∑ c' ∈ C, V i c' * conj (V b c') := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have := D.unit i' c'
    linear_combination (↑a * cubeT ρ i' b * V b c * conj (V i' c) * V i c' * conj (V b c')) * this
  simp_rw [inner, D.orth_row]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **The ratio pairing** (Lemma 28.9: the bilinear pairing of two such
vectors from within blocks is zero unless their bit differences have
equal weight). -/
theorem pairing {i₁ i₂ i₃ i₄ : Lab k e} (hne : cubeT ρ i₂ i₁ ≠ cubeT ρ i₄ i₃) :
    ∑ c ∈ C, V i₁ c * conj (V i₂ c) * V i₃ c * conj (V i₄ c) = 0 := by
  set f : ι → ℂ := fun c => V i₁ c * conj (V i₂ c)
  set g : ι → ℂ := fun c => V i₃ c * conj (V i₄ c)
  have h1 : ∑ c ∈ C, (∑ c' ∈ C, Λ c c' * f c') * g c =
      a * ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i₂ i₁ * ∑ c ∈ C, f c * g c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [D.lam_ratio i₁ i₂ hc]
    simp only [f]; ring
  have h2 : ∑ c ∈ C, (∑ c' ∈ C, Λ c c' * f c') * g c =
      a * ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i₄ i₃ * ∑ c ∈ C, f c * g c := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have := D.lam_ratio i₃ i₄ hc'
    rw [Finset.sum_congr rfl fun c hc => show Λ c c' * f c' * g c = f c' * (Λ c' c * g c) by
      rw [D.lam_symm hc' hc]; ring, ← Finset.mul_sum, this]
    ring
  have h3 : (a * ((k * 2 ^ e : ℕ) : ℂ)) * (cubeT ρ i₂ i₁ - cubeT ρ i₄ i₃) *
      ∑ c ∈ C, f c * g c = 0 := by
    linear_combination h2 - h1
  rcases mul_eq_zero.mp h3 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero D.a_ne_zero D.n_ne_zero)
    · exact absurd (sub_eq_zero.mp h) hne
  · rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [f, g]; ring

/-- Completeness of the ratio vectors `r_{i i₀}` (from `V_j^* V_j = n I`). -/
theorem complete (i₀ : Lab k e) (f : ι → ℂ) {c : ι} (hc : c ∈ C) :
    ((k * 2 ^ e : ℕ) : ℂ) * f c = ∑ i, V i c * conj (V i₀ c) *
      ∑ c' ∈ C, conj (V i c' * conj (V i₀ c')) * f c' := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ c' ∈ C, ∑ i, V i c * conj (V i₀ c) * (conj (V i c' * conj (V i₀ c')) * f c') =
      conj (V i₀ c) * V i₀ c' * f c' * ∑ i, conj (V i c') * V i c := by
    intro c' _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, Complex.conj_conj]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_eq_single c]
  · rw [D.orth_col c hc c hc, iteT rfl, D.unit i₀ c]; ring
  · intro c' hc' hne
    rw [D.orth_col c' hc' c hc, iteF hne, mul_zero]
  · intro h; exact absurd hc h

/-- Orthogonality of eigenvectors of `Λ` for different eigenvalues, in the
Hermitian pairing. -/
theorem herm_orth {i₁ i₂ i₃ i₄ : Lab k e} (hne : cubeT ρ i₂ i₁ ≠ cubeT ρ i₄ i₃) :
    ∑ c ∈ C, conj (V i₁ c * conj (V i₂ c)) * (V i₃ c * conj (V i₄ c)) = 0 := by
  set f : ι → ℂ := fun c => V i₁ c * conj (V i₂ c)
  set g : ι → ℂ := fun c => V i₃ c * conj (V i₄ c)
  have hT : conj (cubeT ρ i₂ i₁) = cubeT ρ i₂ i₁ := cubeT_conj ρ i₂ i₁
  have h1 : ∑ c ∈ C, conj (∑ c' ∈ C, Λ c c' * f c') * g c =
      a * ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i₂ i₁ * ∑ c ∈ C, conj (f c) * g c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [D.lam_ratio i₁ i₂ hc]
    simp only [map_mul, Complex.conj_natCast, hT, f]; ring
  have h2 : ∑ c ∈ C, conj (∑ c' ∈ C, Λ c c' * f c') * g c =
      a * ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i₄ i₃ * ∑ c ∈ C, conj (f c) * g c := by
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have := D.lam_ratio i₃ i₄ hc'
    rw [Finset.sum_congr rfl fun c hc => show conj (Λ c c' * f c') * g c =
        conj (f c') * (Λ c' c * g c) by
      rw [map_mul, D.lam_real hc hc', D.lam_symm hc hc']; ring, ← Finset.mul_sum, this]
    ring
  have h3 : (a * ((k * 2 ^ e : ℕ) : ℂ)) * (cubeT ρ i₂ i₁ - cubeT ρ i₄ i₃) *
      ∑ c ∈ C, conj (f c) * g c = 0 := by
    linear_combination h2 - h1
  rcases mul_eq_zero.mp h3 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero D.a_ne_zero D.n_ne_zero)
    · exact absurd (sub_eq_zero.mp h) hne
  · exact h

/-- **The antipode identity** (Section 28): `V(S i, c) = ε(i) s(c) V(i, c)`
with `s(c) = ±1` and `|ε(i)| = 1`. -/
theorem antipode (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) :
    ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ s : ι → ℂ, (∀ c ∈ C, s c = 1 ∨ s c = -1) ∧
      ∀ i, ∀ c ∈ C, V (anti i) c = ε i * s c * V i c := by
  have hn := D.n_ne_zero
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := by
    rw [← Finset.card_pos, D.card]; exact Nat.mul_pos D.k_pos (pow_pos two_pos e)
  let i₀ : Lab k e := (⟨0, D.k_pos⟩, fun _ => false)
  let r : Lab k e → ι → ℂ := fun b c => V (anti b) c * conj (V b c)
  have runit : ∀ b c, conj (r b c) * r b c = 1 := by
    intro b c
    simp only [r, map_mul, Complex.conj_conj]
    have h1 := D.unit (anti b) c
    have h2 := D.unit' b c
    linear_combination (V b c * conj (V b c)) * h1 + h2
  -- every `r_b` is a multiple of `r_{i₀}` on `C`
  have prop : ∀ b, ∃ κ : ℂ, ∀ c ∈ C, r b c = κ * r i₀ c := by
    intro b
    refine ⟨(((k * 2 ^ e : ℕ) : ℂ))⁻¹ * ∑ c' ∈ C, conj (r i₀ c') * r b c', fun c hc => ?_⟩
    have hcomp := D.complete i₀ (r b) hc
    rw [Finset.sum_eq_single (anti i₀)] at hcomp
    · apply mul_left_cancel₀ hn
      rw [hcomp]
      simp only [r]
      field_simp
    · intro i _ hi
      have hz : ∑ c' ∈ C, conj (V i c' * conj (V i₀ c')) * r b c' = 0 := by
        apply D.herm_orth
        intro heq
        rw [show cubeT ρ b (anti b) = ((∏ t, ρ t : ℝ) : ℂ) from cubeT_anti ρ b] at heq
        exact hi (eq_anti_of_cubeT hρ heq)
      rw [hz, mul_zero]
    · simp
  choose κ hκ using prop
  let s : ι → ℂ := fun c => r i₀ c * conj (r i₀ c₀)
  refine ⟨fun b => r b c₀, fun b => runit b c₀, s, fun c hc => ?_, fun b c hc => ?_⟩
  · -- `s` is real and unimodular
    have hconj : ∀ c' ∈ C, conj (r i₀ c') = κ (anti i₀) * r i₀ c' := by
      intro c' hc'
      have := hκ (anti i₀) c' hc'
      simp only [r, anti_anti] at this ⊢
      rw [map_mul, Complex.conj_conj, mul_comm]
      exact this
    have hreal : conj (s c) = s c := by
      have h0 := hconj c₀ hc₀
      have h1 := hconj c hc
      simp only [s, map_mul, Complex.conj_conj]
      rw [h1, h0]; ring
    have hunit : s c * s c = 1 := by
      have : conj (s c) * s c = 1 := by
        simp only [s, map_mul, Complex.conj_conj]
        have h1 := runit i₀ c
        have h2 := runit i₀ c₀
        linear_combination (conj (r i₀ c₀) * r i₀ c₀) * h1 + h2
      rwa [hreal] at this
    have : (s c - 1) * (s c + 1) = 0 := by linear_combination hunit
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · have hV : V (anti b) c = r b c * V b c := by
      simp only [r]
      have := D.unit b c
      linear_combination (V (anti b) c) * this.symm
    show V (anti b) c = r b c₀ * s c * V b c
    rw [hV, hκ b c hc, hκ b c₀ hc₀]
    simp only [s]
    have := runit i₀ c₀
    linear_combination (κ b * r i₀ c * V b c) * this.symm

end ClassData

end SymPlGH.Hardness.Sorted.Channel
