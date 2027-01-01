module

public import SymPlGH.Paper.ThreadStep.Contribution

/-!
# The rule for a shift by a bit vector whose coupling is taken once

Under the hypothesis on the quotients for `I_p ⊗ W_κ ⊗ 1_t̄`, write `κ^z = ∏_i κ_i^{z_i}` for a
bit vector `z` (`kpow`). The number `κ^δ` is *taken once* if `κ^z ≠ κ^δ` for every `z ≠ δ`
(`TakenOnce`); this holds for `δ = 0` and for `δ = 1`.

* `RatioCube.shiftRule`: **Lemma 28.10** at every `δ` such that `κ^δ` is taken once: for each
  class `γ` of columns there are a unimodular `ε_{γ,δ}` on the rows and a sign `σ_{γ,δ}` on `γ`
  with `V_γ((j, s + δ), c) = ε_{γ,δ}(j, s) σ_{γ,δ}(c) V_γ((j, s), c)`.
* `Twist.exists_shift`, `rigid_shift`: the shift by `δ` is a twist of the rows and is rigid
  for the cube table, the two inputs of the computations of a thread.
* `netContr_step_shift`, `contr_trunk_step_shift`, `contr_resplit_step_shift`:
  **Lemma 29.3(iv)**: if `r` and `r'` are duplicates of `a` and `a'` shifted by `δ`, the product
  of the contributions of `c` and `c*`, each summed over the indices of its class, is
  `t' m / t̄` times the contribution of `c` before the step.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ShiftRule

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate BigOperators

variable {k e : ℕ}

/-- `κ^z = ∏_i κ_i^{z_i}`. -/
def kpow (ρ : Fin e → ℝ) (z : Fin e → Bool) : ℝ := ∏ t, if z t then ρ t else 1

/-- The number `κ^δ` is **taken once**: `κ^z ≠ κ^δ` for every `z ≠ δ`. -/
def TakenOnce (ρ : Fin e → ℝ) (δ : Fin e → Bool) : Prop := ∀ z, z ≠ δ → kpow ρ z ≠ kpow ρ δ

/-- The shift of a row label by a bit vector, `(j, s) ↦ (j, s + δ)`. -/
def shift (δ : Fin e → Bool) (i : Lab k e) : Lab k e := (i.1, fun t => xor (i.2 t) (δ t))

theorem shift_shift (δ : Fin e → Bool) (i : Lab k e) : shift δ (shift δ i) = i := by
  simp [shift]

theorem shift_fst (δ : Fin e → Bool) (i : Lab k e) : (shift δ i).1 = i.1 := rfl

theorem shift_ones (i : Lab k e) : shift (fun _ => true) i = anti i := by
  simp [shift, anti]

theorem kpow_pos {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (z : Fin e → Bool) :
    0 < kpow ρ z :=
  Finset.prod_pos fun t _ => by split_ifs <;> [exact (hρ t).1; exact one_pos]

theorem frameTable_eq_kpow (ρ : Fin e → ℝ) (x y : Fin e → Bool) :
    frameTable ρ x y = kpow ρ (fun t => xor (x t) (y t)) := by
  unfold frameTable kpow
  refine Finset.prod_congr rfl fun t _ => ?_
  cases hx : x t <;> cases hy : y t <;> simp [hx, hy]

theorem cubeT_shift (ρ : Fin e → ℝ) (δ : Fin e → Bool) (i : Lab k e) :
    cubeT ρ i (shift δ i) = ((kpow ρ δ : ℝ) : ℂ) := by
  simp only [cubeT, shift, ↓reduceIte, frameTable_eq_kpow]
  congr 2
  funext t
  cases i.2 t <;> cases δ t <;> rfl

/-- The cube table takes the value `κ^δ` at `(i₀, i)` only for `i = i₀ + δ`, when `κ^δ` is taken
once. -/
theorem eq_shift_of_cubeT {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {δ : Fin e → Bool}
    (hδ : TakenOnce ρ δ) {i₀ i : Lab k e} (h : cubeT ρ i₀ i = ((kpow ρ δ : ℝ) : ℂ)) :
    i = shift δ i₀ := by
  simp only [cubeT] at h
  split_ifs at h with hg
  · have hr : kpow ρ (fun t => xor (i₀.2 t) (i.2 t)) = kpow ρ δ := by
      rw [← frameTable_eq_kpow]; exact_mod_cast h
    have hz : (fun t => xor (i₀.2 t) (i.2 t)) = δ := by
      by_contra hne
      exact hδ _ hne hr
    refine Prod.ext hg.symm (funext fun t => ?_)
    have := congrFun hz t
    simp only [shift]
    rw [← this]
    cases i₀.2 t <;> cases i.2 t <;> rfl
  · exfalso
    have : ((kpow ρ δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (kpow_pos hρ δ).ne'
    exact this h.symm

/-- `κ^0 = 1` is taken once. -/
theorem takenOnce_zero {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) :
    TakenOnce ρ (fun _ => false) := by
  intro z hz heq
  have h1 : kpow ρ (fun _ => false) = 1 := by simp [kpow]
  rw [h1] at heq
  obtain ⟨t, ht⟩ : ∃ t, z t = true := by
    by_contra hall
    push Not at hall
    exact hz (funext fun t => by simpa using hall t)
  have hlt : kpow ρ z < ∏ _s : Fin e, (1 : ℝ) := by
    unfold kpow
    refine Finset.prod_lt_prod₀ (fun s _ => ?_) (fun s _ => ?_) ⟨t, Finset.mem_univ t, ?_⟩
    · split_ifs <;> [exact (hρ s).1; exact one_pos]
    · split_ifs <;> [exact (hρ s).2.le; exact le_rfl]
    · rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]; exact (hρ t).2
  simp at hlt
  linarith

/-- `κ^1`, the product of all couplings, is taken once. -/
theorem takenOnce_ones {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) :
    TakenOnce ρ (fun _ => true) := by
  intro z hz heq
  obtain ⟨t, ht⟩ : ∃ t, z t = false := by
    by_contra hall
    push Not at hall
    exact hz (funext fun t => by simpa using hall t)
  have hlt : kpow ρ (fun _ => true) < kpow ρ z := by
    unfold kpow
    refine Finset.prod_lt_prod₀ (fun s _ => ?_) (fun s _ => ?_) ⟨t, Finset.mem_univ t, ?_⟩
    · simp only [↓reduceIte]; exact (hρ s).1
    · simp only [↓reduceIte]; split_ifs <;> [exact le_rfl; exact (hρ s).2.le]
    · simp only [↓reduceIte, ht, Bool.false_eq_true]; exact (hρ t).2
  linarith

/-! ### The shift rule in one class of columns -/

section ClassRule

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ρ : Fin e → ℝ} {C : Finset ι} {V : Lab k e → ι → ℂ} {Λ : ι → ι → ℂ} {a : ℕ}

/-- **The shift rule in one class** (Lemma 28.10): if `κ^δ` is taken once,
`V(i + δ, c) = ε(i) σ(c) V(i, c)` with `σ(c) = ±1` and `|ε(i)| = 1`. -/
theorem classData_shiftRule (D : ClassData ρ C V Λ a) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {δ : Fin e → Bool} (hδ : TakenOnce ρ δ) :
    ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ s : ι → ℂ, (∀ c ∈ C, s c = 1 ∨ s c = -1) ∧
      ∀ i, ∀ c ∈ C, V (shift δ i) c = ε i * s c * V i c := by
  have hn := D.n_ne_zero
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := by
    rw [← Finset.card_pos, D.card]; exact Nat.mul_pos D.k_pos (pow_pos two_pos e)
  let i₀ : Lab k e := (⟨0, D.k_pos⟩, fun _ => false)
  let r : Lab k e → ι → ℂ := fun b c => V (shift δ b) c * conj (V b c)
  have runit : ∀ b c, conj (r b c) * r b c = 1 := by
    intro b c
    simp only [r, map_mul, Complex.conj_conj]
    have h1 := D.unit (shift δ b) c
    have h2 := D.unit' b c
    linear_combination (V b c * conj (V b c)) * h1 + h2
  -- every `r_b` is a multiple of `r_{i₀}` on `C`
  have prop : ∀ b, ∃ κ : ℂ, ∀ c ∈ C, r b c = κ * r i₀ c := by
    intro b
    refine ⟨(((k * 2 ^ e : ℕ) : ℂ))⁻¹ * ∑ c' ∈ C, conj (r i₀ c') * r b c', fun c hc => ?_⟩
    have hcomp := D.complete i₀ (r b) hc
    rw [Finset.sum_eq_single (shift δ i₀)] at hcomp
    · apply mul_left_cancel₀ hn
      rw [hcomp]
      simp only [r]
      field_simp
    · intro i _ hi
      have hz : ∑ c' ∈ C, conj (V i c' * conj (V i₀ c')) * r b c' = 0 := by
        apply D.herm_orth
        intro heq
        rw [cubeT_shift ρ δ b] at heq
        exact hi (eq_shift_of_cubeT hρ hδ heq)
      rw [hz, mul_zero]
    · simp
  choose κ hκ using prop
  let s : ι → ℂ := fun c => r i₀ c * conj (r i₀ c₀)
  refine ⟨fun b => r b c₀, fun b => runit b c₀, s, fun c hc => ?_, fun b c hc => ?_⟩
  · -- `s` is real and unimodular
    have hconj : ∀ c' ∈ C, conj (r i₀ c') = κ (shift δ i₀) * r i₀ c' := by
      intro c' hc'
      have := hκ (shift δ i₀) c' hc'
      simp only [r, shift_shift] at this ⊢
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
  · have hV : V (shift δ b) c = r b c * V b c := by
      simp only [r]
      have := D.unit b c
      linear_combination (V (shift δ b) c) * this.symm
    show V (shift δ b) c = r b c₀ * s c * V b c
    rw [hV, hκ b c hc, hκ b c₀ hc₀]
    simp only [s]
    have := runit i₀ c₀
    linear_combination (κ b * r i₀ c * V b c) * this.symm

end ClassRule

section Cube

variable {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-- **Lemma 28.10 (the opposite rule), at every `δ` such that `κ^δ` is taken once.** Under the
hypothesis on the quotients, for each class `γ` of columns there are a function `ε_{γ,δ}` on the
rows with values of absolute value one and a sign `σ_{γ,δ}` on `γ` such that
`V_γ((j, s + δ), c) = ε_{γ,δ}(j, s) σ_{γ,δ}(c) V_γ((j, s), c)`. -/
theorem RatioCube.shiftRule (R : RatioCube lab ρ K) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {δ : Fin e → Bool} (hδ : TakenOnce ρ δ) (j : R.J) :
    ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ s : ι → ℂ,
      (∀ c, R.cls c = j → s c = 1 ∨ s c = -1) ∧
      ∀ i c, R.cls c = j → R.V j (shift δ i) c = ε i * s c * R.V j i c := by
  obtain ⟨Λ, D⟩ := R.data j
  obtain ⟨ε, hε, s, hs, hV⟩ := classData_shiftRule D hρ hδ
  exact ⟨ε, hε, s, fun c hc => hs c (by simp [hc]), fun i c hc => hV i c (by simp [hc])⟩

/-- The shift by `δ`, with `κ^δ` taken once, is a twist of the rows. -/
theorem Twist.exists_shift (R : RatioCube lab ρ K) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {δ : Fin e → Bool} (hδ : TakenOnce ρ δ) : Nonempty (Thread.Twist R (shift δ)) := by
  choose ε hε s hs hV using fun j => RatioCube.shiftRule R hρ hδ j
  exact ⟨⟨ε, s, hε, hs, hV⟩⟩

/-- The shift by `δ`, with `κ^δ` taken once, is rigid for the cube table. -/
theorem rigid_shift (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {δ : Fin e → Bool} (hδ : TakenOnce ρ δ) :
    Thread.Rigid (k := k) ρ (shift δ) := by
  intro i i₀ j h
  rw [cubeT_shift] at h
  exact eq_shift_of_cubeT hρ hδ h

end Cube

/-! ### One step of a thread at a shift -/

section Step

open SymPlGH.Paper.ThreadStep SymPlGH.Hardness.Sorted.Thread

variable {a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K) [Fintype κ] [DecidableEq κ]

/-- **Lemma 29.3(iv), at a trunk.** If `r` is a duplicate of `a` shifted by `δ` and `r'` a
duplicate of `a'` shifted by `δ`, with `κ^δ` taken once, the product of the contributions of
`c` and of `c*` is `t' m / t̄` times the contribution of `c` before the step. -/
theorem contr_trunk_step_shift (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {δ : Fin e → Bool}
    (hδ : TakenOnce ρ δ) {tw h : ℕ} (hh : 1 ≤ h)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1) (L : ℕ → ι) (cl : κ → R.J)
    {col : κ} {fld : ι → ℂ} {es : List Edge} {f t : Edge} {r r' : ℕ} (fz : Bool)
    (hf : f ∈ es) (ht : t ∈ es.erase f)
    (hr : lbl (lab := lab) L r = shift δ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = shift δ (lbl (lab := lab) L f.1)) :
    partContr R h φ L cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) *
        partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
      ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl (.trunk col fld es) := by
  obtain ⟨T⟩ := Twist.exists_shift R hρ hδ
  exact contr_trunk_step T hh hφ L cl fz hf ht hr hr'

/-- **Lemma 29.3(iv), at a new column vertex split again.** -/
theorem contr_resplit_step_shift (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {δ : Fin e → Bool}
    (hδ : TakenOnce ρ δ) {tw h : ℕ} (hh : 1 ≤ h)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1) (L : ℕ → ι) (cl : κ → R.J)
    {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ} (fz : Bool)
    (hp : HasPair p o₁ o₂ f t) (hcol : ∃ fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄)
    (hr : lbl (lab := lab) L r = shift δ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = shift δ (lbl (lab := lab) L f.1)) :
    partContr R h φ L cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) *
        partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
      ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl p := by
  obtain ⟨T⟩ := Twist.exists_shift R hρ hδ
  exact contr_resplit_step T hh hφ L cl fz hp hcol hr hr'

/-- **Lemma 29.3(iv), for the whole network.** If, for a bit vector `δ` such that `κ^δ` is
taken once, the rows `r` and `r'` of a step are duplicates of `a` and `a'` shifted by `δ`, the
contribution of the network after the step is `t' m / t̄` times that before it. -/
theorem netContr_step_shift (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) {δ : Fin e → Bool}
    (hδ : TakenOnce ρ δ) {tw h : ℕ} (hh : 1 ≤ h)
    {φ : ι → Fin tw → ℂ} (hφ : ∀ c τ, φ c τ ^ h = 1) (L : ℕ → ι) (cl : κ → R.J)
    {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r')
    (hr : lbl (lab := lab) L r = shift δ (lbl (lab := lab) L t.1))
    (hr' : lbl (lab := lab) L r' = shift δ (lbl (lab := lab) L f.1)) :
    netContr R h φ L cl N' = ((tw * (k * 2 ^ e) : ℕ) : ℂ) * netContr R h φ L cl N := by
  obtain ⟨T⟩ := Twist.exists_shift R hρ hδ
  exact netContr_step T hh hφ L cl hs hr hr'

end Step

end SymPlGH.Paper.ShiftRule
