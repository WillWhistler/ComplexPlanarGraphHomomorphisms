module

public import SymPlGH.Paper.Section28AveragedKernel
public import SymPlGH.Hardness.Sorted.PumpExtremes
public import SymPlGH.Hardness.Sorted.PumpCube

/-!
# A pump is on none of the lines (Lemma 29.10)

Lemma 29.10 of the paper. Let `N` be a pump on the row indices of the Hadamard factor that has an
averaged pump: its nonzero diagonal entries are one number `d` and the rows at them have one sum.
Suppose that, for a bijection of the row indices with `[p] × 𝔽₂ᵉ × [t]` and some matrix `W`
indexed by `𝔽₂ᵉ`, a positive multiple of `Φ^∞(N/d)` is `I_p ⊗ W ⊗ J_t`. Then

* (i) the entry of `N` at two row indices `(j, s₁, u₁)` and `(j', s₂, u₂)` does not depend on
  `u₁` and `u₂`;
* (ii) there are a summand `j`, two different bit vectors `s, s'` and `0 < ρ < 1` such that the
  principal submatrix at `s, s'` of `N_j`, the pump read on bit vectors at `j`, is
  `t² d W(ρ)`;

in particular `N_j` has two nonzero entries of different absolute values, and it is of neither
form of Corollary 29.8. Nothing is asked of `W` or of `e`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PumpOffLines

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.FiniteType
open SymPlGH.Paper.AveragedEntries SymPlGH.Paper.AveragedKernel
open Matrix
open scoped ComplexConjugate Matrix ComplexOrder BigOperators

variable {p e t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- The pump read on bit vectors at the summand `j`:
`N_j(s, s') = ∑_{u, u'} N((j, s, u), (j, s', u'))`. -/
def readAt (lab : ι ≃ Lab p e × Fin t) (N : Matrix ι ι ℝ) (j : Fin p) (s s' : Fin e → Bool) : ℝ :=
  ∑ u, ∑ u', N (lab.symm ((j, s), u)) (lab.symm ((j, s'), u'))

/-- **Lemma 29.10.** -/
theorem pump_off_lines_core (hK : K.IsHadamard) [Nonempty ι] (lab : ι ≃ Lab p e × Fin t)
    (N : Matrix ι ι ℝ) (hN : IsPump N) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i, N i i = 0 ∨ N i i = d)
    {b : ℝ} (hrow : ∀ i, N i i = d → ∑ j, N i j = b)
    (W : (Fin e → Bool) → (Fin e → Bool) → ℝ) {c : ℝ} (hc : 0 < c)
    (hav : ∀ r r', (c : ℂ) * piMat hK ((d⁻¹ • N).map (↑)) r r' =
      if (lab r).1.1 = (lab r').1.1 then (W (lab r).1.2 (lab r').1.2 : ℂ) else 0) :
    (∀ r₁ r₂ r₁' r₂', (lab r₁).1 = (lab r₁').1 → (lab r₂).1 = (lab r₂').1 →
        N r₁ r₂ = N r₁' r₂') ∧
      ∃ (j : Fin p) (s s' : Fin e → Bool) (ρ : ℝ), s ≠ s' ∧ 0 < ρ ∧ ρ < 1 ∧
        readAt lab N j s s = (t : ℝ) ^ 2 * d ∧ readAt lab N j s' s' = (t : ℝ) ^ 2 * d ∧
        readAt lab N j s s' = (t : ℝ) ^ 2 * d * ρ ∧ readAt lab N j s' s = (t : ℝ) ^ 2 * d * ρ ∧
        readAt lab N j s s ≠ 0 ∧ readAt lab N j s s' ≠ 0 ∧
        |readAt lab N j s s| ≠ |readAt lab N j s s'| := by
  set Y : Matrix ι ι ℝ := d⁻¹ • N with hY
  have hYn : NormalizedPump Y := normalizedPump_of_isPump hN hd0 hd hrow
  set X := piMat hK (Y.map ((↑) : ℝ → ℂ)) with hX
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hNs : ∀ a a', N a a' = N a' a := fun a a' => symm_of_posSemidef hN.2.1 a a'
  have hYN : ∀ a a', Y a a' = d⁻¹ * N a a' := fun a a' => rfl
  -- (i): rows of `X` at indices with the same summand and bit vector are equal
  have rowsX : ∀ r r', (lab r).1 = (lab r').1 → ∀ b, X r b = X r' b := by
    intro r r' hrr b
    apply mul_left_cancel₀ hcC
    rw [hav, hav, hrr]
  have rowsN : ∀ r r', (lab r).1 = (lab r').1 → ∀ b, N r b = N r' b := by
    intro r r' hrr b
    have := piMat_rows hK Y hYn.psd hYn.nonneg r r' (rowsX r r' hrr) b
    rw [hYN, hYN] at this
    exact mul_left_cancel₀ (inv_ne_zero hd0.ne') this
  have part1 : ∀ r₁ r₂ r₁' r₂', (lab r₁).1 = (lab r₁').1 → (lab r₂).1 = (lab r₂').1 →
      N r₁ r₂ = N r₁' r₂' := by
    intro r₁ r₂ r₁' r₂' h1 h2
    rw [rowsN r₁ r₁' h1 r₂, hNs r₁' r₂, rowsN r₂ r₂' h2 r₁', hNs]
  refine ⟨part1, ?_⟩
  -- an entry strictly between `0` and `d`
  obtain ⟨a, a', hpos, hlt⟩ := hYn.mid
  have hdiag : ∀ x, Y x x = 0 → ∀ y, Y x y = 0 := fun x hx y => row_zero_of_diag hYn.psd hx y
  have haa : Y a a = 1 := by
    rcases hYn.diag a with h | h
    · exact absurd (hdiag a h a') hpos.ne'
    · exact h
  have ha'a' : Y a' a' = 1 := by
    rcases hYn.diag a' with h | h
    · have := hdiag a' h a
      rw [symm_of_posSemidef hYn.psd a' a] at this
      exact absurd this hpos.ne'
    · exact h
  -- `a` and `a'` lie in one summand
  have hXpos : 0 < X a a' := by
    refine piMat_pos hK _ (fun s s' => by simp [hYn.nonneg s s']) ?_
    simp only [Matrix.map_apply]
    exact_mod_cast hpos
  have hsum : (lab a).1.1 = (lab a').1.1 := by
    by_contra hne
    have h := hav a a'
    rw [if_neg hne] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact hcC h0
    · exact hXpos.ne' h0
  set j := (lab a).1.1
  set s := (lab a).1.2
  set s' := (lab a').1.2
  have hla : (lab a).1 = (j, s) := rfl
  have hla' : (lab a').1 = (j, s') := Prod.ext hsum.symm rfl
  set u₀ : Fin t := (lab a).2
  -- the reading at `j` is `t²` times one entry
  have read : ∀ x y, (∀ u u', N (lab.symm ((j, x), u)) (lab.symm ((j, y), u')) =
      N (lab.symm ((j, x), u₀)) (lab.symm ((j, y), u₀))) →
      readAt lab N j x y = (t : ℝ) ^ 2 * N (lab.symm ((j, x), u₀)) (lab.symm ((j, y), u₀)) := by
    intro x y h
    simp only [readAt, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hconst : ∀ x y u u', N (lab.symm ((j, x), u)) (lab.symm ((j, y), u')) =
      N (lab.symm ((j, x), u₀)) (lab.symm ((j, y), u₀)) := fun x y u u' =>
    part1 _ _ _ _ (by simp) (by simp)
  have ha_eq : ∀ x, N (lab.symm ((j, s), u₀)) x = N a x := fun x =>
    rowsN _ _ (by simp [hla]) x
  have hNaa : N a a = d := by
    have := haa; rw [hYN] at this; field_simp at this; linarith
  have hNa'a' : N a' a' = d := by
    have := ha'a'; rw [hYN] at this; field_simp at this; linarith
  have e1 : N (lab.symm ((j, s), u₀)) (lab.symm ((j, s), u₀)) = d := by
    rw [part1 _ _ a a (by simp [hla]) (by simp [hla]), hNaa]
  have e2 : N (lab.symm ((j, s'), u₀)) (lab.symm ((j, s'), u₀)) = d := by
    rw [part1 _ _ a' a' (by simp [hla']) (by simp [hla']), hNa'a']
  have e3 : N (lab.symm ((j, s), u₀)) (lab.symm ((j, s'), u₀)) = N a a' :=
    part1 _ _ a a' (by simp [hla]) (by simp [hla'])
  have e4 : N (lab.symm ((j, s'), u₀)) (lab.symm ((j, s), u₀)) = N a a' := by
    rw [part1 _ _ a' a (by simp [hla']) (by simp [hla]), hNs]
  set ρ := Y a a'
  have hNρ : N a a' = d * ρ := by
    simp only [ρ, hYN]; field_simp
  have hss : s ≠ s' := by
    intro hs
    have : (lab a).1 = (lab a').1 := by rw [hla, hla', hs]
    have h := part1 a a a a' rfl this
    rw [hNaa, hNρ] at h
    have : ρ = 1 := by
      have := mul_left_cancel₀ hd0.ne' (h.symm.trans (mul_one d).symm)
      exact this
    exact absurd this hlt.ne
  have ht : (0 : ℝ) < t := by
    have := (lab a).2.pos
    exact_mod_cast this
  refine ⟨j, s, s', ρ, hss, hpos, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read s s (hconst s s), e1]
  · rw [read s' s' (hconst s' s'), e2]
  · rw [read s s' (hconst s s'), e3, hNρ]; ring
  · rw [read s' s (hconst s' s), e4, hNρ]; ring
  · rw [read s s (hconst s s), e1]; positivity
  · rw [read s s' (hconst s s'), e3, hNρ]; have := hpos; positivity
  · rw [read s s (hconst s s), e1, read s s' (hconst s s'), e3, hNρ]
    rw [abs_of_pos (by positivity), abs_of_pos (by have := hpos; positivity)]
    intro h
    have : ρ = 1 := by
      have h' : (t : ℝ) ^ 2 * d * 1 = (t : ℝ) ^ 2 * d * ρ := by linarith
      exact (mul_left_cancel₀ (by positivity) h').symm
    exact hlt.ne this

/-- The nonzero entries of a matrix of either form of Corollary 29.8 have one absolute value. -/
theorem abs_eq_of_lines {e : ℕ} (G : (Fin e → Bool) → (Fin e → Bool) → ℂ)
    (h : (∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
        G x y = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
      (∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
        G x y = c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0)))) :
    ∀ x y x' y', G x y ≠ 0 → G x' y' ≠ 0 → ‖G x y‖ = ‖G x' y'‖ := by
  have hchi : ∀ b x : Bool, ‖(chi b x : ℂ)‖ = 1 := fun b x => by
    unfold chi; split_ifs <;> simp
  rcases h with ⟨c, β, β', hG⟩ | ⟨c, β, s, hG⟩
  · intro x y x' y' _ _
    rw [hG, hG, norm_mul, norm_mul, norm_prod, norm_prod]
    simp [norm_mul, hchi]
  · intro x y x' y' h1 h2
    rw [hG] at h1 h2 ⊢
    rw [hG, norm_mul, norm_mul, norm_prod, norm_prod]
    have hone : ∀ x y : Fin e → Bool, c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then (1 : ℂ) else 0)) ≠ 0 →
        ∏ i, ‖chi (β i) (x i) * (if y i = xor (x i) (s i) then (1 : ℂ) else 0)‖ = 1 := by
      intro x y hxy
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : (if y i = xor (x i) (s i) then (1 : ℂ) else 0) ≠ 0 := by
        intro h0
        apply hxy
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, mul_zero]), mul_zero]
      rw [norm_mul, hchi]
      split_ifs with hh
      · simp
      · exact absurd (if_neg hh) hi
    rw [hone x y h1, hone x' y' h2]

/-- **Lemma 29.10, last sentence**: the pump read at the summand of (ii) is of neither form of
Corollary 29.8. -/
theorem pump_off_lines_forms (hK : K.IsHadamard) [Nonempty ι] (lab : ι ≃ Lab p e × Fin t)
    (N : Matrix ι ι ℝ) (hN : IsPump N) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i, N i i = 0 ∨ N i i = d)
    {b : ℝ} (hrow : ∀ i, N i i = d → ∑ j, N i j = b)
    (W : (Fin e → Bool) → (Fin e → Bool) → ℝ) {c : ℝ} (hc : 0 < c)
    (hav : ∀ r r', (c : ℂ) * piMat hK ((d⁻¹ • N).map (↑)) r r' =
      if (lab r).1.1 = (lab r').1.1 then (W (lab r).1.2 (lab r').1.2 : ℂ) else 0) :
    ∃ j : Fin p, ¬ ((∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
        (readAt lab N j x y : ℂ) = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
      (∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
        (readAt lab N j x y : ℂ) =
          c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0)))) := by
  obtain ⟨-, j, s, s', ρ, -, -, -, -, -, -, -, h1, h2, h3⟩ :=
    pump_off_lines_core hK lab N hN hd0 hd hrow W hc hav
  refine ⟨j, fun hforms => h3 ?_⟩
  have := abs_eq_of_lines (fun x y => (readAt lab N j x y : ℂ)) hforms s s s s'
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  simpa [Complex.norm_real] using this

end SymPlGH.Paper.PumpOffLines
