module

public import SymPlGH.Paper.TwistedQuad

/-!
# `Q_g` and `Q_0` at the complete graph `K₆`

At `r = 4` and `g = k₁k₂k₃k₄`, the values of `Q_g` and `Q_0` on `K₆` are `2^35 · 197` and `2^44`.
So the planar equality of the values does not extend to `K₆`, which is therefore not plane.

On `K₆` a vector of bits is harmonic exactly when its sum vanishes. Write the coordinates of a
labelling `k` by harmonic coordinates as `y₁, …, y₄` and `⟨·, ·⟩` for the standard inner product
on `𝔽₂⁶`. The number of edges cut by all four `yᵢ` is, modulo two,
`⟨y₁, y₂⟩⟨y₃, y₄⟩ + ⟨y₁, y₃⟩⟨y₂, y₄⟩ + ⟨y₁, y₄⟩⟨y₂, y₃⟩`: summing over the pairs of vertices,
each product of four differences splits into products of the column sums of monomials, and the
sums of single coordinates vanish. The vectors of even weight are `s·𝟙 + x₁ u₁ + ⋯ + x₄ u₄` with
`u₁ = e₁ + e₂`, `u₂ = e₂ + e₃`, `u₃ = e₄ + e₅`, `u₄ = e₅ + e₆`, and the inner product reads
`ω(x, x') = x₁x₂' + x₂x₁' + x₃x₄' + x₄x₃'`. The sign is then linear in `x` of the fourth vector,
so the sum over it is `16` or `0`, and what remains is the number `1576` of triples of vectors of
`𝔽₂⁴` with `ω(x₂, x₃) x₁ + ω(x₁, x₃) x₂ + ω(x₁, x₂) x₃ = 0`, a finite computation.
-/

@[expose] public section

namespace SymPlGH.Paper

open Finset TwistedQuad PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight

/-- **The complete graph `K₆`**, with its fifteen edges `uv`, `u < v`. -/
def completeGraphSix : MultiGraph (Fin 6) (Fin 15) where
  src := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4]
  dst := ![1, 2, 3, 4, 5, 2, 3, 4, 5, 3, 4, 5, 4, 5, 5]

/-- The monomial `k₁k₂k₃k₄` on `𝔽₂⁴`. -/
def quarticMonomial : (Fin 4 → ZMod 2) → ZMod 2 := fun w => w 0 * w 1 * w 2 * w 3

namespace TwistedQuad

theorem laplacian_completeGraphSix (y : Fin 6 → ZMod 2) (v : Fin 6) :
    laplacian completeGraphSix y v = ∑ u, y u := by
  fin_cases v <;>
    simp [laplacian, ends, completeGraphSix, Fin.sum_univ_succ] <;> ring_nf <;> reduce_mod_char

theorem isHarmonic_completeGraphSix_iff (y : Fin 6 → ZMod 2) :
    IsHarmonic completeGraphSix y ↔ ∑ u, y u = 0 := by
  constructor
  · intro h
    have := congrFun h 0
    rwa [laplacian_completeGraphSix] at this
  · intro h
    funext v
    rw [laplacian_completeGraphSix, h]
    rfl

/-- The vectors of even weight in `𝔽₂⁶`: `s·𝟙 + x₁(e₁ + e₂) + x₂(e₂ + e₃) + x₃(e₄ + e₅) +
x₄(e₅ + e₆)`. -/
def evenParam (p : ZMod 2 × (Fin 4 → ZMod 2)) : Fin 6 → ZMod 2 :=
  ![p.1 + p.2 0, p.1 + p.2 0 + p.2 1, p.1 + p.2 1, p.1 + p.2 2, p.1 + p.2 2 + p.2 3, p.1 + p.2 3]

/-- The form `ω(x, x') = x₁x₂' + x₂x₁' + x₃x₄' + x₄x₃'` on `𝔽₂⁴`. -/
def sympForm (x x' : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x' 1 + x 1 * x' 0 + x 2 * x' 3 + x 3 * x' 2

theorem sum_evenParam (p : ZMod 2 × (Fin 4 → ZMod 2)) : ∑ u, evenParam p u = 0 := by
  simp [evenParam, Fin.sum_univ_succ]
  ring_nf
  reduce_mod_char

theorem sum_evenParam_mul (p q : ZMod 2 × (Fin 4 → ZMod 2)) :
    ∑ u, evenParam p u * evenParam q u = sympForm p.2 q.2 := by
  rw [← sub_eq_zero]
  simp [evenParam, sympForm, Fin.sum_univ_succ]
  ring_nf
  reduce_mod_char

/-- The harmonic vectors of `K₆`, parametrised by `𝔽₂ × 𝔽₂⁴`. -/
def harmonicEquiv : {y : Fin 6 → ZMod 2 // IsHarmonic completeGraphSix y} ≃
    ZMod 2 × (Fin 4 → ZMod 2) where
  toFun y := (y.1 0 + y.1 1 + y.1 2,
    ![y.1 1 + y.1 2, y.1 0 + y.1 1, y.1 0 + y.1 1 + y.1 2 + y.1 3, y.1 0 + y.1 1 + y.1 2 + y.1 5])
  invFun p := ⟨evenParam p, (isHarmonic_completeGraphSix_iff _).mpr (sum_evenParam p)⟩
  left_inv y := by
    obtain ⟨y, hy⟩ := y
    have hs := (isHarmonic_completeGraphSix_iff y).mp hy
    rw [Fin.sum_univ_six] at hs
    apply Subtype.ext
    funext u
    fin_cases u <;> simp [evenParam] <;> ring_nf <;> reduce_mod_char
    · linear_combination (norm := skip) hs
      ring_nf
      reduce_mod_char
  right_inv p := by
    obtain ⟨s, x⟩ := p
    ext i
    · simp [evenParam]; ring_nf; reduce_mod_char
    · fin_cases i <;> simp [evenParam] <;> ring_nf <;> reduce_mod_char

/-- The labellings of `K₆` by harmonic coordinates in `𝔽₂⁴`, parametrised by four points of
`𝔽₂ × 𝔽₂⁴`. -/
def harmonicLabelEquiv :
    {k : Fin 6 → Fin 4 → ZMod 2 // ∀ i, IsHarmonic completeGraphSix (fun v => k v i)} ≃
      (ZMod 2 × (Fin 4 → ZMod 2)) × (ZMod 2 × (Fin 4 → ZMod 2)) ×
        (ZMod 2 × (Fin 4 → ZMod 2)) × (ZMod 2 × (Fin 4 → ZMod 2)) where
  toFun k := (harmonicEquiv ⟨_, k.2 0⟩, harmonicEquiv ⟨_, k.2 1⟩, harmonicEquiv ⟨_, k.2 2⟩,
    harmonicEquiv ⟨_, k.2 3⟩)
  invFun P := ⟨fun v i => evenParam (![P.1, P.2.1, P.2.2.1, P.2.2.2] i) v, fun i =>
    (isHarmonic_completeGraphSix_iff _).mpr (sum_evenParam _)⟩
  left_inv k := by
    apply Subtype.ext
    funext v i
    have h : ∀ j, (harmonicEquiv.symm (harmonicEquiv ⟨_, k.2 j⟩)).1 v = k.1 v j := fun j => by
      rw [Equiv.symm_apply_apply]
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
  right_inv P := by
    obtain ⟨p₀, p₁, p₂, p₃⟩ := P
    have h : ∀ p, harmonicEquiv ⟨evenParam p, (isHarmonic_completeGraphSix_iff _).mpr
        (sum_evenParam p)⟩ = p := fun p => harmonicEquiv.apply_symm_apply p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    rw [h, h, h, h]
    rfl

/-- The column sums of the monomials of degree one, two and three of a labelling. -/
def colSum1 (k : Fin 6 → Fin 4 → ZMod 2) (i : Fin 4) : ZMod 2 := ∑ u, k u i

/-- The column sum of `kᵢ kⱼ`. -/
def colSum2 (k : Fin 6 → Fin 4 → ZMod 2) (i j : Fin 4) : ZMod 2 := ∑ u, k u i * k u j

/-- The column sum of `kᵢ kⱼ kₗ`. -/
def colSum3 (k : Fin 6 → Fin 4 → ZMod 2) (i j l : Fin 4) : ZMod 2 := ∑ u, k u i * k u j * k u l

/-- **The number of edges of `K₆` cut by all four coordinates**, modulo two, through column sums. -/
theorem sum_quarticMonomial_completeGraphSix (k : Fin 6 → Fin 4 → ZMod 2) :
    ∑ e, quarticMonomial (k (completeGraphSix.src e) + k (completeGraphSix.dst e)) =
      colSum2 k 0 1 * colSum2 k 2 3 + colSum2 k 0 2 * colSum2 k 1 3 + colSum2 k 0 3
        * colSum2 k 1 2 +
        colSum1 k 0 * colSum3 k 1 2 3 + colSum1 k 1 * colSum3 k 0 2 3 + colSum1 k 2 *
          colSum3 k 0 1 3 +
        colSum1 k 3 * colSum3 k 0 1 2 := by
  rw [← sub_eq_zero]
  simp [quarticMonomial, colSum1, colSum2, colSum3, completeGraphSix, Fin.sum_univ_succ]
  ring_nf
  reduce_mod_char

/-- The number of triples with `ω(x₂, x₃) x₁ + ω(x₁, x₃) x₂ + ω(x₁, x₂) x₃ = 0`. -/
theorem card_sympTriples :
    (univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) =>
      sympForm p.2.1 p.2.2 • p.1 + sympForm p.1 p.2.2 • p.2.1 + sympForm p.1 p.2.1 •
        p.2.2 = 0).card =
      1576 := by
  decide +kernel

/-- The form `ω` against the fourth vector is a dot product. -/
theorem sympForm_eq_dotProduct (L x : Fin 4 → ZMod 2) :
    sympForm L x = x ⬝ᵥ ![L 1, L 0, L 3, L 2] := by
  simp [sympForm, dotProduct, Fin.sum_univ_four]
  ring

theorem swap_eq_zero_iff (L : Fin 4 → ZMod 2) : ![L 1, L 0, L 3, L 2] = 0 ↔ L = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · rintro rfl
    funext i
    fin_cases i <;> rfl

theorem sum_sign_quartic (x₀ x₁ x₂ : Fin 4 → ZMod 2) :
    ∑ x₃ : Fin 4 → ZMod 2, bitSign (sympForm x₀ x₁ * sympForm x₂ x₃ +
        sympForm x₀ x₂ * sympForm x₁ x₃ + sympForm x₀ x₃ * sympForm x₁ x₂) =
      if sympForm x₁ x₂ • x₀ + sympForm x₀ x₂ • x₁ + sympForm x₀ x₁ • x₂ = 0 then 16 else 0 := by
  have h : ∀ x₃ : Fin 4 → ZMod 2, sympForm x₀ x₁ * sympForm x₂ x₃ +
      sympForm x₀ x₂ * sympForm x₁ x₃ + sympForm x₀ x₃ * sympForm x₁ x₂ =
      sympForm (sympForm x₁ x₂ • x₀ + sympForm x₀ x₂ • x₁ + sympForm x₀ x₁ • x₂) x₃ := by
    intro x₃
    simp only [sympForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun x₃ _ => by
    rw [h x₃, sympForm_eq_dotProduct
      (sympForm x₁ x₂ • x₀ + sympForm x₀ x₂ • x₁ + sympForm x₀ x₁ • x₂) x₃]]
  rw [sum_sign_dotProduct]
  simp only [swap_eq_zero_iff]
  norm_num

end TwistedQuad

theorem TwistedQuad.sum_pair_snd (f : (Fin 4 → ZMod 2) → ℤ) :
    ∑ p : ZMod 2 × (Fin 4 → ZMod 2), f p.2 = 2 * ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  simp

theorem TwistedQuad.sum_four (F : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
    (Fin 4 → ZMod 2) → ℤ) :
    ∑ P : (ZMod 2 × (Fin 4 → ZMod 2)) × (ZMod 2 × (Fin 4 → ZMod 2)) ×
        (ZMod 2 × (Fin 4 → ZMod 2)) × (ZMod 2 × (Fin 4 → ZMod 2)),
      F P.1.2 P.2.1.2 P.2.2.1.2 P.2.2.2.2 = 16 * ∑ x₀, ∑ x₁, ∑ x₂, ∑ x₃, F x₀ x₁ x₂ x₃ := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum]
  push_cast
  ring

theorem TwistedQuad.quartic_eq_sympForm
    (k : {k : Fin 6 → Fin 4 → ZMod 2 // ∀ i, IsHarmonic completeGraphSix (fun v => k v i)}) :
    ∑ e, quarticMonomial (k.1 (completeGraphSix.src e) + k.1 (completeGraphSix.dst e)) =
      sympForm (harmonicLabelEquiv k).1.2 (harmonicLabelEquiv k).2.1.2 *
          sympForm (harmonicLabelEquiv k).2.2.1.2 (harmonicLabelEquiv k).2.2.2.2 +
        sympForm (harmonicLabelEquiv k).1.2 (harmonicLabelEquiv k).2.2.1.2 *
          sympForm (harmonicLabelEquiv k).2.1.2 (harmonicLabelEquiv k).2.2.2.2 +
        sympForm (harmonicLabelEquiv k).1.2 (harmonicLabelEquiv k).2.2.2.2 *
          sympForm (harmonicLabelEquiv k).2.1.2 (harmonicLabelEquiv k).2.2.1.2 := by
  have h1 : ∀ i, colSum1 k.1 i = 0 := fun i =>
    (isHarmonic_completeGraphSix_iff _).mp (k.2 i)
  have hval : ∀ v i, k.1 v i = evenParam (![(harmonicLabelEquiv k).1, (harmonicLabelEquiv k).2.1,
      (harmonicLabelEquiv k).2.2.1, (harmonicLabelEquiv k).2.2.2] i) v := by
    intro v i
    have := congrArg (fun k' => k'.1 v i) (harmonicLabelEquiv.symm_apply_apply k)
    exact this.symm
  have h2 : ∀ i j, colSum2 k.1 i j = sympForm
    (![(harmonicLabelEquiv k).1, (harmonicLabelEquiv k).2.1,
      (harmonicLabelEquiv k).2.2.1, (harmonicLabelEquiv k).2.2.2] i).2
      (![(harmonicLabelEquiv k).1, (harmonicLabelEquiv k).2.1,
      (harmonicLabelEquiv k).2.2.1, (harmonicLabelEquiv k).2.2.2] j).2 := by
    intro i j
    simp only [colSum2, hval]
    exact sum_evenParam_mul _ _
  rw [sum_quarticMonomial_completeGraphSix, h1, h1, h1, h1, h2, h2, h2, h2, h2, h2]
  simp

open scoped Classical in
/-- The signed count of the labellings of `K₆` by harmonic coordinates, for `k₁k₂k₃k₄`. -/
theorem TwistedQuad.sum_harmonic_completeGraphSix :
    ∑ k : Fin 6 → Fin 4 → ZMod 2, (if ∀ i, IsHarmonic completeGraphSix (fun v => k v i) then
      bitSign (∑ e, quarticMonomial (k (completeGraphSix.src e) + k (completeGraphSix.dst e)))
        else 0) = 403456 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (univ.filter _)
    (p := fun k => ∀ i, IsHarmonic completeGraphSix (fun v => k v i)) (by simp)]
  simp only [quartic_eq_sympForm]
  rw [← harmonicLabelEquiv.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [sum_four (fun x₀ x₁ x₂ x₃ => bitSign (sympForm x₀ x₁ * sympForm x₂ x₃ +
    sympForm x₀ x₂ * sympForm x₁ x₃ + sympForm x₀ x₃ * sympForm x₁ x₂))]
  simp only [sum_sign_quartic]
  simp only [← Fintype.sum_prod_type']
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_sympTriples]
  norm_num

/-- **`Q_g` at `K₆`** for `r = 4` and `g = k₁k₂k₃k₄`: the value is `2^35 · 197`. -/
theorem partitionFunction_completeGraphSix_quartic :
    partitionFunction completeGraphSix (twistedQuad 4 quarticMonomial) = 2 ^ 35 * 197 := by
  classical
  rw [partitionFunction_twistedQuad_eq_sum]
  have h : ∀ k : Fin 6 → Fin 4 → ZMod 2,
      (if ∀ i, IsHarmonic completeGraphSix (fun v => k v i) then 2 ^ (4 * Fintype.card (Fin 6)) *
        bitSign (∑ e, quarticMonomial (k (completeGraphSix.src e) + k (completeGraphSix.dst e)))
        else 0) = 2 ^ (4 * Fintype.card (Fin 6)) *
      (if ∀ i, IsHarmonic completeGraphSix (fun v => k v i) then
        bitSign (∑ e, quarticMonomial (k (completeGraphSix.src e) + k (completeGraphSix.dst e)))
        else 0) := fun k => by split_ifs <;> simp
  simp only [h, ← Finset.mul_sum]
  rw [TwistedQuad.sum_harmonic_completeGraphSix, Fintype.card_fin]
  norm_num

/-- **`Q_0` at `K₆`** for `r = 4`: the value is `2^44`. -/
theorem partitionFunction_completeGraphSix_zero :
    partitionFunction completeGraphSix (twistedQuad 4 0) = 2 ^ 44 := by
  rw [partitionFunction_twistedQuad_zero, Nat.card_congr harmonicLabelEquiv,
    Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- **`K₆` is not plane**: `Q_g` and `Q_0` take different values on it, although `g(0) = 0`. -/
theorem not_isPlane_completeGraphSix : ¬ completeGraphSix.IsPlane := by
  intro h
  have := partitionFunction_twistedQuad_eq_of_isPlane (r := 4) (g := quarticMonomial)
    (by simp [quarticMonomial]) completeGraphSix h
  rw [partitionFunction_completeGraphSix_quartic, partitionFunction_completeGraphSix_zero] at this
  norm_num at this

end SymPlGH.Paper
