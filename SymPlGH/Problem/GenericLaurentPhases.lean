module

public import SymPlGH.Core.LaurentGramNeighbourhood
public import SymPlGH.Problem.FixedFieldPhase

/-!
# Exact parameter sampling for Laurent Gram phases

The parameter neighbourhood can be chosen in complex coordinates
without extending the field separately at each sample. One exact
field containing the imaginary unit realizes every rational pair.
Conjugation in that field places both Gram phase squares in its
finite set of roots of unity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open scoped BigOperators Matrix

variable {τ : Type*} [Fintype τ] {m n : ℕ}

private theorem continuousOn_laurentEntry
    (phase : Fin m → Fin n → ℂ) (exponent : Fin m → Fin n → τ → ℤ)
    {U : Set (τ → ℂ)} (live : ∀ z ∈ U, ∀ t, z t ≠ 0) (i : Fin m) (j : Fin n) :
    ContinuousOn (fun z => finiteLaurentRowTable phase exponent z i j) U := by
  unfold finiteLaurentRowTable
  exact continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun t _ =>
    (continuous_apply t).continuousOn.zpow₀ (exponent i j t)
      (fun z hz => Or.inl (live z hz t)))

private theorem exactGramRow_read
    {K : Type*} [Field K] (embed : K →+* ℂ) (conjugate : K →+* K)
    (starRead : ∀ a, embed (conjugate a) = star (embed a))
    (phase : Fin m → Fin n → K) (exponent : Fin m → Fin n → τ → ℤ)
    (z : τ → K) (i j : Fin m) :
    embed (∑ a, finiteLaurentRowTable phase exponent z i a *
      conjugate (finiteLaurentRowTable phase exponent z j a)) =
      let A := Matrix.of (finiteLaurentRowTable (fun i j => embed (phase i j)) exponent (embed ∘ z))
      (A * Aᴴ) i j := by
  simp only [map_sum, map_mul, starRead, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, finiteLaurentRowTable, map_prod, map_zpow₀, Function.comp_apply, star_mul', star_prod, star_zpow₀]

private theorem exactGramColumn_read
    {K : Type*} [Field K] (embed : K →+* ℂ) (conjugate : K →+* K)
    (starRead : ∀ a, embed (conjugate a) = star (embed a))
    (phase : Fin m → Fin n → K) (exponent : Fin m → Fin n → τ → ℤ)
    (z : τ → K) (i j : Fin n) :
    embed (∑ a, conjugate (finiteLaurentRowTable phase exponent z a i) *
      finiteLaurentRowTable phase exponent z a j) =
      let A := Matrix.of (finiteLaurentRowTable (fun i j => embed (phase i j)) exponent (embed ∘ z))
      (Aᴴ * A) i j := by
  simp only [map_sum, map_mul, starRead, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, finiteLaurentRowTable, map_prod, map_zpow₀, Function.comp_apply, star_mul', star_prod, star_zpow₀]

omit [Fintype τ] in
private theorem phase_of_exactSamples
    (F : ExactFieldPresentation) (embed : F.K →+* ℂ)
    (conjugate : F.K →+* F.K) (starRead : ∀ a, embed (conjugate a) = star (embed a))
    (imaginary : F.K) (imagRead : embed imaginary = Complex.I)
    {U : Set (τ → ℂ)} (openU : IsOpen U) (connected : IsPreconnected U)
    (f : (τ → ℂ) → ℂ) (g : (τ → F.K) → F.K) (continuous : ContinuousOn f U)
    (read : ∀ z, embed (g z) = f (embed ∘ z)) (live : ∀ z ∈ U, f z ≠ 0)
    (torsion : ∀ z : τ → F.K, embed ∘ z ∈ U →
      ∃ k : ℕ, 0 < k ∧ (f (embed ∘ z) / (‖f (embed ∘ z)‖ : ℂ)) ^ k = 1)
    {z w : τ → ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    f z / (‖f z‖ : ℂ) = f w / (‖f w‖ : ℂ) := by
  let _ : CharZero F.K := algebraRat.charZero F.K
  let rational (p : τ → ℚ × ℚ) (t : τ) : ℂ := (p t).1 + Complex.I * ((p t).2 : ℂ)
  let exactSample (p : τ → ℚ × ℚ) (t : τ) : F.K := (p t).1 + imaginary * ((p t).2 : F.K)
  have realizes (p : τ → ℚ × ℚ) : embed ∘ exactSample p = rational p := by
    funext t
    simp only [Function.comp_apply, exactSample, rational, map_add, map_mul, imagRead, map_ratCast]
  apply fixedFieldPhase_eq_on_preconnected openU connected
    (denseRange_complexRationalTuple τ) F embed f continuous live ?_ ?_ hz hw
  · rintro v ⟨_, p, rfl⟩
    let a := g (exactSample p)
    refine ⟨a / conjugate a, ?_⟩
    rw [map_div₀, starRead]
    change embed (g (exactSample p)) / star (embed (g (exactSample p))) = _
    rw [read, realizes]
  · rintro v ⟨hv, p, rfl⟩
    change rational p ∈ U at hv
    change ∃ k : ℕ, 0 < k ∧ (f (rational p) / (‖f (rational p)‖ : ℂ)) ^ k = 1
    rw [← realizes p] at hv ⊢
    exact torsion (exactSample p) hv

/-- Constancy of the two Gram phase tables near a common exact
sample. The root-of-unity conclusions at fixed-field points are
the input from the classified nonhard Gram components. -/
theorem exists_fixedFieldLaurentGramPhase_neighbourhood
    (F : ExactFieldPresentation) (embed : F.K →+* ℂ)
    (conjugate : F.K →+* F.K) (starRead : ∀ a, embed (conjugate a) = star (embed a))
    (imaginary : F.K) (imagRead : embed imaginary = Complex.I)
    (phase : Fin m → Fin n → F.K) (exponent : Fin m → Fin n → τ → ℤ)
    (avoid : MvPolynomial τ ℂ) (avoidLive : avoid ≠ 0) :
    let D (z : τ → ℂ) := Matrix.of (finiteLaurentRowTable (fun i j => embed (phase i j)) exponent z)
    let G (z : τ → ℂ) := D z * (D z)ᴴ
    let H (z : τ → ℂ) := (D z)ᴴ * D z
    (∀ z : τ → F.K, (∀ t, z t ≠ 0) → MvPolynomial.eval (embed ∘ z) avoid ≠ 0 →
      (∀ i j, G (embed ∘ z) i j ≠ 0 → ∃ k : ℕ, 0 < k ∧
        (G (embed ∘ z) i j / (‖G (embed ∘ z) i j‖ : ℂ)) ^ k = 1) ∧
      (∀ i j, H (embed ∘ z) i j ≠ 0 → ∃ k : ℕ, 0 < k ∧
        (H (embed ∘ z) i j / (‖H (embed ∘ z) i j‖ : ℂ)) ^ k = 1)) →
    ∃ (U : Set (τ → ℂ)) (z₀ : τ → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ z₀ ∈ U ∧ (∃ z : τ → F.K, embed ∘ z = z₀) ∧
      ∀ z ∈ U, (∀ t, z t ≠ 0) ∧ MvPolynomial.eval z avoid ≠ 0 ∧
        (∀ i j, G z i j ≠ 0 ↔ G z₀ i j ≠ 0) ∧
        (∀ i j, H z i j ≠ 0 ↔ H z₀ i j ≠ 0) ∧
        (∀ i j, G z₀ i j ≠ 0 → G z i j / (‖G z i j‖ : ℂ) = G z₀ i j / (‖G z₀ i j‖ : ℂ)) ∧
        (∀ i j, H z₀ i j ≠ 0 → H z i j / (‖H z i j‖ : ℂ) = H z₀ i j / (‖H z₀ i j‖ : ℂ)) := by
  intro D G H torsion
  obtain ⟨U, z₀, openU, connected, hz₀, ⟨sample, sampleRead⟩, support⟩ :=
    exists_finiteLaurentGram_neighbourhood_core (fun i j => embed (phase i j)) exponent avoid avoidLive
  let _ : CharZero F.K := algebraRat.charZero F.K
  have z₀Exact : ∃ z : τ → F.K, embed ∘ z = z₀ := by
    refine ⟨fun t => (sample t).1 + imaginary * ((sample t).2 : F.K), ?_⟩
    rw [← sampleRead]
    funext t
    simp only [Function.comp_apply, map_add, map_mul, imagRead, map_ratCast]
  have contEntry (i : Fin m) (j : Fin n) : ContinuousOn (fun z => D z i j) U :=
    continuousOn_laurentEntry (fun i j => embed (phase i j)) exponent
      (fun z hz => (support z hz).1) i j
  have exactTorsion (v : τ → F.K) (hv : embed ∘ v ∈ U) :=
    torsion v (fun t => (map_ne_zero embed).mp ((support (embed ∘ v) hv).1 t))
      (support (embed ∘ v) hv).2.1
  refine ⟨U, z₀, openU, connected, hz₀, z₀Exact, fun z hz =>
    ⟨(support z hz).1, (support z hz).2.1, (support z hz).2.2.1, (support z hz).2.2.2,
      fun i j nonzero => ?_, fun i j nonzero => ?_⟩⟩
  · have continuous : ContinuousOn (fun v => G v i j) U := by
      simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact continuousOn_finsetSum Finset.univ fun a _ => (contEntry i a).mul (contEntry j a).star
    have live (v : τ → ℂ) (hv : v ∈ U) : G v i j ≠ 0 :=
      ((support v hv).2.2.1 i j).mpr nonzero
    exact phase_of_exactSamples F embed conjugate starRead imaginary imagRead openU connected
      (fun v => G v i j) (fun v => ∑ a, finiteLaurentRowTable phase exponent v i a *
        conjugate (finiteLaurentRowTable phase exponent v j a)) continuous
      (fun v => exactGramRow_read embed conjugate starRead phase exponent v i j) live
      (fun v hv => (exactTorsion v hv).1 i j (live _ hv)) hz hz₀
  · have continuous : ContinuousOn (fun v => H v i j) U := by
      simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact continuousOn_finsetSum Finset.univ fun a _ => (contEntry a i).star.mul (contEntry a j)
    have live (v : τ → ℂ) (hv : v ∈ U) : H v i j ≠ 0 :=
      ((support v hv).2.2.2 i j).mpr nonzero
    exact phase_of_exactSamples F embed conjugate starRead imaginary imagRead openU connected
      (fun v => H v i j) (fun v => ∑ a, conjugate (finiteLaurentRowTable phase exponent v a i) *
        finiteLaurentRowTable phase exponent v a j) continuous
      (fun v => exactGramColumn_read embed conjugate starRead phase exponent v i j) live
      (fun v hv => (exactTorsion v hv).2 i j (live _ hv)) hz hz₀

end SymPlGH.TwoSorted
