module

public import SymPlGH.Paper.NormalForm.ForwardFPBipartite
public import SymPlGH.Paper.NormalForm.TypesForm

/-!
# Corollary 4.6: membership in FP passes from a Hadamard part

Let `A` be a block in normal form, nonbipartite or bipartite, let `D` be a Hadamard
part of it (`IsHadamardPartOf`: a twinned expansion of the Hadamard factor whose
power sums are `c(d) ε_a(d)` against the multipliers of the profile law, with
`c(d) ≠ 0` off the vanishing degrees, and zero at them), and let `μ` be a nonzero
algebraic number. If the problem of `μ D` is in FP, then so is the problem of `A`.
The problem of a bipartite block is that of its bipartite double, for `A` and for
`μ D` alike. The matrix `μ D` is presented over some exact field, its colours
numbered by an equivalence with the colours of `D`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

theorem indexPowerSum_equiv {Y C I : Type} [Fintype Y] [Fintype C] [DecidableEq I]
    (e : Y ≃ C) (index : C → I) (ψ : C → Qbar) (a : I) (d : ℕ) :
    indexPowerSum (index ∘ e) (ψ ∘ e) a d =
      ∑ x ∈ Finset.univ.filter (index · = a), ψ x ^ d :=
  Finset.sum_equiv e (by simp) (by simp)

/-- **Corollary 4.6, nonbipartite blocks.** Let `F` be a normal form of the matrix of
`P`, let `D` be a Hadamard part of it and `μ ≠ 0` an algebraic number, and let `Q`
present the matrix `μ D`. If the problem of `Q` is in FP, so is the problem of `P`. -/
theorem hasPolynomialTimeAlgorithm_of_isHadamardPartOf {q m : ℕ} (P : Presentation q)
    (F : NormalForm P.denotation.table) {C : Type} [Fintype C] {D : Matrix C C Qbar}
    (hD : F.IsHadamardPartOf D) {μ : Qbar} (hμ : μ ≠ 0) (Q : Presentation m) (e : Fin m ≃ C)
    (hQ : ∀ y y', Q.denotation.table y y' = μ * D (e y) (e y'))
    (fast : HasPolynomialTimeAlgorithm Q) : HasPolynomialTimeAlgorithm P := by
  obtain ⟨T, c, hc, -, hpow⟩ := hD
  refine hasPolynomialTimeAlgorithm_of_part P Q F (index := T.index ∘ e) (ψ := T.phase ∘ e)
    (μ := μ * T.scale) (mul_ne_zero hμ T.scale_ne_zero) (fun y => T.phase_finOrder _)
    (fun y y' => by rw [hQ, T.entry]; simp only [Function.comp_apply]; ring)
    (ε := F.profileLaw.multiplier) (π := F.profileLaw.vector) (c := c)
    (Z := vanishingDegrees F.phase F.magnitude) (fun a d => F.profileLaw.profile_eq a d)
    (fun d hd a => hd a) hc (fun a d => ?_) fast
  rw [indexPowerSum_equiv, ← hpow a d]
  rfl

/-- **Corollary 4.6, bipartite blocks.** Let `Fb` be a bipartite normal form of the
block `B`, let `D'` be a Hadamard part of it and `μ ≠ 0` an algebraic number, and let
`D` present the block `μ D'`. If the problem of the bipartite double of `D` is in FP,
so is the problem of the bipartite double of `B`. -/
theorem hasPolynomialTimeAlgorithm_of_isHadamardPartOf_bipartite {l r l₀ r₀ : ℕ}
    (F F₀ : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) {L' R' : Type} [Fintype L']
    [Fintype R'] {D' : Matrix L' R' Qbar} (hD : Fb.IsHadamardPartOf D') {μ : Qbar} (hμ : μ ≠ 0)
    (D : Fin l₀ → Fin r₀ → F₀.K) (e : Fin l₀ ≃ L') (e' : Fin r₀ ≃ R')
    (hDD : ∀ y y', F₀.intoQbar (D y y') = μ * D' (e y) (e' y'))
    (fast : HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F₀ D)) :
    HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) := by
  obtain ⟨T, c, c', ⟨hc, -, hpow⟩, ⟨hc', -, hpow'⟩⟩ := hD
  refine hasPolynomialTimeAlgorithm_of_part_bipartite F F₀ B D Fb (index := T.rowIndex ∘ e)
    (index' := T.colIndex ∘ e') (ψ := T.rowPhase ∘ e) (ψ' := T.colPhase ∘ e')
    (μ := μ * T.scale) (mul_ne_zero hμ T.scale_ne_zero) (fun y => T.rowPhase_finOrder _)
    (fun y => T.colPhase_finOrder _)
    (fun y y' => by rw [hDD, T.entry]; simp only [Function.comp_apply]; ring)
    (ε := Fb.rowProfileLaw.multiplier) (π := Fb.rowProfileLaw.vector) (c := c)
    (Z := vanishingDegrees Fb.rowPhase Fb.rowMagnitude)
    (fun a d => Fb.rowProfileLaw.profile_eq a d) (fun d hd a => hd a) hc (fun a d => ?_)
    (ε' := Fb.colProfileLaw.multiplier) (π' := Fb.colProfileLaw.vector) (c' := c')
    (Z' := vanishingDegrees Fb.colPhase Fb.colMagnitude)
    (fun a d => Fb.colProfileLaw.profile_eq a d) (fun d hd a => hd a) hc' (fun a d => ?_) fast
  · rw [indexPowerSum_equiv, ← hpow a d]
    rfl
  · rw [indexPowerSum_equiv, ← hpow' a d]
    rfl

/-- **Corollary 4.6 (membership in FP passes from a Hadamard part).** Let `A` be a
block in normal form, nonbipartite or bipartite, let `D` be a Hadamard part of it, and
let `μ` be a nonzero algebraic number. If the problem of `μ D` is in FP, then so is
the problem of `A`; for a bipartite block both problems are those of the bipartite
doubles. -/
theorem fp_transfer_printed :
    (∀ (q m : ℕ) (P : Presentation q) (F : NormalForm P.denotation.table) (C : Type)
      [Fintype C] (D : Matrix C C Qbar), F.IsHadamardPartOf D → ∀ μ : Qbar, μ ≠ 0 →
      ∀ (Q : Presentation m) (e : Fin m ≃ C),
        (∀ y y', Q.denotation.table y y' = μ * D (e y) (e y')) →
        HasPolynomialTimeAlgorithm Q → HasPolynomialTimeAlgorithm P) ∧
    ∀ (l r l₀ r₀ : ℕ) (F F₀ : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) (L' R' : Type) [Fintype L']
      [Fintype R'] (D' : Matrix L' R' Qbar), Fb.IsHadamardPartOf D' → ∀ μ : Qbar, μ ≠ 0 →
      ∀ (D : Fin l₀ → Fin r₀ → F₀.K) (e : Fin l₀ ≃ L') (e' : Fin r₀ ≃ R'),
        (∀ y y', F₀.intoQbar (D y y') = μ * D' (e y) (e' y')) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F₀ D) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) :=
  ⟨fun _ _ P F _ _ _ hD _ hμ Q e hQ fast =>
      hasPolynomialTimeAlgorithm_of_isHadamardPartOf P F hD hμ Q e hQ fast,
    fun _ _ _ _ F F₀ B Fb _ _ _ _ _ hD _ hμ D e e' hDD fast =>
      hasPolynomialTimeAlgorithm_of_isHadamardPartOf_bipartite F F₀ B Fb hD hμ D e e' hDD fast⟩

end SymPlGH.Paper
