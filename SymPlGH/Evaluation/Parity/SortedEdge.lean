module

public import SymPlGH.Evaluation.Parity.Lambda
public import SymPlGH.Evaluation.Parity.LiftHalf
public import SymPlGH.Statement.ComplexMatrixPresentation
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Util.SharedFacts

/-!
# The sorted sheet of an ordinary sheet at physical FRT

Section 16: for an ordinary lift with core diagonal one
and order at least two, physical FRT gives the basis test (commuting
mixed triangles, `commute_of_ordinaryFRT`) and the order test
(`core_pow_scalar_of_frt`). The joint eigenbasis gives the regular
block `Λ = √n G` with the identities, and the sorted edge
`β_x² Λ(i(x), α)` has an exact presentation over a number field and is
a sorted sheet (`IsSheet`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.ProjectingSpider SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement
open scoped BigOperators Matrix

/-- Roots of unity are algebraic. -/
alias isAlgebraic_of_torsion := SymPlGH.Shared.isAlgebraic_of_torsion

/-- A rectangular matrix of algebraic numbers has an exact presentation. -/
theorem exists_rectPresentation {l r : ℕ} (D : Fin l → Fin r → ℂ) (hD : ∀ x y, IsAlgebraic ℚ (D x y)) :
    ∃ (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K), ∀ x y, F.complexEmbedding (B x y) = D x y := by
  let Msq : Matrix (Fin (l + r)) (Fin (l + r)) ℂ := fun i j =>
    Fin.addCases (fun x => Fin.addCases (fun _ => 0) (fun α => D x α) j) (fun _ => 0) i
  have hMalg : ∀ i j, IsAlgebraic ℚ (Msq i j) := by
    intro i j
    refine Fin.addCases (fun x => ?_) (fun _ => ?_) i
    · refine Fin.addCases (fun _ => ?_) (fun α => ?_) j
      · simp [Msq, isAlgebraic_zero]
      · simp only [Msq, Fin.addCases_left, Fin.addCases_right]
        exact hD x α
    · simp [Msq, isAlgebraic_zero]
  obtain ⟨F, Bsq, hB⟩ := SymPlGH.Statement.algebraicComplexMatrix_has_exactPresentation
    SymPlGH.Bridge.qbarComplexEmbedding Msq hMalg
  refine ⟨F, fun x α => Bsq (Fin.castAdd _ x) (Fin.natAdd _ α), fun x α => ?_⟩
  have := hB (Fin.castAdd _ x) (Fin.natAdd _ α)
  simp only [Msq, Fin.addCases_left, Fin.addCases_right] at this
  exact this

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **The regular block and the sorted sheet** (Section 16), with the entries of the regular
block the conjugates of eigenvalues of the normalized triangle slices. -/
theorem exists_sortedSheet_eig (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order) (frt : OrdinaryFRT M) :
    ∃ (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (F : ExactFieldPresentation)
      (B : Fin q → Fin L.order → F.K),
      Λ = (projectingHalfOfLift L hdiag h2 frt).scale • G ∧ Gᴴ * G = 1 ∧
      (∀ r, ∑ c, G c r = 1) ∧ (∀ c, ∑ r, G c r = 1) ∧ TriangleLaw L.core G ∧
      (∀ c r, Λ c r * star (Λ c r) = 1) ∧
      (∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1) ∧
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) ∧
      (EdgeProblem.sorted F B).IsSheet ∧
      ∃ values : Fin L.order → Fin L.order → ℂ, (∀ c r, Λ c r = star (values c r)) ∧
        ∀ c r, values c r ∈ spectrum ℂ ((projectingHalfOfLift L hdiag h2 frt).slice c) := by
  set P := projectingHalfOfLift L hdiag h2 frt
  have hH : ∀ i j, IsAlgebraic ℚ (P.H i j) := fun i j => isAlgebraic_of_torsion (L.core_torsion i j)
  obtain ⟨G, Λ, values, hΛ, hGu, hcol, hrow, tri, -, hhad, hunit, -, -, halg, hval, hspec⟩ :=
    P.exists_algebraic_regular_block_eig hH
  obtain ⟨p, hp, μ, hμ⟩ := core_pow_scalar_of_frt hdiag frt
  have hconst : ∀ c r, star (Λ c r) ^ p = (P.scale⁻¹) ^ p * star μ := by
    intro c r
    rw [hΛ, Matrix.smul_apply, smul_eq_mul]
    exact regular_pow_const P G hGu tri hμ c r
  have hne : ∀ c r, Λ c r ≠ 0 := fun c r => regular_ne_zero L Λ hunit c r
  have htor : ∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1 := by
    intro c r c' r'
    refine ⟨p, hp, ?_⟩
    have h1 := hconst c r
    have h2 := hconst c' r'
    have hs : star (Λ c' r') ^ p ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr (hne c' r'))
    have e : star ((Λ c r / Λ c' r') ^ p) = 1 := by
      rw [star_pow, star_div₀, div_pow, h1, ← h2, div_self hs]
    simpa using congrArg star e
  have c0 : Fin L.order := ⟨0, L.order_pos⟩
  let lift := sortedLiftOf L Λ c0 c0 hunit hhad (fun c r => htor c r c0 c0)
  -- an exact presentation of the sorted matrix
  let D : Fin q → Fin L.order → ℂ := fun x α => L.rowPhase x ^ 2 * Λ (L.rowClass x) α
  have hDalg : ∀ x α, IsAlgebraic ℚ (D x α) := fun x α =>
    (isAlgebraic_of_torsion (by
      obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
      exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩)).mul (halg _ _)
  obtain ⟨F, B, hBD⟩ := exists_rectPresentation D hDalg
  refine ⟨G, Λ, F, B, hΛ, hGu, hcol, hrow, tri, hunit, htor, hBD, ?_, values, hval, hspec⟩
  have e : (fun x α => F.complexEmbedding (B x α)) = D := funext fun x => funext fun α => hBD x α
  exact ⟨e ▸ lift⟩

/-- **The regular block and the sorted sheet** (Lemma 16.5). -/
theorem exists_sortedSheet (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order) (frt : OrdinaryFRT M) :
    ∃ (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (F : ExactFieldPresentation)
      (B : Fin q → Fin L.order → F.K),
      Λ = (projectingHalfOfLift L hdiag h2 frt).scale • G ∧ Gᴴ * G = 1 ∧
      (∀ r, ∑ c, G c r = 1) ∧ (∀ c, ∑ r, G c r = 1) ∧ TriangleLaw L.core G ∧
      (∀ c r, Λ c r * star (Λ c r) = 1) ∧
      (∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1) ∧
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) ∧
      (EdgeProblem.sorted F B).IsSheet := by
  obtain ⟨G, Λ, F, B, h1, h2', h3, h4, h5, h6, h7, h8, h9, -⟩ := exists_sortedSheet_eig L hdiag h2 frt
  exact ⟨G, Λ, F, B, h1, h2', h3, h4, h5, h6, h7, h8, h9⟩

end SymPlGH.Evaluation.Parity
