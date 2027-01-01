module

public import SymPlGH.Paper.StarTriangle
public import SymPlGH.Evaluation.Parity.SortedEdge
public import SymPlGH.Evaluation.Parity.SortedFRT
public import SymPlGH.Decision.Branch.AllEvenOpen

/-!
# Finite type passes in both directions (Theorem 16.8)

Let `D(x, y) = θ_x θ_y H(a_x, a_y)` be an ordinary sheet (`OrdLift`) with
factor `H` of order `m ≥ 2` in a choice with unit diagonal, all of whose
moments vanish at odd degrees, let `Λ` be a dual of `H` (`IsDual`, Lemma 16.4)
and let `B(x, α) = θ_x² Λ(a_x, α)`.

**Theorem 16.8** (`finiteType_bothWays`): `D` has finite type if and only if
`B`, as a bipartite matrix, is a twinned Hadamard matrix (`IsSheet`) of finite
type. Since a sorted sheet is presented over a number field, the statement has
two parts: finite type of `D` is equivalent to the existence of an exact
presentation of `B` that is a sheet of finite type; and for every exact
presentation of `B`, finite type of `D` is equivalent to that presentation
being a sheet of finite type.

The dual is arbitrary: a dual is the matrix of the star–triangle relation with
row and column sums `√m`, and at finite type of `D` every one of them is
torsion up to one scalar (`dual_ratio_torsion`, Lemma 16.5) and algebraic
(`dual_isAlgebraic`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteTypeBothWays

open SymPlGH.Paper.StarTriangle
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The matrix `m^{-1/2} Λ` of a dual. -/
abbrev unitaryOf (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) : Matrix (Fin L.order) (Fin L.order) ℂ :=
  (rootOrder L.order)⁻¹ • Λ

theorem dual_eq_smul (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) :
    Λ = (Real.sqrt L.order : ℂ) • unitaryOf L Λ := by
  rw [unitaryOf, smul_smul, mul_inv_cancel₀ (rootOrder_ne_zero L.order_pos), one_smul]

/-- **Lemma 16.5 for every dual**: at finite type, any two entries of a dual
differ by a root of unity. -/
theorem dual_ratio_torsion (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (frt : (EdgeProblem.ordinary P).FRT) {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hΛ : IsDual L.core Λ) (c r c' r' : Fin L.order) :
    ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1 := by
  set Ph := projectingHalfOfLift L hdiag h2 frt
  have hGu : (unitaryOf L Λ)ᴴ * unitaryOf L Λ = 1 := hΛ.1.unitary L.order_pos
  have tri : TriangleLaw Ph.H (unitaryOf L Λ) := hΛ.1.triangleLaw L.order_pos
  obtain ⟨p, hp, μ, hμ⟩ := core_pow_scalar_of_frt hdiag frt
  have hread : ∀ c r, Ph.scale * unitaryOf L Λ c r = Λ c r := by
    intro c r
    have := congrFun (congrFun (dual_eq_smul L Λ) c) r
    rw [Matrix.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hconst : ∀ c r, star (Λ c r) ^ p = (Ph.scale⁻¹) ^ p * star μ := by
    intro c r
    rw [← hread]
    exact regular_pow_const Ph (unitaryOf L Λ) hGu tri hμ c r
  have hne : ∀ c r, Λ c r ≠ 0 := fun c r => regular_ne_zero L Λ (hΛ.1.entry_unit) c r
  refine ⟨p, hp, ?_⟩
  have h1 := hconst c r
  have h2' := hconst c' r'
  have hs : star (Λ c' r') ^ p ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr (hne c' r'))
  have e : star ((Λ c r / Λ c' r') ^ p) = 1 := by
    rw [star_pow, star_div₀, div_pow, h1, ← h2', div_self hs]
  simpa using congrArg star e

/-- At finite type the entries of a dual are algebraic numbers. -/
theorem dual_isAlgebraic (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (frt : (EdgeProblem.ordinary P).FRT) {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hΛ : IsDual L.core Λ) (c r : Fin L.order) : IsAlgebraic ℚ (Λ c r) := by
  have c0 : Fin L.order := ⟨0, L.order_pos⟩
  have hne : ∀ c r, Λ c r ≠ 0 := fun c r => regular_ne_zero L Λ (hΛ.1.entry_unit) c r
  have halgRatio : ∀ c r c' r', (Λ c r / Λ c' r') ∈ algebraicClosure ℚ ℂ := fun c r c' r' =>
    mem_algebraicClosure_iff.mpr
      (isAlgebraic_of_torsion (dual_ratio_torsion L hdiag h2 frt hΛ c r c' r'))
  have hroot : rootOrder L.order ∈ algebraicClosure ℚ ℂ := by
    refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow two_pos ?_)
    rw [rootOrder_sq]
    exact isAlgebraic_natCast _
  -- the row sum at `c0` determines `Λ c0 c0`
  set S : ℂ := ∑ α, Λ c0 α / Λ c0 c0
  have hS : Λ c0 c0 * S = rootOrder L.order := by
    rw [Finset.mul_sum, ← hΛ.2.1 c0]
    refine Finset.sum_congr rfl fun α _ => ?_
    field_simp [hne c0 c0]
  have hSmem : S ∈ algebraicClosure ℚ ℂ :=
    (algebraicClosure ℚ ℂ).sum_mem fun α _ => halgRatio c0 α c0 c0
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hS
    exact rootOrder_ne_zero L.order_pos hS.symm
  have hbase : Λ c0 c0 ∈ algebraicClosure ℚ ℂ := by
    have e : Λ c0 c0 = rootOrder L.order / S := by
      rw [← hS]; field_simp
    rw [e]
    exact (algebraicClosure ℚ ℂ).div_mem hroot hSmem
  have e : Λ c r = (Λ c r / Λ c0 c0) * Λ c0 c0 := by field_simp [hne c0 c0]
  rw [← mem_algebraicClosure_iff, e]
  exact (algebraicClosure ℚ ℂ).mul_mem (halgRatio c r c0 c0) hbase

/-- At finite type, every exact presentation of `B(x, α) = θ_x² Λ(a_x, α)` for a
dual `Λ` is a sheet: a twinned Hadamard matrix of the bipartite kind. -/
theorem sorted_isSheet (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (frt : (EdgeProblem.ordinary P).FRT) {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hΛ : IsDual L.core Λ) (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    (EdgeProblem.sorted F B).IsSheet := by
  have c0 : Fin L.order := ⟨0, L.order_pos⟩
  let lift := sortedLiftOf L Λ c0 c0 hΛ.1.entry_unit hΛ.1.2.1
    (fun c r => dual_ratio_torsion L hdiag h2 frt hΛ c r c0 c0)
  have e : (fun x α => F.complexEmbedding (B x α)) = fun x α => L.rowPhase x ^ 2 * Λ (L.rowClass x) α :=
    funext fun x => funext fun α => hB x α
  exact ⟨e ▸ lift⟩

/-- **Theorem 16.8** (finite type passes in both directions). Let the moments of
the ordinary sheet vanish at odd degrees, its factor have order at least two and
unit diagonal, let `Λ` be a dual of the factor and `B(x, α) = θ_x² Λ(a_x, α)`.
Then the sheet has finite type if and only if `B` has an exact presentation that
is a twinned Hadamard matrix of the bipartite kind of finite type; and for every
exact presentation of `B`, the sheet has finite type if and only if that
presentation is a twinned Hadamard matrix of the bipartite kind of finite
type. -/
theorem finiteType_bothWays (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (hodd : OddMomentsVanish L) (Λ : Matrix (Fin L.order) (Fin L.order) ℂ)
    (hΛ : IsDual L.core Λ) :
    ((EdgeProblem.ordinary P).FRT ↔
      ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
        (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) ∧
        (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) ∧
    ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
      ((EdgeProblem.ordinary P).FRT ↔
        (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) := by
  have hGu : (unitaryOf L Λ)ᴴ * unitaryOf L Λ = 1 := hΛ.1.unitary L.order_pos
  have tri : TriangleLaw L.core (unitaryOf L Λ) := hΛ.1.triangleLaw L.order_pos
  have hcol : ∀ r, ∑ c, unitaryOf L Λ c r = 1 := hΛ.colSum_one L.order_pos
  have hμ : rootOrder L.order ≠ 0 := rootOrder_ne_zero L.order_pos
  have each : ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
      ((EdgeProblem.ordinary P).FRT ↔
        (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) := by
    intro F B hB
    constructor
    · intro frt
      exact ⟨sorted_isSheet L hdiag h2 frt hΛ F B hB,
        allEvenSortedFRT L hdiag h2 frt (unitaryOf L Λ) Λ (dual_eq_smul L Λ) hGu hcol tri F B hB⟩
    · rintro ⟨hsheet, sfrt⟩
      refine SymPlGH.Decision.Branch.allEvenSortedReverse P L hdiag h2 hodd (unitaryOf L Λ)
        (rootOrder L.order) F B hμ hGu hcol tri (fun x α => ?_) hsheet sfrt
      rw [hB x α, unitaryOf, Matrix.smul_apply, smul_eq_mul]
      field_simp
  refine ⟨⟨fun frt => ?_, fun ⟨F, B, hB, hs⟩ => (each F B hB).mpr hs⟩, each⟩
  -- an exact presentation of `B`
  let E : Fin q → Fin L.order → ℂ := fun x α => L.rowPhase x ^ 2 * Λ (L.rowClass x) α
  have hEalg : ∀ x α, IsAlgebraic ℚ (E x α) := fun x α =>
    (isAlgebraic_of_torsion (by
      obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
      exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩)).mul
      (dual_isAlgebraic L hdiag h2 frt hΛ _ _)
  obtain ⟨F, B, hBE⟩ := exists_rectPresentation E hEalg
  exact ⟨F, B, hBE, (each F B hBE).mp frt⟩

end SymPlGH.Paper.FiniteTypeBothWays
