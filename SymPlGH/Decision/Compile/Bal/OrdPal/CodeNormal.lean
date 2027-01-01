module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Lift
public import SymPlGH.Decision.Compile.Bal.OrdinaryAmbient

/-!
# A normal form of an ordinary sheet with entries in `μ_l`

Section 43 (all entries of this palette and of the normalized lift belong to `ℚ(ζ_l)`) and
Lemma 6.7 (the normal form: scale one, diagonal square roots one).

At a code denoting an ordinary sheet, rescale a normal form so that the entry at one row `x₀` becomes the square of
the phase of `x₀`: the scaled matrix is `M / M(x₀, x₀)`, still with a lift of scale one and core diagonal one
(`rescaleLift`). Its entries are ratios of numbers of the field of the code and are roots of unity (products of the
phases and the core of the lift), so their `l`-th powers are one (`pow_half_ordL`): `exists_codeNormalLift`. On this
normal form the digit `i` of the mixed replica reads the entries through the power `λ_i`, which is the twist
`σ_{λ_i}` of `ℚ(ζ_l)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Arithmetic SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary SymPlGH.Structure
open SymPlGH.GHStatement

/-- **A normal form whose scaled entries are `l`-th roots of unity** (for Theorem 43.9): at a code
denoting an ordinary sheet,
an edge scale `s ≠ 0` and a lift of the scaled matrix with scale one and core diagonal one, such that every entry of
the scaled matrix has `l`-th power one, `l = ordL c`. -/
theorem exists_codeNormalLiftAt {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) {c : SheetCode}
    (hd : Denotes c (.ordinary P)) :
    ∃ s : P.field.K, s ≠ 0 ∧ ∃ Lf : OrdinaryLift fun x y =>
        P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y),
      (∀ a, Lf.core a a = 1) ∧ Lf.scale = 1 ∧
        ∀ x y, P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) ^ ordLAt pf c = 1 := by
  obtain ⟨s, hs, Lf, hdiag, hscale⟩ := exists_ordinaryNormalLift P hS
  rcases isEmpty_or_nonempty (Fin q) with hq | ⟨⟨x0⟩⟩
  · exact ⟨s, hs, Lf, hdiag, hscale, fun x => isEmptyElim x⟩
  obtain ⟨-, -, -, L, hL, he'⟩ := id hd
  have he : ∀ x y : Fin q, P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) :=
    fun x y => (he' x y).2
  -- the scaled entries are the products of the phases and the core
  have hent : ∀ x y, P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) =
      Lf.rowPhase x * Lf.rowPhase y * Lf.core (Lf.rowClass x) (Lf.rowClass y) := by
    intro x y
    rw [Lf.entry, hscale, one_mul, ← Lf.phase_eq, ← Lf.class_eq]
  have hρ0 : Lf.rowPhase x0 ≠ 0 := IsTorsion.ne_zero (Lf.rowPhase_torsion x0)
  have h00 : P.field.complexEmbedding (s * P.interaction.table x0 x0) = Lf.rowPhase x0 * Lf.rowPhase x0 := by
    have h := hent x0 x0
    rw [hdiag, mul_one] at h
    exact h
  have ht : P.interaction.table x0 x0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, map_zero] at h00
    exact mul_ne_zero hρ0 hρ0 h00.symm
  -- the rescaled normal form
  set γ := (Lf.rowPhase x0)⁻¹ with hγdef
  have hγ : IsTorsion γ := IsTorsion.inv (Lf.rowPhase_torsion x0)
  have hu : P.field.complexEmbedding ((P.interaction.table x0 x0)⁻¹ * s⁻¹) * Lf.scale = γ * γ := by
    rw [hscale, mul_one, ← mul_inv, map_inv₀, mul_comm (P.interaction.table x0 x0) s, h00, hγdef, mul_inv]
  have hD : ∀ x y, P.field.complexEmbedding (((P.interaction.table x0 x0)⁻¹ • Matrix.of P.interaction.table) x y) =
      P.field.complexEmbedding ((P.interaction.table x0 x0)⁻¹ * s⁻¹) *
        P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) := by
    intro x y
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← map_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ hs]
  refine ⟨(P.interaction.table x0 x0)⁻¹, inv_ne_zero ht, rescaleLift Lf hγ hu hD, hdiag, rfl, fun x y => ?_⟩
  -- the scaled entry lies in the field of the code and is a root of unity
  set z := P.field.complexEmbedding (((P.interaction.table x0 x0)⁻¹ • Matrix.of P.interaction.table) x y) with hz
  have hzmem : z ∈ genField L := by
    rw [hz]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul, map_inv₀, he]
    exact IntermediateField.mul_mem _ (IntermediateField.inv_mem _ (val_mem_genField L _)) (val_mem_genField L _)
  have hztor : Tor z := by
    have hent' : z = (rescaleLift Lf hγ hu hD).scale * (rescaleLift Lf hγ hu hD).rowPhase x *
        (rescaleLift Lf hγ hu hD).colPhase y *
        (rescaleLift Lf hγ hu hD).core ((rescaleLift Lf hγ hu hD).rowClass x)
          ((rescaleLift Lf hγ hu hD).colClass y) :=
      (rescaleLift Lf hγ hu hD).entry x y
    have h : IsTorsion z := by
      rw [hent']
      exact ((IsTorsion.mul ⟨1, one_pos, one_pow 1⟩ ((rescaleLift Lf hγ hu hD).rowPhase_torsion x)).mul
        ((rescaleLift Lf hγ hu hD).colPhase_torsion y)).mul ((rescaleLift Lf hγ hu hD).core_torsion _ _)
    exact h
  rcases ordLAt_cases pf c with hT | hT
  · obtain ⟨-, hr, -, -, -, -⟩ := id hd
    change c.rows = q at hr
    have he2 : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
        P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) := fun x y => he' x y
    have h0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) x0.isLt
    obtain ⟨E1, -⟩ := periodB_eqs (D := fun x y => P.field.complexEmbedding (P.interaction.table x y)) hL hr he2 h0 hT
    have hz' : z = P.field.complexEmbedding (P.interaction.table x0 x0)⁻¹ *
        P.field.complexEmbedding (P.interaction.table x y) := by
      rw [hz]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul]
    have hne : P.field.complexEmbedding (P.interaction.table x0 x0) ≠ 0 := (map_ne_zero _).2 ht
    rw [hz', map_inv₀, mul_pow, inv_pow, E1 x y, ← E1 x0 x0, inv_mul_cancel₀ (pow_ne_zero _ hne)]
  · have hhalf := pow_half_ordL hL hzmem hztor
    rw [hT, ordL_eq c, pow_mul', hhalf, one_pow]

/-- `exists_codeNormalLiftAt` at the period of the procedure. -/
theorem exists_codeNormalLift {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) {c : SheetCode}
    (hd : Denotes c (.ordinary P)) :
    ∃ s : P.field.K, s ≠ 0 ∧ ∃ Lf : OrdinaryLift fun x y =>
        P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y),
      (∀ a, Lf.core a a = 1) ∧ Lf.scale = 1 ∧
        ∀ x y, P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) ^ ordL c = 1 :=
  exists_codeNormalLiftAt codePeriod (q := q) (P := P) (hS := hS) (c := c) (hd := hd)

end SymPlGH.Decision.Compile.Bal.OrdPal
