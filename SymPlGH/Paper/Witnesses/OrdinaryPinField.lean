module

public import SymPlGH.Paper.Witnesses.OrdinaryPinSheet
public import SymPlGH.Structure.Sheet.Extension
public import SymPlGH.Evaluation.Ordinary.Normal

/-!
# The extended presentation of an ordinary sheet

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. The normalized lift
`D(x, y) = μ θ_x θ_y H(a x, a y)` (`H(c, c) = 1`) and the roots `ζ_c = exp(2πi / p_c)` lie in one
exact field `F` containing the coefficient field (`exists_pinField`). Over `F` the sheet has the
sheet form with all its constants (`PinSheet`), and the twin extension is a presentation
`P♯` (`pinPresentation`) whose ordinary problem is in FP when the library of `D` with the class
indicators has finite type (`hasPolynomialTimeAlgorithm_pinPresentation`): it is an ordinary
lift (`extLift`) with a nonzero odd moment and finite raw type, so the evaluator of the odd
branch applies.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.FiniteType SymPlGH.Assembly
open SymPlGH.Evaluation.Parity SymPlGH.Hardness.Ordinary
open scoped BigOperators

/-- A complex number with a positive power one is algebraic. -/
theorem isAlgebraic_of_torsion {z : ℂ} (hz : IsTorsion z) : IsAlgebraic ℚ z := by
  obtain ⟨n, hn, h⟩ := hz
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hn 1, ?_⟩
  simp [h]

/-- **The sheet data over an exact field.** A table `A` on `q` colours over `K` in sheet form with
unit core diagonal, phases of an even period `T`, classes of size `t`, a class `a₀` with a
nonzero odd moment `W_{a₀}(r)`, and primitive roots `ζ_c` of the primes `p_c = pinPrime T c`. -/
structure PinSheet (K : Type) [Field K] (q o : ℕ) (A : Matrix (Fin q) (Fin q) K) where
  a : Fin q → Fin o
  θ : Fin q → K
  μ : K
  H : Matrix (Fin o) (Fin o) K
  hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y)
  hH : ∀ c, H c c = 1
  hH0 : ∀ c c', H c c' ≠ 0
  hμ : μ ≠ 0
  T : ℕ
  hT0 : 0 < T
  hTeven : Even T
  hθ : ∀ x, θ x ^ T = 1
  t : ℕ
  ht : ∀ c, (Finset.univ.filter fun x => a x = c).card = t
  ht0 : (t : K) ≠ 0
  ζ : Fin o → K
  hprim : ∀ c, IsPrimitiveRoot (ζ c) (pinPrime T c)
  a₀ : Fin o
  r : ℕ
  hr : Odd r
  hW : classMoment a θ a₀ r ≠ 0

section Field

variable {q : ℕ} (P : Presentation q)
  (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))

/-- The algebraic constants of the extension: the normalized phases, the normalized core and the
roots. -/
noncomputable def pinConstants : Fin q ⊕ (Fin L.order × Fin L.order) ⊕ Fin L.order → ℂ
  | .inl x => (normalizeLift L).rowPhase x
  | .inr (.inl cc) => (normalizeLift L).core cc.1 cc.2
  | .inr (.inr c) => pinRoot (pinPeriod L) c

theorem pinConstants_algebraic (i : Fin q ⊕ (Fin L.order × Fin L.order) ⊕ Fin L.order) :
    IsAlgebraic ℚ (pinConstants P L i) := by
  rcases i with x | cc | c
  · exact isAlgebraic_of_torsion ((normalizeLift L).rowPhase_torsion x)
  · exact isAlgebraic_of_torsion ((normalizeLift L).core_torsion cc.1 cc.2)
  · exact isAlgebraic_of_torsion ⟨_, (pinPrime_prime _ c).pos,
      (pinRoot_primitive _ c).pow_eq_one⟩

/-- **The field of the extension** (Section 48): an exact field containing the
coefficient field, the normalized phases and core, and the roots. -/
structure PinField where
  F : ExactFieldPresentation
  ι : P.field.K →ₐ[ℚ] F.K
  hι : ∀ x, F.complexEmbedding (ι x) = P.field.complexEmbedding x
  w : Fin q ⊕ (Fin L.order × Fin L.order) ⊕ Fin L.order → F.K
  hw : ∀ i, F.complexEmbedding (w i) = pinConstants P L i

theorem exists_pinField : Nonempty (PinField P L) := by
  obtain ⟨F, ι, w, hι, hw⟩ :=
    PlanarCounting.Statement.ExactFieldPresentation.exists_extension_of_isAlgebraic P.field
      (pinConstants P L) (pinConstants_algebraic P L)
  exact ⟨⟨F, ι, hι, w, hw⟩⟩

variable {P L} (R : PinField P L)

/-- The table of the coefficient field read in the field of the extension. -/
noncomputable abbrev pinTable : Matrix (Fin q) (Fin q) R.F.K :=
  fun x y => R.ι (P.interaction.table x y)

/-- The roots of the extension in its field. -/
noncomputable abbrev pinZeta (c : Fin L.order) : R.F.K := R.w (.inr (.inr c))

/-- The copy phases in the field of the extension. -/
noncomputable abbrev pinPhase : Fin q → (Fin L.order → Fin (extB L)) → R.F.K :=
  copyPhase L.rowClass (pinZeta R)

theorem complexEmbedding_pinPhase (x : Fin q) (α : Fin L.order → Fin (extB L)) :
    R.F.complexEmbedding (pinPhase R x α) = extPhase L x α := by
  simp only [pinPhase, extPhase, copyPhase, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs
  · exact map_one _
  · rw [map_pow, pinZeta, R.hw]; rfl

/-- **The extended presentation**: the twin extension of the table over the field of the
extension, on the colours `Fin q♯`. -/
noncomputable def pinPresentation : Presentation (extCount L) where
  field := R.F
  interaction :=
    { table := fun i j => twinExtension (pinTable R) (pinPhase R)
        ((extEquiv L).symm i) ((extEquiv L).symm j)
      symmetric := fun i j => by
        simp only [twinExtension, pinTable]
        rw [P.interaction.symmetric]
        ring }

theorem complexEmbedding_pinPresentation (i j : Fin (extCount L)) :
    (pinPresentation R).field.complexEmbedding ((pinPresentation R).interaction.table i j) =
      extTable L i j := by
  change R.F.complexEmbedding (twinExtension (pinTable R) (pinPhase R) _ _) = _
  simp only [twinExtension, pinTable, map_mul, R.hι, complexEmbedding_pinPhase, extTable,
    extMatrix, Matrix.of_apply]

/-- **The extended presentation is in FP** when the library of the sheet with the class
indicators has finite type (Section 48, Section 17 and Theorem 17.1). -/
theorem hasPolynomialTimeAlgorithm_pinPresentation
    (evaluate : SymPlGH.Evaluation.Ordinary.TypedParityEvaluation)
    (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0)
    (test : ClassIndicatorFRT (Matrix.of P.interaction.table) L.rowClass) :
    HasPolynomialTimeAlgorithm (pinPresentation R) := by
  have hD' := complexEmbedding_pinPresentation R
  let L' := extLift L hD'
  have finite : EdgeProblem.FRT (.ordinary (pinPresentation R)) := by
    change OrdinaryFRT (Matrix.of (pinPresentation R).interaction.table)
    rw [← ordinaryFRT_map_iff _ (pinPresentation R).field.complexEmbedding]
    have h := ordinaryFRT_extTable L
      ((classIndicatorFRT_map_iff P.field.complexEmbedding _ _).mpr test)
    convert h using 1
    ext i j
    exact hD' i j
  refine SymPlGH.Evaluation.Ordinary.hasPolynomialTimeAlgorithm_of_oddMoment evaluate
    (pinPresentation R) L' finite ?_
  intro hvan
  obtain ⟨a, n, hn, hne⟩ := exists_oddMoment_extLift L hD' odd
  exact hne (hvan a n hn)

theorem complexEmbedding_injective_pin : Function.Injective R.F.complexEmbedding :=
  R.F.complexEmbedding.injective

theorem pin_nonempty {q' : ℕ} {D : Fin q' → Fin q' → ℂ} (L : OrdinaryLift D) :
    Nonempty (Fin q') := by
  obtain ⟨x, -⟩ : Nonempty {x // L.rowClass x = ⟨0, L.order_pos⟩} := by
    rw [← Fintype.card_pos_iff, L.row_card]
    exact L.rowSize_pos
  exact ⟨x⟩

/-- The class moment read in `ℂ` is the moment of the normalized lift. -/
theorem complexEmbedding_classMoment (c : Fin L.order) (d : ℕ) :
    R.F.complexEmbedding (classMoment L.rowClass (fun x => R.w (.inl x)) c d) =
      liftMoment (normalizeLift L) c d := by
  simp only [classMoment, liftMoment, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = if L.rowClass x = c then (normalizeLift L).rowPhase x ^ d else 0
  split_ifs
  · rw [map_pow, R.hw]; rfl
  · exact map_zero R.F.complexEmbedding

/-- **The sheet data over the field of the extension**, from a nonzero odd moment of the
normalized lift. -/
noncomputable def pinSheet (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0) :
    PinSheet R.F.K q L.order (pinTable R) :=
  haveI := pin_nonempty L
  let x₀ : Fin q := Classical.arbitrary _
  let θ : Fin q → R.F.K := fun x => R.w (.inl x)
  let H : Matrix (Fin L.order) (Fin L.order) R.F.K := fun c c' => R.w (.inr (.inl (c, c')))
  let μ : R.F.K := pinTable R x₀ x₀ * (θ x₀ ^ 2)⁻¹
  have hθc : ∀ x, R.F.complexEmbedding (θ x) = (normalizeLift L).rowPhase x := fun x => R.hw _
  have hHc : ∀ c c', R.F.complexEmbedding (H c c') = (normalizeLift L).core c c' :=
    fun c c' => R.hw _
  have hβ0 : ∀ x, (normalizeLift L).rowPhase x ≠ 0 :=
    fun x => IsTorsion.ne_zero ((normalizeLift L).rowPhase_torsion x)
  have hentry : ∀ x y, P.field.complexEmbedding (P.interaction.table x y) =
      (normalizeLift L).scale * (normalizeLift L).rowPhase x * (normalizeLift L).rowPhase y *
        (normalizeLift L).core (L.rowClass x) (L.rowClass y) := by
    intro x y
    rw [(normalizeLift L).entry x y]
    have hc := (normalizeLift L).class_eq
    have hp := (normalizeLift L).phase_eq
    rw [← hc, ← hp]
    rfl
  have hμc : R.F.complexEmbedding μ = (normalizeLift L).scale := by
    have hd0 : (normalizeLift L).core (L.rowClass x₀) (L.rowClass x₀) = 1 :=
      normalizeLift_core_diag L _
    simp only [μ, pinTable, map_mul, map_inv₀, map_pow, R.hι, hθc, hentry, hd0]
    field_simp [hβ0 x₀]
  have hdiag : ∀ c, (normalizeLift L).core c c = 1 := normalizeLift_core_diag L
  { a := L.rowClass
    θ := θ
    μ := μ
    H := H
    hA := fun x y => by
      apply complexEmbedding_injective_pin R
      simp only [pinTable, map_mul, R.hι, hθc, hHc, hμc, hentry]
    hH := fun c => by
      apply complexEmbedding_injective_pin R
      rw [hHc, map_one]
      exact hdiag c
    hH0 := fun c c' h => by
      have := hHc c c'
      rw [h, map_zero] at this
      exact IsTorsion.ne_zero ((normalizeLift L).core_torsion c c') this.symm
    hμ := fun h => by
      have := hμc
      rw [h, map_zero] at this
      exact (normalizeLift L).scale_ne_zero this.symm
    T := pinPeriod L
    hT0 := (normalizeLift L).toPeriodicLift.period_pos
    hTeven := lift_period_even (normalizeLift L)
    hθ := fun x => by
      apply complexEmbedding_injective_pin R
      rw [map_pow, hθc, map_one]
      exact lift_rowPhase_pow_period (normalizeLift L) x
    t := L.rowSize
    ht := fun c => by
      rw [← L.row_card c, Fintype.card_subtype]
    ht0 := fun h => by
      have h' := congrArg R.F.complexEmbedding h
      rw [map_natCast, map_zero] at h'
      exact (Nat.cast_ne_zero.mpr L.rowSize_pos.ne') h'
    ζ := pinZeta R
    hprim := fun c => by
      have h := pinRoot_primitive (pinPeriod L) c
      have hw : R.F.complexEmbedding (pinZeta R c) = pinRoot (pinPeriod L) c := R.hw _
      rw [← hw] at h
      exact (IsPrimitiveRoot.map_iff_of_injective (complexEmbedding_injective_pin R)).mp h
    a₀ := Classical.choose odd
    r := Classical.choose (Classical.choose_spec odd)
    hr := (Classical.choose_spec (Classical.choose_spec odd)).1
    hW := fun h => by
      have := complexEmbedding_classMoment R (Classical.choose odd)
        (Classical.choose (Classical.choose_spec odd))
      rw [h, map_zero] at this
      exact (Classical.choose_spec (Classical.choose_spec odd)).2 this.symm }

end Field

end SymPlGH.Paper.Witnesses
