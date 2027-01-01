module

public import SymPlGH.Evaluation.Ordinary.Components
public import SymPlGH.Evaluation.Ordinary.OrderOne
public import SymPlGH.Evaluation.Parity.Moments
public import SymPlGH.Evaluation.Parity.DuplicatePresentation
public import SymPlGH.Problem.EdgeScaleAlgorithm

/-!
# The normal form of the typed parity branch

Theorem 17.1, when some odd `W(n)` is nonzero: the typed
construction of Section 17 is applied with `c₀ = 1`, diagonal square roots one,
class size at least two and the empty list of extra unaries, and the
answer is multiplied by `a^{|E|} d^{-|V|}`.

* `ordinaryFRT_edgeScale`: a nonzero edge scalar keeps finite
  raw type.
* `TypedParityEvaluation`: the typed parity evaluator of Theorem 17.1 at the
  hypotheses of Section 17 with `c₀ = 1`, unit diagonal, class size at least
  two and order at least two, with records on connected inputs over an
  extension field.
* `hasPolynomialTimeAlgorithm_of_typedParity`: a presentation with a
  lift of order at least two, finite raw type and a nonzero odd moment
  after the diagonal normalization is in FP, given
  `TypedParityEvaluation`. The external scalar is removed by an edge scale
  by the inverse of one diagonal entry, the remaining unit-modulus scalar is
  absorbed into the phases, and every colour is duplicated once.

The duplication is applied unconditionally: Lemma 6.7 duplicates only at
class size one, but duplication at any class size gives class size at least
two with the same branch and the same complexity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Parity SymPlGH.Hardness.Ordinary
open scoped BigOperators

section Scale

variable {C K : Type} [Fintype C] [Field K]

open PlanarHom SymPlGH in
/-- Scaling every edge interaction by `c` scales the value of a graph by `c` to the number of
    edges. -/
theorem boundaryGraphValue_edgeScale {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (M : Matrix C C K) (c : K) (x : Fin n → C) :
    boundaryGraphValue G (fun _ => c • M) (fun _ => 1) x =
      c ^ Fintype.card E * boundaryGraphValue G (fun _ => M) (fun _ => 1) x := by
  unfold boundaryGraphValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  ring

/-- Every marked tensor of `c • M` is a scalar multiple of one of `M`. -/
theorem ordinaryMarkedTensors_smul (M : Matrix C C K) (c : K) (m : ℕ) {f : (Fin m → C) → K}
    (hf : f ∈ ordinaryMarkedTensors (c • M) m) :
    ∃ k : ℕ, ∃ g ∈ ordinaryMarkedTensors M m, f = c ^ k • g := by
  obtain ⟨V, E, _, _, G, draw, A, hA, rfl⟩ := hf
  have hA' : A = fun _ => c • M := funext fun e => hA e
  subst hA'
  refine ⟨Fintype.card E, SymPlGH.boundaryGraphValue G (fun _ => M) (fun _ => 1),
    ⟨V, E, inferInstance, inferInstance, G, draw, fun _ => M, fun _ => rfl, rfl⟩, ?_⟩
  funext x
  rw [boundaryGraphValue_edgeScale]
  rfl

/-- **Edge scaling keeps finite raw type** (the external scalar of
Theorem 17.1). -/
theorem ordinaryFRT_smul (M : Matrix C C K) {c : K} (hc : c ≠ 0) (finite : OrdinaryFRT M) :
    OrdinaryFRT (c • M) := by
  intro n m occ surj
  refine (finite n m occ surj).subset ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  obtain ⟨k, g, hg, rfl⟩ := ordinaryMarkedTensors_smul M c m hf
  refine ⟨equalityPullback occ g, ⟨g, hg, rfl⟩, ?_⟩
  rw [LinearMap.map_smul, projectiveRay_smul_nonzero K _ (pow_ne_zero _ hc)]

/-- An ordinary edge problem with finite rank stays so after scaling by a nonzero `c`. -/
theorem ordinaryFRT_edgeScale {q : ℕ} (P : Presentation q) {c : P.field.K} (hc : c ≠ 0)
    (finite : EdgeProblem.FRT (.ordinary P)) : EdgeProblem.FRT (.ordinary (P.edgeScale c)) := by
  have : Matrix.of (P.edgeScale c).interaction.table = c • Matrix.of P.interaction.table := by
    ext i j
    rfl
  change OrdinaryFRT (Matrix.of (P.edgeScale c).interaction.table)
  rw [this]
  exact ordinaryFRT_smul _ hc finite

end Scale

section Rescale

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- The lift of `D' = u D` when `u a = γ²` for a torsion `γ`: the phases
multiplied by `γ` and scale one. -/
def rescaleLift (L : OrdinaryLift D) {D' : Fin q → Fin q → ℂ} {u γ : ℂ} (hγ : IsTorsion γ)
    (hu : u * L.scale = γ * γ) (hD : ∀ x y, D' x y = u * D x y) : OrdinaryLift D' where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.rowClass
  colClass := L.colClass
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  row_card := L.row_card
  col_card := L.col_card
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase x := γ * L.rowPhase x
  colPhase y := γ * L.colPhase y
  core := L.core
  rowPhase_torsion x := IsTorsion.mul hγ (L.rowPhase_torsion x)
  colPhase_torsion y := IsTorsion.mul hγ (L.colPhase_torsion y)
  core_torsion := L.core_torsion
  hadamard := L.hadamard
  entry x y := by
    rw [hD, L.entry x y]
    linear_combination (L.rowPhase x * L.colPhase y * L.core (L.rowClass x) (L.colClass y)) * hu
  class_eq := L.class_eq
  phase_eq := by rw [L.phase_eq]
  core_symmetric := L.core_symmetric

/-- The lift moments of a rescaled lift are the rescaled lift moments. -/
theorem liftMoment_rescaleLift (L : OrdinaryLift D) {D' : Fin q → Fin q → ℂ} {u γ : ℂ}
    (hγ : IsTorsion γ) (hu : u * L.scale = γ * γ) (hD : ∀ x y, D' x y = u * D x y)
    (a : Fin L.order) (n : ℕ) :
    liftMoment (rescaleLift L hγ hu hD) a n = γ ^ n * liftMoment L a n := by
  unfold liftMoment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if L.rowClass x = a then (γ * L.rowPhase x) ^ n else 0) = _
  split_ifs <;> simp [mul_pow]

/-- The lift moments of a duplicated lift are the duplicated lift moments. -/
theorem liftMoment_dupLift (L : OrdinaryLift D) (a : Fin L.order) (n : ℕ) :
    liftMoment (dupLift (d := 2) L two_pos) a n = 2 * liftMoment L a n := by
  unfold liftMoment
  change (∑ i : Fin (q * 2), if L.rowClass (coverMap q 2 i) = a then
      L.rowPhase (coverMap q 2 i) ^ n else 0) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [coverMap, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum]

end Rescale

/-- **The typed parity evaluator** (Theorem 17.1) at the hypotheses
of Section 17 as supplied by Theorem 17.1: `c₀ = 1`, diagonal square roots
one, class size at least two, order at least two, physical finite raw
type and a nonzero odd moment; the extra unary list is empty. The records
are issued on nonempty connected inputs and live over an extension of the
coefficient field. -/
def TypedParityEvaluation : Prop :=
  ∀ {q : ℕ} (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)),
    L.scale = 1 → (∀ a, L.core a a = 1) → 2 ≤ L.rowSize → 2 ≤ L.order →
    EdgeProblem.FRT (.ordinary P) → (∃ a n, Odd n ∧ liftMoment L a n ≠ 0) →
    TypedParityConnectedRecords P

/-- **(Theorem 17.1), the odd branch, from the typed parity evaluator.** -/
theorem hasPolynomialTimeAlgorithm_of_typedParity (evaluate : TypedParityEvaluation)
    {q : ℕ} (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (order : 2 ≤ L.order) (finite : EdgeProblem.FRT (.ordinary P))
    (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0) :
    HasPolynomialTimeAlgorithm P := by
  set N := normalizeLift L
  -- a colour exists
  obtain ⟨x0⟩ : Nonempty (Fin q) := by
    obtain ⟨a, n, _, hne⟩ := odd
    by_contra empty
    apply hne
    unfold liftMoment
    rw [not_nonempty_iff] at empty
    exact Finset.sum_of_isEmpty _
  set s := P.interaction.table x0 x0
  have embs : P.field.complexEmbedding s = N.scale * N.rowPhase x0 * N.rowPhase x0 := by
    rw [OrdinaryLift.entry' N x0 x0, normalizeLift_core_diag, mul_one]
  have hβ0 : N.rowPhase x0 ≠ 0 := IsTorsion.ne_zero (N.rowPhase_torsion x0)
  have hs : s ≠ 0 := by
    intro zero
    rw [zero, map_zero] at embs
    exact N.scale_ne_zero (by
      have := embs.symm
      simp only [mul_eq_zero, hβ0, or_false] at this
      exact this)
  -- the edge scale by `s⁻¹`
  set P1 := P.edgeScale s⁻¹
  set γ := (N.rowPhase x0)⁻¹
  have hγ : IsTorsion γ := IsTorsion.inv (N.rowPhase_torsion x0)
  have hu : P.field.complexEmbedding s⁻¹ * N.scale = γ * γ := by
    rw [map_inv₀, embs]
    simp only [γ]
    field_simp [N.scale_ne_zero, hβ0]
  have hD : ∀ x y, P.field.complexEmbedding (P1.interaction.table x y) =
      P.field.complexEmbedding s⁻¹ * P.field.complexEmbedding (P.interaction.table x y) :=
    fun x y => map_mul _ _ _
  let L1 := rescaleLift N hγ hu hD
  let L2 := dupLift (d := 2) L1 two_pos
  have two : (2 : P.field.K) ≠ 0 := by
    refine (map_ne_zero P.field.complexEmbedding).mp ?_
    rw [map_ofNat]
    norm_num
  have finite2 : EdgeProblem.FRT (.ordinary (dupPresentation P1 2)) :=
    (frt_dupPresentation_iff P1 2 (by exact_mod_cast two)).mpr
      (ordinaryFRT_edgeScale P (inv_ne_zero hs) finite)
  have odd2 : ∃ a n, Odd n ∧ liftMoment L2 a n ≠ 0 := by
    obtain ⟨a, n, hn, hne⟩ := odd
    refine ⟨a, n, hn, ?_⟩
    change liftMoment (dupLift (d := 2) L1 two_pos) a n ≠ 0
    rw [liftMoment_dupLift L1 a n, liftMoment_rescaleLift]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ (IsTorsion.ne_zero hγ)) hne)
  have records := evaluate (dupPresentation P1 2) L2 rfl (normalizeLift_core_diag L)
    (by change 2 ≤ L.rowSize * 2; have := L.rowSize_pos; omega) order finite2 odd2
  have dup := hasPolynomialTimeAlgorithm_of_typedParityConnectedRecords _ records
  have scaled := (hasPolynomialTimeAlgorithm_dupPresentation_iff P1 2 (by exact_mod_cast two)).mp dup
  exact (edgeScale_hasPolynomialTimeAlgorithm_iff P s⁻¹ (inv_ne_zero hs)).mp scaled

/-- **(Theorem 17.1), the odd branch** (with order one by Theorem 17.1). -/
theorem hasPolynomialTimeAlgorithm_of_oddMoment (evaluate : TypedParityEvaluation)
    {q : ℕ} (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (finite : EdgeProblem.FRT (.ordinary P))
    (odd : ¬ OddMomentsVanish (normalizeLift L)) : HasPolynomialTimeAlgorithm P := by
  by_cases one : L.order = 1
  · exact hasPolynomialTimeAlgorithm_of_orderOne P L one
  · have order : 2 ≤ L.order := by have := L.order_pos; omega
    refine hasPolynomialTimeAlgorithm_of_typedParity evaluate P L order finite ?_
    unfold OddMomentsVanish at odd
    push Not at odd
    obtain ⟨a, n, hn, hne⟩ := odd
    exact ⟨a, n, hn, hne⟩

end SymPlGH.Evaluation.Ordinary
