module

public import SymPlGH.Structure.Primary.SheetRays
public import SymPlGH.Problem.Native.NativeMomentTorsion
public import SymPlGH.Problem.NormalizedMomentRootResources
public import SymPlGH.Problem.TwoSorted.TwoSortedTerminalRootProducts
public import SymPlGH.Structure.Primary.Powers
public import SymPlGH.Evaluation.Sorted

/-!
# The primary split at a sorted sheet with finite raw type

Theorems 29.1 and 11.1: the field
`Frontier.sortedEvaluation` reduced to the moment laws of Theorem 10.1.

* `nativeBinary_hasTorsionRatios_of_sortedFRT`: parallel powers make every
  actual binary of the oriented native tables flat;
* `normalizedMomentResources_of_sortedFRT`: the nonzero normalized moments
  are roots of unity of one common order (Section 6), through
  `leftMoment_ratios_of_phaseTwin`;
* `hadamard_of_gauge`: the core read in the coefficient field is complex
  Hadamard;
* `FieldsNecessity`: the moment laws of Theorem 10.1 from finite
  type of the moment diagrams `P_h` at the split of Theorem 10.1;
* `primaryNecessity_of_fields`, `sortedEvaluation_of_fields`:
  `PrimaryNecessity` and `Frontier.sortedEvaluation` from `FieldsNecessity`,
  with the split from `exists_primarySplit_of_finiteRays` (Theorem 9.2) and
  finite type of the moment diagrams from `finite_unmarkedNormalizedRays_of_lift`
  (Theorem 29.1).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Primary

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix BigOperators

/-- The core read in the coefficient field is complex Hadamard when the
complex core of the lift is, up to torsion gauges (for Corollary 11.6). -/
theorem hadamard_of_gauge {F : ExactFieldPresentation} {q h : ℕ} (hPos : 0 < h) (qPos : 0 < q)
    (core : Fin q → Fin q → F.K) (L : Matrix (Fin q) (Fin q) ℂ)
    (had : L * L.conjTranspose = (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (Ltors : ∀ a b, L a b ^ h = 1) (ρ σ : Fin q → ℂ) (hρ : ∀ a, ρ a ^ h = 1)
    (hσ : ∀ b, σ b ^ h = 1)
    (gauge : ∀ a b, F.complexEmbedding (core a b) = ρ a * L a b * σ b) :
    (Matrix.of fun i j => F.complexEmbedding (core i j)).IsHadamard := by
  have tors (a b : Fin q) : F.complexEmbedding (core a b) ^ h = 1 := by
    rw [gauge, mul_pow, mul_pow, hρ, Ltors, hσ, one_mul, one_mul]
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    rw [Unitary.mem_iff]
    exact ⟨by rw [mul_comm]; exact mul_star_of_pow hPos (tors i j), mul_star_of_pow hPos (tors i j)⟩
  · ext i i'
    have entry := congrFun (congrFun had i) i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at entry
    rw [Fintype.card_fin]
    change ∑ j, F.complexEmbedding (core i j) * star (F.complexEmbedding (core i' j)) =
      (q : ℂ) * (1 : Matrix (Fin q) (Fin q) ℂ) i i'
    rw [Matrix.one_apply]
    simp only [gauge, star_mul]
    have : ∀ j, ρ i * L i j * σ j * (star (σ j) * (star (L i' j) * star (ρ i'))) =
        ρ i * star (ρ i') * (L i j * star (L i' j)) * (σ j * star (σ j)) := fun j => by ring
    simp only [this, mul_star_of_pow hPos (hσ _), mul_one, ← Finset.mul_sum, entry]
    by_cases e : i = i'
    · subst e; simp only [ite_true, mul_one]; rw [mul_star_of_pow hPos (hρ i), one_mul]
    · simp [e]
  · rw [Fintype.card_fin]
    exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr qPos.ne')

end SymPlGH.Structure.Primary

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Structure.Primary
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- Parallel powers at two marks: under physical finite raw type every actual
binary of the oriented native tables has torsion ratios. -/
theorem nativeBinary_hasTorsionRatios_of_sortedFRT [Nonempty (Fin l)] [Nonempty (Fin r)]
    {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (frt : SortedFRT (Matrix.of B))
    (A : Matrix (Fin (l + r)) (Fin (l + r)) F.K)
    (actual : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A) :
    HasTorsionRatios (fun p : Fin (l + r) × Fin (l + r) => A p.1 p.2) := by
  have frame := D.finite_nativeOrientedBinaryRays_of_sortedFRT live scaled frt
  let read : Matrix (Fin (l + r)) (Fin (l + r)) F.K →ₗ[F.K]
      (Fin (l + r) × Fin (l + r) → F.K) :=
    { toFun := fun M p => M p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply hasTorsionRatios_of_finite_powerRays
  apply (finite_projectiveRay_image F.K read _ frame).subset
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨_, ⟨Matrix.of fun i i' => A i i' ^ (j + 1), actual.pointwise_pow (j + 1) (by omega),
    rfl⟩, rfl⟩

/-- Corollary 7.4(i):
under physical finite raw type the nonzero normalized moments of both shores
are roots of unity of one common order. -/
theorem normalizedMomentResources_of_sortedFRT [Nonempty (Fin l)] [Nonempty (Fin r)]
    {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (frt : SortedFRT (Matrix.of B))
    (couponPositive : 0 < D.couponExponent) (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1)
    (leftOnto : Function.Surjective D.leftClass) (rightOnto : Function.Surjective D.rightClass)
    {exponent : ℕ} (exponentPos : 0 < exponent)
    (leftUnit : ∀ a, D.leftPhase a ^ (exponent + 1) = 1)
    (rightUnit : ∀ b, D.rightPhase b ^ (exponent + 1) = 1)
    {leftSize rightSize : F.K} (LeftLive : leftSize ≠ 0) (RightLive : rightSize ≠ 0)
    (leftBalanced : ∀ i, (∑ a : Fin l with D.leftClass a = i, (1 : F.K)) = leftSize)
    (rightBalanced : ∀ j, (∑ b : Fin r with D.rightClass b = j, (1 : F.K)) = rightSize)
    {scale : F.K} (scaleLive : scale ≠ 0)
    (rows : ∀ i i', ∑ j, D.core i j * D.core i' j ^ exponent = if i = i' then scale else 0)
    (columns : ∀ j j', ∑ i, D.core i j * D.core i j' ^ exponent = if j = j' then scale else 0) :
    Nonempty (ProductRootResources D.normalizedCompletedPresentation) := by
  have torsion := D.nativeBinary_hasTorsionRatios_of_sortedFRT live scaled frt
  have leftActual := D.leftNativePhasedTwin_actual rightSize scale RightLive scaleLive
    exponent exponentPos rightUnit rightBalanced rows
  have rightActual := D.shoreExchanged.leftNativePhasedTwin_actual leftSize scale LeftLive scaleLive
    exponent exponentPos leftUnit leftBalanced columns
  apply D.normalizedMomentResources_of_ratios
  · exact D.leftMoment_ratios_of_phaseTwin leftActual leftUnit couponPositive periodic
      leftOnto (Classical.arbitrary _) torsion
  · exact D.shoreExchanged.leftMoment_ratios_of_phaseTwin rightActual rightUnit couponPositive
      (fun j i => periodic i j) rightOnto (Classical.arbitrary _) (D.swapped_binary_torsion torsion)

end SymPlGH.TwoSorted.TwinPhaseCompletionData

namespace SymPlGH.Evaluation.Sorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.Structure.Primary SymPlGH.FiniteType SymPlGH.Assembly
open scoped Classical Matrix BigOperators

end SymPlGH.Evaluation.Sorted
