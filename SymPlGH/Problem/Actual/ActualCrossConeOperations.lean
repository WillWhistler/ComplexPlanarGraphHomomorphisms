module

public import SymPlGH.Core.AffinePolynomialBimap
public import SymPlGH.Problem.Actual.ActualCrossCone
public import SymPlGH.Problem.Actual.ActualTypedBinaryComposition

/-!
# Polynomial operations on typed gadget cones

Series contraction, parallel product and scaling preserve the
closure of the actual cone. The source cases use planar
compositions and keep the shared shore of the one summed vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH MvPolynomial
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- Compose tables at a shared typed port. -/
def shoreSeries {s m t : Fin 2} (A : Dom s × Dom m → Qbar) (B : Dom m × Dom t → Qbar) :
    Dom s × Dom t → Qbar :=
  fun p => ∑ z : Dom m, A (p.1,z) * B (z,p.2)

/-- The actual binary cones are closed under series composition. -/
theorem actualBinaryCone_series {s m t : Fin 2} {A : Dom s × Dom m → Qbar}
    {B : Dom m × Dom t → Qbar} (hA : A ∈ D.actualBinaryCone s m) (hB : B ∈ D.actualBinaryCone m t) :
    shoreSeries A B ∈ D.actualBinaryCone s t := by
  rcases hA with ⟨⟨a, G⟩, rfl⟩
  rcases hB with ⟨⟨b, H⟩, rfl⟩
  refine ⟨⟨a*b, G.series H⟩, ?_⟩
  funext xy
  change (a*b) * F.intoQbar (D.actualBinaryValue (G.series H) xy.1.val xy.2.val) =
    ∑ z : Dom m,
      (a * F.intoQbar (D.actualBinaryValue G xy.1.val z.val)) *
        (b * F.intoQbar (D.actualBinaryValue H z.val xy.2.val))
  rw [D.actualBinaryValue_series, restrictedSeriesTable_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

/-- The actual binary cone is closed under parallel composition. -/
theorem actualBinaryCone_parallel {s t : Fin 2} {A B : Dom s × Dom t → Qbar}
    (hA : A ∈ D.actualBinaryCone s t) (hB : B ∈ D.actualBinaryCone s t) :
    A * B ∈ D.actualBinaryCone s t := by
  rcases hA with ⟨⟨a, G⟩, rfl⟩
  rcases hB with ⟨⟨b, H⟩, rfl⟩
  refine ⟨⟨a*b, G.parallel H⟩, ?_⟩
  funext xy
  change (a*b) * F.intoQbar (D.actualBinaryValue (G.parallel H) xy.1.val xy.2.val) = _
  rw [D.actualBinaryValue_parallel, map_mul]
  simp only [Pi.mul_apply]
  ring

/-- The closures of the actual binary cones are closed under series contraction. -/
theorem polynomialClosure_actualBinaryCone_series {s m t : Fin 2}
    {A : Dom s × Dom m → Qbar} {B : Dom m × Dom t → Qbar}
    (hA : A ∈ polynomialClosure (D.actualBinaryCone s m))
    (hB : B ∈ polynomialClosure (D.actualBinaryCone m t)) :
    shoreSeries A B ∈ polynomialClosure (D.actualBinaryCone s t) := by
  refine polynomialClosure_binop_mem shoreSeries ?_ ?_
    (fun _ hX _ hY => D.actualBinaryCone_series hX hY) hA hB
  · intro Y
    refine ⟨fun p => ∑ z : Dom m, X (p.1,z) * C (Y (z,p.2)), fun X₀ => ?_⟩
    funext xy
    simp only [shoreSeries, polynomialTupleMap, map_sum, map_mul, eval_X, eval_C]
  · intro X₀
    refine ⟨fun p => ∑ z : Dom m, C (X₀ (p.1,z)) * X (z,p.2), fun Y => ?_⟩
    funext xy
    simp only [shoreSeries, polynomialTupleMap, map_sum, map_mul, eval_X, eval_C]

/-- The closure of an actual binary cone is closed under parallel composition. -/
theorem polynomialClosure_actualBinaryCone_parallel {s t : Fin 2} {A B : Dom s × Dom t → Qbar}
    (hA : A ∈ polynomialClosure (D.actualBinaryCone s t))
    (hB : B ∈ polynomialClosure (D.actualBinaryCone s t)) :
    A * B ∈ polynomialClosure (D.actualBinaryCone s t) := by
  refine polynomialClosure_closed_under (· * ·) ?_ _ (fun _ hX _ hY =>
    D.actualBinaryCone_parallel hX hY) A hA B hB
  refine ⟨fun Y => ⟨fun i => X i * C (Y i), fun X₀ => ?_⟩,
    fun X₀ => ⟨fun i => C (X₀ i) * X i, fun Y => ?_⟩⟩ <;>
    funext i <;> simp only [Pi.mul_apply, polynomialTupleMap, map_mul, eval_X, eval_C]

/-- The closure of the actual binary cone is closed under scaling. -/
theorem polynomialClosure_actualBinaryCone_scale {s t : Fin 2} {A : Dom s × Dom t → Qbar}
    (hA : A ∈ polynomialClosure (D.actualBinaryCone s t)) (a : Qbar) :
    (fun xy => a * A xy) ∈ polynomialClosure (D.actualBinaryCone s t) := by
  let P (i : Dom s × Dom t) : MvPolynomial (Dom s × Dom t) Qbar := C a * X i
  have read (U : Dom s × Dom t → Qbar) (i : Dom s × Dom t) :
      polynomialTupleMap P U i = a * U i := by
    simp only [polynomialTupleMap, P, map_mul, eval_C, eval_X]
  have point := polynomialTupleMap_closure_image P (D.actualBinaryCone s t) ⟨A,hA,rfl⟩
  rw [show (fun xy => a * A xy) = polynomialTupleMap P A from (funext (read A)).symm]
  apply polynomialClosure_mono _ point
  rintro _ ⟨_, ⟨⟨b,G⟩, rfl⟩, rfl⟩
  refine ⟨⟨a*b,G⟩, ?_⟩
  funext i
  rw [read]
  exact mul_assoc _ _ _

end SymPlGH.TwoSorted.TwinPhaseCompletionData
