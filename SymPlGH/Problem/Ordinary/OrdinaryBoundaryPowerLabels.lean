module

public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import SymPlGH.Problem.BoundaryRibbon
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Edge bundles and conjugation in the ordinary palette

Every conjugate entry of a torsion-normalized interaction is read
by a common positive bundle of the original edge. The resulting
drawing keeps the exposed vertices, and the scalar records all
original edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K] {n : ℕ}

/-- Replace each edge occurrence by a bundle along its original
curve, retaining its label on every copy. -/
theorem orderedBoundaryGraphValues_replicate
    {V E : Type} [Fintype V] [Fintype E]
    (tables : Set (Matrix C C K)) (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G)
    (A : E → Matrix C C K) (labels : ∀ e, A e ∈ tables) (copies : E → ℕ) :
    boundaryGraphValue G (fun e => Matrix.of (fun i j => A e i j ^ copies e)) (fun _ => 1) ∈
      orderedBoundaryGraphValues tables n := by
  have nonnegative : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (i|v)
    · rw [D.boundaryAxis i]
    · exact (D.privateVertices v).le
  obtain ⟨out, same, inside⟩ := D.drawing.exists_replicateDrawing_upperHalfPlane nonnegative
    D.privateCurves copies
  let placed : OrderedBoundaryDrawing (G.replicateOccurrences copies) :=
    ⟨out, fun i => by rw [same]; exact D.boundaryAxis i,
      by rw [same]; exact D.boundaryOrder,
      fun v => by rw [same]; exact D.privateVertices v, inside⟩
  refine ⟨V, (Σ e, Fin (copies e)), inferInstance, inferInstance, G.replicateOccurrences copies,
    ⟨placed⟩, fun e => A e.1, fun e => labels e.1, ?_⟩
  funext pins
  simp only [boundaryGraphValue, replicateOccurrences, Matrix.of_apply, Fintype.prod_sigma,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The conjugated boundary tensor is read in the original field by
replacing each edge by `period-1` copies of the original label. The
scalar uses one factor for each old occurrence, including every loop. -/
theorem exists_ordinaryBoundaryGraphValue_conjugate
    (M : Matrix C C K) (embed : K →+* ℂ) (m : ℂ) (live : m ≠ 0)
    (H : Matrix C C ℂ) {period : ℕ} (large : 2 ≤ period)
    (block : ∀ i j, embed (M i j) = m * H i j) (torsion : ∀ i j, H i j ^ period = 1)
    {f : (Fin n → C) → K} (actual : f ∈ orderedBoundaryGraphValues {M} n) :
    ∃ g ∈ orderedBoundaryGraphValues {M} n, ∃ edges : ℕ,
      ∀ pins, embed (g pins) = (m^(period-1) / star m)^edges * star (embed (f pins)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, labels, rfl⟩ := actual
  have uniform : A = fun _ => M := funext fun e => Set.mem_singleton_iff.mp (labels e)
  subst A
  let powM : E → Matrix C C K := fun _ => Matrix.of fun i j => M i j ^ (period-1)
  let g := boundaryGraphValue G powM (fun _ => 1)
  have allowed : g ∈ orderedBoundaryGraphValues {M} n :=
    orderedBoundaryGraphValues_replicate {M} G D (fun _ => M) (fun _ => rfl) (fun _ => period-1)
  refine ⟨g, allowed, Fintype.card E, ?_⟩
  intro pins
  have phase (i j : C) : embed (M i j ^ (period-1)) =
      (m^(period-1) / star m) * star (embed (M i j)) := by
    rw [map_pow, block, mul_pow, ← finiteOrderPhase_conjugate_eq_power _ period (by omega) (torsion i j), star_mul]
    rw [mul_comm (star (H i j)) (star m), ← mul_assoc, div_mul_cancel₀ _ (star_ne_zero.mpr live)]
  simp only [g, boundaryGraphValue, powM, Matrix.of_apply, Finset.prod_const_one, one_mul, map_sum,
    map_prod, phase, star_sum, star_prod, Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

end SymPlGH
