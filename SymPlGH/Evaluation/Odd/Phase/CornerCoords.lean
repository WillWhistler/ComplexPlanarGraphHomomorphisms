module

public import SymPlGH.Evaluation.Odd.Phase.StepFour

/-!
# Coordinates of the compressed corner and the hypotheses of Step 4

Lemma 15.24 (a linear relation on the physical list is a zero
neutral morphism and gives the same relation on the checking list; the system `∑ p_j A_j = P_0` has
solutions, and every solution gives `∑ p_j B_j = ω(D P D)`).

The compressed corner tables of Steps 1–3 are coordinates of corner states: an `ι`-semilinear map `Φ`
from the corner states (a module over the record field) to vectors of a length `E` over the field `L′`
of the realization, and an `L′`-linear map `Ψ` from these vectors to the realized fibre images with
`Ψ (Φ f) = ω′ f` on the corner (`CornerCoords`). The rows of the tables are the coordinates of the
members of the spanning list, of the block components and of the two densities.

From such coordinates and a linear functional `chk` reading a checking entry of a realized image:
* `CornerCoords.transfer`: a relation `∑ q_j A_j = 0` gives `∑ q_j chk(ω′ a_j) = 0` (the transfer
  hypothesis of `Solve.phaseSolveProgram_exact`);
* `CornerCoords.solution_of_mem_span`: a corner state in the span of the members over the record field
  gives a solution `p` of `∑ p_j A_j = Φ f` with `∑ p_j chk(ω′ a_j) = chk(ω′ f)` (the two density
  hypotheses and the combination hypothesis).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open scoped BigOperators

variable {K K' : Type} [Field K] [Field K'] (ι : K →+* K')
  {Mod : Type} [AddCommGroup Mod] [Module K Mod] {Tgt : Type} [AddCommGroup Tgt] [Module K' Tgt]

/-- **Coordinates of the compressed corner** (Section 15): an `ι`-semilinear coordinate map `Φ` of the
corner states into vectors of length `E` and an `L′`-linear map `Ψ` from the coordinates to the
realized images, with `Ψ (Φ f) = ω′ f` on the corner states. -/
structure CornerCoords (corner : Mod → Prop) (omega' : Mod →ₛₗ[ι] Tgt) where
  E : ℕ
  Φ : Mod →ₛₗ[ι] (Fin E → K')
  Ψ : (Fin E → K') →ₗ[K'] Tgt
  read : ∀ f, corner f → Ψ (Φ f) = omega' f

namespace CornerCoords

variable {ι} {corner : Mod → Prop} {omega' : Mod →ₛₗ[ι] Tgt} (C : CornerCoords ι corner omega')

/-- **Relations transfer to the checking entries** (Lemma 15.24: a linear relation on the
physical list gives the same relation on the checking list). -/
theorem transfer {J : ℕ} (a : Fin J → Mod) (ha : ∀ j, corner (a j)) (chk : Tgt →ₗ[K'] K')
    (q : Fin J → K') (hq : ∀ e, ∑ j, C.Φ (a j) e * q j = 0) :
    ∑ j, chk (omega' (a j)) * q j = 0 := by
  have h0 : ∑ j, q j • C.Φ (a j) = 0 := by
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hq e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 := congrArg (fun v => chk (C.Ψ v)) h0
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.read _ (ha j), mul_comm]

/-- **A corner state in the span of the members is solved in coordinates** (Lemma 15.24: the system
`∑ p_j A_j = P_0` has solutions, and every solution gives `∑ p_j B_j = ω(D P D)`): coefficients
`p_j = ι c_j` solve `∑_j A_j p_j = Φ f` and give `∑_j chk(ω′ a_j) p_j = chk(ω′ f)`. -/
theorem solution_of_mem_span {J : ℕ} (a : Fin J → Mod) (chk : Tgt →ₗ[K'] K') (f : Mod)
    (hf : f ∈ Submodule.span K (Set.range a)) :
    ∃ p : Fin J → K', (∀ e, ∑ j, C.Φ (a j) e * p j = C.Φ f e) ∧
      ∑ j, chk (omega' (a j)) * p j = chk (omega' f) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
  refine ⟨fun j => ι (c j), fun e => ?_, ?_⟩
  · simp only [map_sum, map_smulₛₗ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp only [map_sum, map_smulₛₗ, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end CornerCoords

end SymPlGH.Evaluation.Odd.Phase
