module

public import SymPlGH.Core.SaturatedTorusPolynomialDensity
public import SymPlGH.Problem.Actual.ActualCrossConeOperations

/-!
# Saturated cross tables in the actual conic closure

The identity is the scalar normalization of a literal edgeless
graph. Parallel composition puts the fixed finite set of powered
tests and their products in the conic closure. The character
criterion then puts every saturated cross table in that closure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH
open scoped Classical

variable {F : ExactFieldPresentation} {l r c d : ℕ} {D : TwinPhaseCompletionData F l r c d}
local notation "Dom" => crossDomains l r

/-- The constant table one lies in the actual binary cone. -/
theorem constOne_mem_actualBinaryCone {s t shore : Fin 2}
    (large : 1 < Fintype.card (Dom shore)) :
    (1 : Dom s × Dom t → Qbar) ∈ D.actualBinaryCone s t := by
  let m := Fintype.card (Dom shore)
  have live : (m : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨(m : Qbar)⁻¹, isolatedCrossScalar s t shore⟩, ?_⟩
  funext i
  change (m : Qbar)⁻¹ * F.intoQbar
    (D.actualBinaryValue (isolatedCrossScalar s t shore) i.1.val i.2.val) = 1
  rw [D.actualBinaryValue_isolatedCrossScalar, map_natCast, inv_mul_cancel₀ live]

/-- A cross table respecting the actual cross relations lies in the closure of the actual binary
    cone. -/
theorem RespectsActualCrossRelations.mem_actualBinaryConeClosure
    {s t shore : Fin 2} {A : Dom s × Dom t → Qbarˣ}
    (hA : D.RespectsActualCrossRelations A) (large : 1 < Fintype.card (Dom shore)) :
    (fun i => (A i : Qbar)) ∈ polynomialClosure (D.actualBinaryCone s t) := by
  let S := Set.range (D.actualCrossUnitTable (s := s) (t := t))
  let admissible : Submonoid (Dom s × Dom t → Qbarˣ) :=
    { carrier := {B | (fun i => (B i : Qbar)) ∈ polynomialClosure (D.actualBinaryCone s t)}
      one_mem' := subset_polynomialClosure _ (constOne_mem_actualBinaryCone large)
      mul_mem' := fun hx hy => D.polynomialClosure_actualBinaryCone_parallel hx hy }
  have actual (B : Dom s × Dom t → Qbarˣ) (hB : B ∈ S) : B ∈ admissible := by
    obtain ⟨G, rfl⟩ := hB
    apply subset_polynomialClosure (D.actualBinaryCone s t)
    refine ⟨⟨1,G.val⟩, ?_⟩
    funext i
    exact one_mul _
  obtain ⟨N, positive, uniform⟩ := D.exists_uniform_actualBinaryCone_exponent (s := s) (t := t) large
  have power (e : Dom s × Dom t → ℤ)
      (all : ∀ B ∈ S, IsOfFinOrder (torusCharacter e B)) (B : Dom s × Dom t → Qbarˣ)
      (hB : B ∈ S) : torusCharacter e B ^ N = 1 := by
    apply uniform e (fun G => all _ (Set.mem_range_self G)) B
    obtain ⟨G, rfl⟩ := hB
    refine ⟨⟨1,G.val⟩, ?_⟩
    funext i
    exact one_mul _
  obtain ⟨T, density⟩ := exists_finitePowerClosure_iff_saturatedRelations_of_uniform S N positive power
  have dense := (density A).mp (fun e torsion => hA e (fun G => torsion _ (Set.mem_range_self G)))
  have allowed : Submonoid.closure (Set.range fun B : T => B.val.val ^ N) ≤ admissible := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨B, rfl⟩
    exact pow_mem (actual B.val.val B.val.property) N
  rw [← polynomialClosure_idempotent (D.actualBinaryCone s t)]
  apply polynomialClosure_mono _ dense
  rintro _ ⟨B,hB,rfl⟩
  exact allowed hB

end SymPlGH.TwoSorted.TwinPhaseCompletionData
