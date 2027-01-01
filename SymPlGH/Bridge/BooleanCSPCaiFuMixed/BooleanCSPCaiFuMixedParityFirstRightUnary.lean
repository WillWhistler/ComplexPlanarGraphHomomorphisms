module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOddOnePointTrace
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityActualRightUnary

/-!
# The direct right-shore first branch of Cai–Fu Lemma 3.1

Zero pinning a minimum supported odd word leaves one supported odd
assignment, the all-ones word. Repeated actual `EQᶜ₂` traces give a
right unary whose one entry is exactly that nonzero coefficient. Its
zero entry decides between a scaled right one pin and a projective
right unary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {palette : Palette F 2}

/-- In the first branch, the equality resources give an actual right unary. -/
theorem CaiFuEQcResourcesUpTo.actualFirstBranch_rightUnary
    {arity : ℕ}
    (resources : CaiFuEQcResourcesUpTo palette arity)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (hmixed : MixedParitySupport right.sourceValue) :
    ∃ unary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => false),
      CaiFuScaledOnePinTable unary.sourceValue ∨
        CaiFuProjectiveMixedUnaryTable unary.sourceValue := by
  obtain ⟨oddPoint, hnonzero, hodd, hminimal⟩ :=
    mixedParitySupport_exists_minimal_odd right.sourceValue hmixed
  obtain ⟨residual, hvalue, hunique⟩ :=
    caiFuActual_minimumOdd_zeroCapSchedule_exact
      palette resources.zero_pin arity right oddPoint
      hodd hnonzero hminimal
  have hpositive : 1 ≤ booleanHammingWeight oddPoint := by omega
  let gate := resources.evenParity 1
    (by
      have hbound := booleanHammingWeight_le_arity oddPoint
      omega)
  obtain ⟨unary, hunaryValue, hone⟩ :=
    caiFuActualOddOnePoint_toRightUnary gate
      (booleanHammingWeight oddPoint) residual hodd
      (by rw [hvalue]; exact hnonzero) hunique
  refine ⟨unary, ?_⟩
  by_cases hzero : unary.sourceValue ![(0 : Fin 2)] = 0
  · left
    refine ⟨unary.sourceValue ![(1 : Fin 2)], hone, ?_⟩
    intro state
    fin_cases state
    · simpa only [hzero]
    · rfl
  · right
    exact caiFuActualRightUnary_projective unary hzero hone

end SymPlGH.Bridge
