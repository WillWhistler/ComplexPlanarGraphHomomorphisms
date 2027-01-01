module

public import SymPlGH.Evaluation.Odd.Structure.BlockMoves

/-!
# The centre of a vacuum from complete block units (Lemma 15.17)

Lemma 15.17 (`Z` is in `ω` the projection onto the span of the block units; the `p_i` are the block units of
squared norm `d_B`, acting on `S` as orthogonal projections; `B` passes `z` literally; the grade-zero loops are the
range
of `Z`).

For complete block units `p_i` of a vacuum on the range of a projection (`RangeCentre.BlockUnits.Complete`):

* every state fixed by `Z` (`Z = Σ_i d_B⁻¹ p_i^* p_i`, `BlockUnits.Complete.centre_eq`) is a combination of the
  block units with coefficients endomorphisms of the unit,
  `v = Σ_i (d_B⁻¹ v p_i^*) p_i` (`BlockUnits.state_eq_sum`);
* when the endomorphisms of the unit act alike on both sides of the host, every state fixed by `Z` is central: its
  left and right multiplications agree (`BlockUnits.stateLMul_eq_stateRMul`);
* orthogonal complete cuts commuting with `Z` and with the block facts `Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` give
  `Z = Σ_i d_B⁻¹ p_i^* p_i` (`sepMorW_eq_sum_of_cuts`), hence block units (`BlockUnits.ofCuts`);
* the self-passage passes every block unit literally: `λ⁻¹ (p_i ⊗ 1) s = e ρ⁻¹ (1 ⊗ p_i)`
  (`BlockUnits.self_blockUnit`), the passage `B` through `z` of Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section StateMulScalar

variable {H : C} {mul : H ⊗ H ⟶ H}

/-- Right multiplication by the zero state is zero. -/
theorem stateRMul_zero : stateRMul mul (0 : 𝟙_ C ⟶ H) = 0 := by
  rw [stateRMul, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- Right multiplication by states is additive. -/
theorem stateRMul_add (x y : 𝟙_ C ⟶ H) : stateRMul mul (x + y) = stateRMul mul x + stateRMul mul y := by
  rw [stateRMul, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  rfl

end StateMulScalar

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} {B : RangeCentre D H}

namespace BlockUnits

variable {ι : Type} [Fintype ι] [DecidableEq ι] {z : 𝟙_ C ⟶ 𝟙_ C} (P : B.BlockUnits ι z)

/-- **A state fixed by the centre projection is a combination of complete block units** (Lemma 15.17), with
coefficients the endomorphisms `d_B⁻¹ v p_i^*` of the unit. -/
theorem state_eq_sum {U : B.BlockUnits ι (𝟙 (𝟙_ C))} (hU : U.Complete) {v : 𝟙_ C ⟶ H}
    (hv : v ≫ sepMorW D B.mul B.unit B.self = v) :
    v = ∑ i, (((B.dB : ℂ))⁻¹ • (v ≫ D.adjoint (U.p i))) ≫ U.p i := by
  conv_lhs => rw [← hv, hU.centre_eq, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.comp_smul, Linear.smul_comp, Category.assoc]

end BlockUnits

section Cuts

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → (𝟙_ C ⟶ H))
/-- **The centre projection from orthogonal complete cuts** (Lemma 15.17): for orthogonal idempotents `p_i`
of the product summing to the unit, whose left multiplications `Q_i` commute with `Z` and cut it to
`Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` (the block facts of `blockCut_of_count`), `Z = Σ_i d_B⁻¹ p_i^* p_i`. -/
theorem sepMorW_eq_sum_of_cuts (hsupp : ∀ i, p i ≫ B.e = p i) (hsum : ∑ i, p i = B.unit)
    (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hZQ : ∀ i, stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self =
      sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i))
    (hQZQ : ∀ i, stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i) =
      ((B.dB : ℂ))⁻¹ • (D.adjoint (B.unit ≫ stateLMul B.mul (p i)) ≫ B.unit ≫ stateLMul B.mul (p i))) :
    sepMorW D B.mul B.unit B.self = ∑ i, ((B.dB : ℂ))⁻¹ • (D.adjoint (p i) ≫ p i) := by
  set Z := sepMorW D B.mul B.unit B.self with hZ
  have hsumQ : ∑ i, stateLMul B.mul (p i) = B.e := by
    rw [← stateLMul_sum, hsum]
    exact B.unit_mul
  have hQQ (i j : ι) : stateLMul B.mul (p i) ≫ stateLMul B.mul (p j) =
      if i = j then stateLMul B.mul (p i) else 0 := by
    rw [stateLMul_comp B.mul_assoc, hprod j i]
    split_ifs with h1 h2 h2
    · rw [h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact stateLMul_zero
  have hunit (i : ι) : B.unit ≫ stateLMul B.mul (p i) = p i := by
    rw [unit_stateLMul, B.mul_unit, hsupp]
  calc Z = B.e ≫ Z := (B.toRangePassage.proj_sepMorW).symm
    _ = ∑ i, stateLMul B.mul (p i) ≫ Z := by rw [← hsumQ, Preadditive.sum_comp]
    _ = ∑ i, stateLMul B.mul (p i) ≫ Z ≫ stateLMul B.mul (p i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc stateLMul B.mul (p i) ≫ Z = (stateLMul B.mul (p i) ≫ stateLMul B.mul (p i)) ≫ Z := by
              rw [hQQ i i, ite_eq_left rfl]
          _ = stateLMul B.mul (p i) ≫ Z ≫ stateLMul B.mul (p i) := by rw [Category.assoc, hZQ i]
    _ = ∑ i, ((B.dB : ℂ))⁻¹ • (D.adjoint (p i) ≫ p i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQZQ i, hunit i]

/-- **Block units from orthogonal complete cuts with the block facts** (Lemma 15.17): the centre
projection is recovered from the cuts (`sepMorW_eq_sum_of_cuts`), so `BlockUnits.ofOrthogonal` applies. -/
def BlockUnits.ofCuts {z : 𝟙_ C ⟶ 𝟙_ C} (hsupp : ∀ i, p i ≫ B.e = p i) (hsum : ∑ i, p i = B.unit)
    (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hcentral : ∀ i, stateLMul B.mul (p i) = stateRMul B.mul (p i))
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hnorm : ∀ i, p i ≫ D.adjoint B.unit = (B.dB : ℂ) • z)
    (hZQ : ∀ i, stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self =
      sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i))
    (hQZQ : ∀ i, stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i) =
      ((B.dB : ℂ))⁻¹ • (D.adjoint (B.unit ≫ stateLMul B.mul (p i)) ≫ B.unit ≫ stateLMul B.mul (p i))) :
    B.BlockUnits ι z :=
  BlockUnits.ofOrthogonal p hsupp hprod hcentral hadj hsl hsr hnorm
    (sepMorW_eq_sum_of_cuts p hsupp hsum hprod hZQ hQZQ)

/-- **The block units from orthogonal complete cuts are complete.** -/
theorem BlockUnits.ofCuts_complete (hsupp : ∀ i, p i ≫ B.e = p i) (hsum : ∑ i, p i = B.unit)
    (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hcentral : ∀ i, stateLMul B.mul (p i) = stateRMul B.mul (p i))
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hnorm : ∀ i, p i ≫ D.adjoint B.unit = (B.dB : ℂ) • 𝟙 (𝟙_ C))
    (hZQ : ∀ i, stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self =
      sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i))
    (hQZQ : ∀ i, stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i) =
      ((B.dB : ℂ))⁻¹ • (D.adjoint (B.unit ≫ stateLMul B.mul (p i)) ≫ B.unit ≫ stateLMul B.mul (p i))) :
    (BlockUnits.ofCuts p hsupp hsum hprod hcentral hadj hsl hsr hnorm hZQ hQZQ).Complete where
  orth := hprod
  sum := hsum


end Cuts

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
