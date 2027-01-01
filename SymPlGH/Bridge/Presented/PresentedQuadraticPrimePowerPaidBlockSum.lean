module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhysicalBlockFactor

/-!
# Paid block values without a full coefficient-word equivalence

On a mixed-order primary group, the printed generator word need only
surject onto the actual group. A selected unit Gram block nevertheless
embeds a full cyclic or two-generator coefficient group. This file
identifies the paid direct block value with the exact sum over that
selected inclusion, without assuming a square presentation of the
whole current carrier.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Statement SymPlGH.Core
open scoped Classical BigOperators

/-- The paid cyclic block value is the exact sum over an arbitrary
selected cyclic inclusion. No ambient coordinate equivalence is used. -/
theorem Presentation.quadraticAutomaticBlockValue_cyclic_selected_sum
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X}
    {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (pivot : Fin width) (second : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run gram =
        (false, (pivot.val, second)))
    (root : P.K)
    (includeBlock :
      (Fin 1 → ZMod (p ^ a)) →+ L)
    (hqx : embedding (phases[pivot.val]?.getD 1) =
      phase (includeBlock
        (groupCopyCyclicUnit (p ^ a) 1 0)))
    (hself : groupCopyPolarization L phase
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 1 0))
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 1 0)) =
        (embedding root) ^
          primePowerGramRead gram pivot.val pivot.val) :
    embedding
      ((P.quadraticAutomaticBlockValueProgram
        p a hp ha root).run (gram, phases)) =
      ∑ coefficients : Fin 1 → ZMod (p ^ a),
        phase (includeBlock coefficients) := by
  let x := includeBlock
    (groupCopyCyclicUnit (p ^ a) 1 0)
  have hprinted := P.quadraticAutomaticBlockValueProgram_cyclic
    p a width hp ha root gram phases hgram
    pivot.val second pivot.isLt htag
  have hpolar : embedding
      (root ^ primePowerGramRead gram pivot.val pivot.val) =
      groupCopyPolarization L phase x x := by
    rw [map_pow]
    exact hself.symm
  have hdirect := P.quadraticCyclicBlockDirectSumProgram_embeds
    phase hphase embedding (p ^ a) x
    (phases[pivot.val]?.getD 1)
    (root ^ primePowerGramRead gram pivot.val pivot.val)
    hqx hpolar
  have hword (t : ZMod (p ^ a)) :
      (![t] : Fin 1 → ZMod (p ^ a)) =
        t.val • groupCopyCyclicUnit (p ^ a) 1 0 := by
    funext i
    fin_cases i
    simp [groupCopyCyclicUnit]
  have heval (t : ZMod (p ^ a)) :
      includeBlock ![t] = t.val • x := by
    rw [hword, map_nsmul]
  let singleEquiv : ZMod (p ^ a) ≃
      (Fin 1 → ZMod (p ^ a)) := {
    toFun := fun t => ![t]
    invFun := fun v => v 0
    left_inv := by intro; rfl
    right_inv := by
      intro v
      funext i
      fin_cases i
      rfl
  }
  have hsum :
      (∑ t : ZMod (p ^ a), phase (t.val • x)) =
      ∑ coefficients : Fin 1 → ZMod (p ^ a),
        phase (includeBlock coefficients) := by
    exact Fintype.sum_equiv singleEquiv
      (fun t => phase (t.val • x))
      (fun coefficients => phase (includeBlock coefficients))
      (by intro t; exact congrArg phase (heval t).symm)
  rw [hprinted, hdirect,
    quadraticBlockRangeSmulSum_eq_zmod, hsum]

/-- The paid pair block value is the exact sum over an arbitrary
selected two-generator inclusion. This is the local first-factor law
for mixed-order primary elimination. -/
theorem Presentation.quadraticAutomaticBlockValue_pair_selected_sum
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X}
    {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (first second : Fin width)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run gram =
        (true, (first.val, second.val)))
    (root : P.K)
    (includeBlock :
      (Fin 2 → ZMod (p ^ a)) →+ L)
    (hqx : embedding (phases[first.val]?.getD 1) =
      phase (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 0)))
    (hqy : embedding (phases[second.val]?.getD 1) =
      phase (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 1)))
    (hfirstFirst : groupCopyPolarization L phase
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 0))
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 0)) =
        (embedding root) ^
          primePowerGramRead gram first.val first.val)
    (hfirstSecond : groupCopyPolarization L phase
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 0))
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 1)) =
        (embedding root) ^
          primePowerGramRead gram first.val second.val)
    (hsecondSecond : groupCopyPolarization L phase
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 1))
      (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 1)) =
        (embedding root) ^
          primePowerGramRead gram second.val second.val) :
    embedding
      ((P.quadraticAutomaticBlockValueProgram
        p a hp ha root).run (gram, phases)) =
      ∑ coefficients : Fin 2 → ZMod (p ^ a),
        phase (includeBlock coefficients) := by
  let x := includeBlock
    (groupCopyCyclicUnit (p ^ a) 2 0)
  let y := includeBlock
    (groupCopyCyclicUnit (p ^ a) 2 1)
  let b := primePowerGramRead gram first.val first.val
  let c := primePowerGramRead gram first.val second.val
  let d' := primePowerGramRead gram second.val second.val
  have hprinted := P.quadraticAutomaticBlockValueProgram_pair
    p a width hp ha root gram phases hgram
    first.val second.val first.isLt second.isLt htag
  have hpolarX : embedding (root ^ b) =
      groupCopyPolarization L phase x x := by
    rw [map_pow]
    exact hfirstFirst.symm
  have hpolarY : embedding (root ^ d') =
      groupCopyPolarization L phase y y := by
    rw [map_pow]
    exact hsecondSecond.symm
  have hpolarXY : embedding (root ^ c) =
      groupCopyPolarization L phase x y := by
    rw [map_pow]
    exact hfirstSecond.symm
  have hdirect := P.quadraticPairBlockDirectSumProgram_embeds
    phase hphase embedding (p ^ a) x y
    (phases[first.val]?.getD 1)
    (phases[second.val]?.getD 1)
    (root ^ b) (root ^ d') (root ^ c)
    hqx hqy hpolarX hpolarY hpolarXY
  have hcoord (u v : ZMod (p ^ a)) :
      includeBlock ![u, v] =
        u.val • x + v.val • y := by
    rw [quadratic_pair_basis_nat_decomposition,
      map_add, map_nsmul, map_nsmul]
  let pairEquiv :
      ZMod (p ^ a) × ZMod (p ^ a) ≃
        (Fin 2 → ZMod (p ^ a)) := {
    toFun := fun pair => ![pair.1, pair.2]
    invFun := fun vec => (vec 0, vec 1)
    left_inv := by intro pair; cases pair; rfl
    right_inv := by
      intro vec
      funext i
      fin_cases i <;> rfl
  }
  have hpivot :
      (∑ pair : ZMod (p ^ a) × ZMod (p ^ a),
        phase (pair.1.val • x + pair.2.val • y)) =
      (∑ coefficients : Fin 2 → ZMod (p ^ a),
        phase (includeBlock coefficients)) := by
    apply Fintype.sum_equiv pairEquiv
    intro pair
    exact congrArg phase (hcoord pair.1 pair.2).symm
  rw [hprinted, hdirect]
  change (((List.range (p ^ a)).product
    (List.range (p ^ a))).map fun pair : ℕ × ℕ =>
      phase (pair.1 • x + pair.2 • y)).sum = _
  rw [← hpivot]
  calc
    (((List.range (p ^ a)).product
      (List.range (p ^ a))).map fun pair : ℕ × ℕ =>
        phase (pair.1 • x + pair.2 • y)).sum =
      (((List.range (p ^ a)).product
        (List.range (p ^ a))).map fun pair : ℕ × ℕ =>
          phase (((pair.1 : ZMod (p ^ a)).val) • x +
            ((pair.2 : ZMod (p ^ a)).val) • y)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro pair hpair
      rcases pair with ⟨k, l⟩
      obtain ⟨hk, hl⟩ : k < p ^ a ∧
          l < p ^ a := by
        simpa [List.mem_product, List.mem_range] using hpair
      simp only [ZMod.val_natCast_of_lt hk,
        ZMod.val_natCast_of_lt hl]
    _ = ∑ pair : ZMod (p ^ a) × ZMod (p ^ a),
          phase (pair.1.val • x + pair.2.val • y) :=
      quadraticBlockRangePairSum_eq_zmod
        (p ^ a)
        (fun u v => phase (u.val • x + v.val • y))

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
