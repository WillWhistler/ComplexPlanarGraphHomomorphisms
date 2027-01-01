module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarSourceValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryScaleProductType

/-!
# Actual scaled probes on the planar middle-survivor star

Each closed port receives a physically realized unary probe. The
projective scales multiply, while the normalized star table is the
compatible-case binary core.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- Projective unary scales factor out of the physical collar
contraction, including when either closed-port block is empty. -/
theorem middleStarContract_scaledProbes
    {K : Type} [Field K]
    (before after : ℕ)
    (tensor :
      (Fin ((before + 2) + after) → Fin 2) → K)
    (beforeProbe beforeNormalized : Fin before → Fin 2 → K)
    (afterProbe afterNormalized : Fin after → Fin 2 → K)
    (beforeScalar : Fin before → K)
    (afterScalar : Fin after → K)
    (hbefore : ∀ j state,
      beforeProbe j state =
        beforeScalar j * beforeNormalized j state)
    (hafter : ∀ j state,
      afterProbe j state =
        afterScalar j * afterNormalized j state)
    (boundary : Fin 2 → Fin 2) :
    middleStarContract before after tensor beforeProbe
        afterProbe boundary =
      ((∏ j : Fin before, beforeScalar j) *
        (∏ j : Fin after, afterScalar j)) *
        middleStarContract before after tensor beforeNormalized
          afterNormalized boundary := by
  classical
  have hbeforeProduct (bits : Fin before → Fin 2) :
      (∏ j : Fin before, beforeProbe j (bits j)) =
        (∏ j : Fin before, beforeScalar j) *
          (∏ j : Fin before,
            beforeNormalized j (bits j)) := by
    calc
      _ = ∏ j : Fin before,
            beforeScalar j * beforeNormalized j (bits j) := by
          apply Finset.prod_congr rfl
          intro j _
          exact hbefore j (bits j)
      _ = _ := Finset.prod_mul_distrib
  have hafterProduct (bits : Fin after → Fin 2) :
      (∏ j : Fin after, afterProbe j (bits j)) =
        (∏ j : Fin after, afterScalar j) *
          (∏ j : Fin after,
            afterNormalized j (bits j)) := by
    calc
      _ = ∏ j : Fin after,
            afterScalar j * afterNormalized j (bits j) := by
          apply Finset.prod_congr rfl
          intro j _
          exact hafter j (bits j)
      _ = _ := Finset.prod_mul_distrib
  rw [middleStarContract_eq_physicalSum,
    middleStarContract_eq_physicalSum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro beforeBits _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro afterBits _
  rw [hbeforeProduct beforeBits, hafterProduct afterBits]
  ring

/-- The total physical scale is nonzero when each projective unary
probe has a nonzero scale. -/
theorem caiFuMiddleStarScalarProduct_ne_zero
    {K : Type} [Field K]
    (before after : ℕ)
    (beforeScalar : Fin before → K)
    (afterScalar : Fin after → K)
    (hbefore : ∀ j, beforeScalar j ≠ 0)
    (hafter : ∀ j, afterScalar j ≠ 0) :
    (∏ j : Fin before, beforeScalar j) *
      (∏ j : Fin after, afterScalar j) ≠ 0 := by
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr
      (by intro j _; exact hbefore j)
  · exact Finset.prod_ne_zero_iff.mpr
      (by intro j _; exact hafter j)

end SymPlGH.Bridge
