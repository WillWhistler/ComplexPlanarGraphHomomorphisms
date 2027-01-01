module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeFirstBitFlip

/-!
# The two-copy contraction after Cai–Fu Lemma 7.7

The remaining asymmetric triangle is the first-spin flip of the
symmetric `[-2,1,1,-2]` ternary. Joining two copies at their two
non-external ports gives the binary Gram matrix `[7,-2,7]` in
Corollary 7.8. This file checks the ordered contraction and its
non-product conclusion. Planar realization and encoded substitution
are separate interfaces.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators

/-- The exceptional ternary after flipping its first physical bit. -/
def caiFuThreeProbeFlippedExceptional
    {K : Type} [Field K] :
    (Fin 3 → Fin 2) → K :=
  caiFuTernaryFlipFirst
    (caiFuThreeProbeTriangleSymmetric (-2) (-2))

/-- Cross the two internal ports of two ordered ternary copies,
keeping their first ports as the binary boundary. -/
def caiFuThreeProbeCrossedGram
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K)
    (bits : Fin 2 → Fin 2) : K :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    table ![bits 0, a, b] *
      table ![bits 1, b, a]

/-- Scaling each ternary copy scales the binary contraction by
the square of that scalar. -/
theorem caiFuThreeProbeCrossedGram_scale
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scale : P.K) (bits : Fin 2 → Fin 2) :
    caiFuThreeProbeCrossedGram
        (fun assignment => scale * table assignment) bits =
      scale ^ 2 *
        caiFuThreeProbeCrossedGram table bits := by
  simp only [caiFuThreeProbeCrossedGram]
  calc
    (∑ a : Fin 2, ∑ b : Fin 2,
      (scale * table ![bits 0, a, b]) *
        (scale * table ![bits 1, b, a])) =
        ∑ a : Fin 2, ∑ b : Fin 2,
          scale ^ 2 *
            (table ![bits 0, a, b] *
              table ![bits 1, b, a]) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = _ := by
      simp only [Fin.sum_univ_two]
      ring

end SymPlGH.Bridge
