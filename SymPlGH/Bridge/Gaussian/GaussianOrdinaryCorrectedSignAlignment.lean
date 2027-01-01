module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryActualRankComparison
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedSigningProgram
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParityComplete

/-!
# Costed wire signs match the actual principal permutation sign

The supplied bordered chart coefficient product must carry the
principal order sign. The corrected global phase and every selected
wire's exact `±1` record multiply to that sign for each supported
assignment. The local Pfaffian product identity is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian


open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

private theorem ordinarySignedWireWeight_eq_binaryPhaseSign
    {K : Type} [Field K]
    (bit : ZMod 2) :
    ordinarySignedWireWeight (K := K) bit =
      binaryPhaseSign (K := K) bit := by
  have hzero : zmod2FlipBool (0 : ZMod 2) = false := by decide
  have hone : zmod2FlipBool (1 : ZMod 2) = true := by decide
  fin_cases bit
  · change (if zmod2FlipBool (0 : ZMod 2)
        then (-1 : K) else 1) = binaryPhaseSign (0 : ZMod 2)
    rw [hzero]
    simp
  · change (if zmod2FlipBool (1 : ZMod 2)
        then (-1 : K) else 1) = binaryPhaseSign (1 : ZMod 2)
    rw [hone]
    simp

/-- The product over the selected wires is the binary phase sign. -/
theorem ordinarySelectedWireProduct_eq_binaryPhaseSign
    {K : Type} [Field K]
    {e : ℕ} (bits : Fin e → ZMod 2)
    (mask : Finset (Fin e)) :
    (∏ edge ∈ mask,
      ordinarySignedWireWeight (K := K) (bits edge)) =
      binaryPhaseSign (K := K)
        (∑ edge ∈ mask, bits edge) := by
  calc
    _ = ∏ edge ∈ mask,
          binaryPhaseSign (K := K) (bits edge) := by
      apply Finset.prod_congr rfl
      intro edge _
      exact ordinarySignedWireWeight_eq_binaryPhaseSign _
    _ = _ := (binaryPhaseSign_finset_sum
      (K := K) mask bits).symm

end SymPlGH.Bridge.Gaussian
