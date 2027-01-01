module

public import SymPlGH.Paper.Section15PiecesChartLeft
public import SymPlGH.Paper.Section15PiecesChartRight
public import SymPlGH.Paper.Section15PiecesChartAdjoint
public import SymPlGH.Paper.Section15PiecesChartNatural

/-!
# The action laws of a balanced chart on a cut piece
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H]
    (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (Q : RefPassage Λ H ℂ) (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B)

include hA hmu hL hU hnat in
/-- The two actions agree on the lift at the cut. This lets the cut pass the chart. -/
theorem liftChart_comm_cut (e : Λ → ℂ)
    (he : leftMulR A e ⊗ₖ (1 : Matrix H H ℂ) = numberedRightAct A Q e)
    (G : Matrix (Λ × Y) (Λ × Y) ℂ) (a : Λ × H → ℂ)
    (hg : G * liftChart A P B a = liftChart A P B a * G) :
    ((leftMulR A e ⊗ₖ (1 : Matrix Y Y ℂ)) * G) * liftChart A P B a =
      liftChart A P B a * ((leftMulR A e ⊗ₖ (1 : Matrix Y Y ℂ)) * G) := by
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, ← liftChart_left A hA hmu P hL hU B,
    he, liftChart_right A hA hmu P hL hU Q B hnat, Matrix.mul_assoc]

include hA hmu hL hU hnat in
/-- Multiplication survives compression by a commuting idempotent. -/
theorem balancedChart_mul (μ : Matrix H (H × H) ℂ)
    (hb : ∀ t l, B t * B l = ∑ j, μ j (t,l) • B j)
    (E : Matrix (Λ × Y) (Λ × Y) ℂ) (hid : E * E = E) (a b : Λ × H → ℂ)
    (hc : E * liftChart A P B b = liftChart A P B b * E) :
    balancedChart A P B E a * balancedChart A P B E b =
      balancedChart A P B E (liftChartProduct A Q μ a b) := by
  change E * liftChart A P B a * E * (E * liftChart A P B b * E) =
    E * liftChart A P B (liftChartProduct A Q μ a b) * E
  rw [← liftChart_mul A hA hmu P hL hU Q B hnat μ hb]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ E E, hid,
    Matrix.mul_assoc _ E _, hc, ← Matrix.mul_assoc, Matrix.mul_assoc _ E E, hid, Matrix.mul_assoc E]

include hA hmu hL hU in
omit [DecidableEq H] in
/-- The unit of the full lift acts by the identity of the cut piece. -/
theorem balancedChart_unit (u : H → ℂ) (hu : ∑ j, u j • B j = 1)
    (E : Matrix (Λ × Y) (Λ × Y) ℂ) (hid : E * E = E) :
    balancedChart A P B E (chartPure A.unit u) = E := by
  change E * liftChart A P B (chartPure A.unit u) * E = E
  rw [liftChart_unit A hA hmu P hL hU B u hu, Matrix.mul_one, hid]

include hA hmu hL hU hnat in
/-- Adjoint preservation survives compression by a Hermitian matrix. -/
theorem balancedChart_star (hPu : P.cinv = P.cᴴ) (S : Matrix H H ℂ)
    (hs : ∀ h, (B h)ᴴ = ∑ j, S j h • B j)
    (hAdj : ∀ i, (leftMulR A (Pi.single i 1))ᴴ = leftMulR A (regAlgStar A (Pi.single i 1)))
    (E : Matrix (Λ × Y) (Λ × Y) ℂ) (he : Eᴴ = E) (a : Λ × H → ℂ) :
    (balancedChart A P B E a)ᴴ = balancedChart A P B E (liftChartStar A Q S a) := by
  change (E * liftChart A P B a * E)ᴴ = E * liftChart A P B (liftChartStar A Q S a) * E
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, he,
    liftChart_star A hA hmu P hL hU hPu Q B hnat S hs hAdj, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

