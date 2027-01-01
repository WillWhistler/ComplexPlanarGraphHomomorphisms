module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNonnegativeRationalTwoStateHardRegion
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
public import SymPlGH.Reduction.StructuredFiniteQueryOneRound

/-!
# A fixed hard two-state source for the Theorem 5.5 crossover

The right diagonal with entries six and two has inverse-Hadamard
image the positive symmetric matrix with diagonal two and off-diagonal
one. Its exact nonplanar CSP hardness uses the checked rational
two-state graph-matrix theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Reduction.Exact
open scoped BigOperators Matrix

/-- Inverse Hadamard gives the hard binary table in the same port order. -/
theorem caiFuHadamard_rightDiagonalSixTwo_table {K : Type} [Field K] [CharZero K]
    (output : Fin 2 → Fin 2) :
    (Holographic.rightSignature (caiFuHadamardMatrix (F := K))
      (guoWilliamsMarkedDiagonalSignature 6 2)).table output =
      if output 0 = output 1 then (2 : K) else 1 := by
  change (∑ input : Fin 2 → Fin 2,
    (guoWilliamsMarkedDiagonalSignature (6 : K) 2).table input *
      ∏ port : Fin 2, (caiFuHadamardMatrix (F := K))⁻¹ (output port) (input port)) = _
  let summand (input : Fin 2 → Fin 2) :=
    (guoWilliamsMarkedDiagonalSignature (6 : K) 2).table input *
      ∏ port : Fin 2, (caiFuHadamardMatrix (F := K))⁻¹ (output port) (input port)
  have expand : (∑ input : Fin 2 → Fin 2, summand input) =
      ∑ a : Fin 2, ∑ b : Fin 2, summand ![a,b] := by
    let e := finTwoArrowEquiv (Fin 2)
    calc
      _ = ∑ pair : Fin 2 × Fin 2, summand (e.symm pair) := by
        apply Fintype.sum_equiv e
        intro input
        simp
      _ = _ := by simp [e, Fintype.sum_prod_type]
  change (∑ input : Fin 2 → Fin 2, summand input) = _
  rw [expand]
  simp only [summand, Fin.prod_univ_two, Fin.sum_univ_two]
  simp_rw [guoWilliamsMarkedDiagonalSignature_table]
  generalize output 0 = a
  generalize output 1 = b
  fin_cases a <;> fin_cases b <;>
    norm_num [guoWilliamsDiagonal, caiFuHadamardMatrix_inv, caiFuHadamardMatrix, booleanHadamardEntry]

/-- The fixed matrix supplies an unconditional checked nonplanar
binary CSP hard source in any presented original number field. -/
theorem caiFuTheorem55_crossingBinary_encodedHard (P : Presentation 2) :
    CheckedRawCSPStructuredTuringHard P
      (GraphMatrix.matrixLanguage (fun x y : Fin 2 => if x = y then (2 : P.K) else 1)) := by
  let M : Fin 2 → Fin 2 → P.K := fun i j => if i = j then 2 else 1
  have values : (fun i j : Fin 2 => (GraphMatrix.positiveRationalTwoStateMatrix 2 1 2 i j : P.K)) = M := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, GraphMatrix.positiveRationalTwoStateMatrix]
  have hard := GraphMatrix.nonnegativeRationalTwoStateStructuredSharpPComplete_exactField
    P 2 1 2 (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)
  rw [values] at hard
  intro problem
  obtain ⟨reduce⟩ := hard problem
  exact ⟨reduce.toOneRoundAdaptive (checkedRawCSP_coordinatePolynomialOutputSize P
    (GraphMatrix.matrixLanguage M))⟩

end SymPlGH.Bridge
