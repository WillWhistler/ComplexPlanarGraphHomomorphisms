module

public import SymPlGH.Core.PositivePowerPolynomialIrreducible
public import SymPlGH.Problem.AllOnesComponentGenerators

/-! Positive entries put a closed Hadamard frame point in its component through all ones. -/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical Matrix

variable {X K : Type} [Fintype X] [Field K]

/-- The complete positive power closure is irreducible and has
the original matrix and the exponent-zero matrix as points. -/
theorem matrixAllOnesComponent_mem_of_positive_entries
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (closed : @IsClosed _ (matrixFrameTopology X K) F)
    (parallel : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (A : Matrix X X K) (member : A ∈ F) (embed : K →+* ℂ)
    (r : X → X → ℝ) (positive : ∀ i j, 0 < r i j) (read : ∀ i j, embed (A i j) = (r i j : ℂ)) :
    A ∈ matrixAllOnesComponent F ones := by
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology _ _
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology _ _
  let E := matrixFrameCoordinatesHomeomorph (X := X) (K := K)
  let coordinates := matrixCoordinates A
  let values (n : ℕ) : Matrix X X K := fun i j => A i j ^ n
  have valuesMem (n : ℕ) : values n ∈ F := by
    induction n with
    | zero =>
      have zeroth : values 0 = frameOnes := Matrix.ext fun i j => pow_zero _
      exact zeroth.symm ▸ ones
    | succ n ih =>
      have next : values (n+1) = values n ⊙ A := Matrix.ext fun i j => pow_succ _ _
      exact next.symm ▸ parallel _ ih _ member
  let powers : Set (X × X → K) := Set.range (fun n : ℕ => fun i => coordinates i ^ n)
  let C := polynomialClosure (positiveHadamardPowers coordinates)
  have irr : IsIrreducible C := positiveHadamardPowerClosure_isIrreducible coordinates
    (fun p => r p.1 p.2) embed (fun p => read p.1 p.2) (fun p => positive p.1 p.2)
  have eqClosure : C = polynomialClosure powers := positiveHadamardPowerClosure_eq_powerClosure coordinates
    (fun p => r p.1 p.2) embed (fun p => read p.1 p.2) (fun p => positive p.1 p.2)
  have image : E.symm '' C ⊆ F := by
    have contained : powers ⊆ E.symm ⁻¹' F := by
      rintro _ ⟨n,rfl⟩
      exact valuesMem n
    rw [eqClosure, ← affinePolynomialTopology_closure_eq]
    rintro _ ⟨p,hp,rfl⟩
    exact closure_minimal contained (closed.preimage E.symm.continuous) hp
  have zeroPoint : frameOnes ∈ E.symm '' C := by
    refine ⟨fun p => coordinates p ^ 0, eqClosure.symm ▸ subset_polynomialClosure _ ⟨0,rfl⟩,?_⟩
    ext i j
    exact pow_zero _
  have onePoint : A ∈ E.symm '' C := by
    refine ⟨fun p => coordinates p ^ 1,eqClosure.symm ▸ subset_polynomialClosure _ ⟨1,rfl⟩,?_⟩
    ext i j
    exact pow_one _
  exact subset_matrixAllOnesComponent F ones parallel _ image
    (irr.image E.symm E.symm.continuous.continuousOn) zeroPoint onePoint

end SymPlGH.TwoSorted
