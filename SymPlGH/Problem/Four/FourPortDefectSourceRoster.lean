module

public import SymPlGH.Problem.Four.FourPortDefectBooleanSource
public import SymPlGH.Problem.Ising.IsingBinaryFourier

/-!
# An exact two-symbol Boolean hardness source

Inverse Fourier transformation uses only division by sixteen.
The fixed source language has the chosen even four-port Fourier table
and the zero-field Ising binary with off-diagonal ratio two.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge SymPlGH.Core
open scoped BigOperators Classical

variable {K : Type} [Field K]

private def binaryWordCube (n : ℕ) : (Fin n → Fin 2) ≃ Cube n :=
  Equiv.piCongrRight fun _ => finTwoEquiv

private theorem read_boolean_hadamard_entry : ∀ (a b : Fin 2),
    (booleanHadamardEntry a b : K) =
      if finTwoEquiv b then (if finTwoEquiv a then -1 else 1) else 1 := by
  intro a b
  fin_cases a <;> fin_cases b <;> rfl

/-- Converting 0/1 names from `Fin 2` to `Bool` preserves the ordered
Hadamard transform and the distinction between its bit positions. -/
theorem caiFuFullHadamard_eq_cubeCharacters {n : ℕ} (table : Cube n → K) (bits : Fin n → Fin 2) :
    caiFuFullHadamard (fun x => table (finTwoEquiv ∘ x)) bits =
      ∑ x : Cube n, table x * booleanCharacter x (finTwoEquiv ∘ bits) := by
  unfold caiFuFullHadamard
  apply Fintype.sum_equiv (binaryWordCube n)
  intro x
  congr 1
  unfold booleanCharacter
  apply Finset.prod_congr rfl
  intro i _
  exact read_boolean_hadamard_entry (K := K) (x i) (bits i)

/-- The physical four-port Boolean table with the prescribed full transform. -/
def fourPortInverseWalsh (F : Cube 4 → K) (x : Cube 4) : K :=
  ((2 : K)^4)⁻¹ * ∑ s : Cube 4, F s * booleanCharacter s x

def FourPortDefectSourceRoster.sourceArity : Fin 2 → ℕ :=
  Fin.cases (motive := fun _ : Fin 2 => ℕ) 2 (fun _ => 4)
open FourPortDefectSourceRoster

/-- The binary and the four-port gate are the two literal entries in the
source language. No chart or recognition procedure is part of the input. -/
def fourPortDefectSourceRoster (P : Presentation 2) (F : Cube 4 → P.K) : WeightedLanguage P.K 2 where
  signatureCount := 2
  arity := sourceArity
  signature := fun label => Fin.cases
    (motive := fun i : Fin 2 => (Fin (sourceArity i) → Fin 2) → P.K)
    (scaledIsingBooleanSignature P 1 2).table
    (fun _ x => fourPortInverseWalsh F (finTwoEquiv ∘ x)) label

end SymPlGH.SheetSelector
