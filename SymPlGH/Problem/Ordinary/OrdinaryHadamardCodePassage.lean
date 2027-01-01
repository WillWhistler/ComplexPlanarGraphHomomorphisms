module

public import SymPlGH.Problem.Ordinary.OrdinaryHalfPassageRange
public import SymPlGH.Problem.Ordinary.OrdinaryHadamardHalfPassageLaws
public import SymPlGH.Problem.Ordinary.OrdinaryCodeProduct
public import SymPlGH.Problem.Ordinary.OrdinaryFourCycleGraph
public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement
public import SymPlGH.Core.Physical.PhysicalDoubleCodePassage

/-!
# The ordinary code inclusion through the Hadamard half-passage

The original pair projection fixes the physical identity cup.
The single-site unit is also transparent to the half-passage.
The physically traced marginal therefore preserves the common
range and gives the exact inclusion slide in its atom chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlacedUniformCodeModel

open SymPlGH CopyPartition
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {K : Type} [Field K]
  {L : OrderedTensorLibrary (Fin q) K} {embed : K →+* ℂ}
  (D : PlacedUniformCodeModel L embed)

local notation "Atom" => Fin D.split.blockCount
local notation "Pair" => Fin q × Fin q
local notation "e" => finTwoArrowEquiv (Fin q)

private theorem numberedAtomChart_cup (a₀ : Atom) :
    let α := ordinaryCodeAtomLength D.split a₀
    D.numberedAtomChart a₀ *ᵥ (fun _ => α) = fun p => (1 : Matrix (Fin q) (Fin q) ℂ) p.1 p.2 := by
  intro α
  have live : α ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast D.split.size_pos a₀)).ne'
  funext p
  change (∑ a : Atom, (α⁻¹ * D.split.codeAtom a p.1 p.2) * α) = _
  calc
    _ = ∑ a : Atom, D.split.codeAtom a p.1 p.2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_right_comm, inv_mul_cancel₀ live, one_mul]
    _ = _ := by
      rw [← Matrix.sum_apply, D.split.codeAtom_sum]

/-- The identity cup at the original physical cut compresses
to the constant column of common atom lengths. -/
theorem numberedAtomChart_cupRead (a₀ : Atom) :
    (D.numberedAtomChart a₀)ᴴ * Matrix.of (fun (p : Pair) (_ : Unit) =>
      (1 : Matrix (Fin q) (Fin q) ℂ) p.1 p.2) =
      Matrix.of (fun (_ : Atom) (_ : Unit) => ordinaryCodeAtomLength D.split a₀) := by
  let J := D.numberedAtomChart a₀
  let c : Matrix Atom Unit ℂ := fun _ _ => ordinaryCodeAtomLength D.split a₀
  let omega : Matrix Pair Unit ℂ := fun p _ => (1 : Matrix (Fin q) (Fin q) ℂ) p.1 p.2
  have read : J*c = omega := by
    ext p u
    exact congrFun (D.numberedAtomChart_cup a₀) p
  change Jᴴ * omega = c
  rw [← read, ← Matrix.mul_assoc, D.numberedAtomChart_isometric, Matrix.one_mul]

end SymPlGH.PlacedUniformCodeModel

namespace SymPlGH.OrdinaryUniformCodeModel

open SymPlGH CopyPartition
open scoped Matrix Classical Kronecker

variable {q : ℕ} {K : Type} [Field K]
  {M : Matrix (Fin q) (Fin q) K} {embed : K →+* ℂ}
  (D : OrdinaryUniformCodeModel {M} embed)

local notation "Atom" => Fin D.split.blockCount
local notation "Pair" => Fin q × Fin q
local notation "e" => finTwoArrowEquiv (Fin q)

/-- The identity cup at the original physical cut compresses
to the constant column of common atom lengths. -/
theorem numberedAtomChart_cupRead (a₀ : Atom) :
    (D.numberedAtomChart a₀)ᴴ * Matrix.of (fun (p : Pair) (_ : Unit) =>
      (1 : Matrix (Fin q) (Fin q) ℂ) p.1 p.2) =
      Matrix.of (fun (_ : Atom) (_ : Unit) => ordinaryCodeAtomLength D.split a₀) :=
  PlacedUniformCodeModel.numberedAtomChart_cupRead D a₀

end SymPlGH.OrdinaryUniformCodeModel
