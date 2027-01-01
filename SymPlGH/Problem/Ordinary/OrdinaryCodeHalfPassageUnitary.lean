module

public import SymPlGH.Problem.Ordinary.OrdinaryHadamardCodePassage
public import SymPlGH.Core.Code.CodeProjectionReaderSlide

/-!
# Unitary restriction and the two original unit maps

The isometric cut inclusions preserve the Hilbert-space pairing
of the half-passage. The numerical Hadamard unit flips give
rectangular naturality for the uniform site and the matrix cup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix Classical Kronecker

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- A cable which flips every vector beside the matrix cup
is natural for that actual rectangular cup. -/
theorem ordinaryHalfPassage_cup_natural_of_flip {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : Matrix (Y × (V × V)) ((V × V) × Y) ℂ)
    (action : ∀ v : Y → ℂ,
      U *ᵥ (fun p => (1 : Matrix V V ℂ) p.1.1 p.1.2 * v p.2) =
        fun p => v p.1 * (1 : Matrix V V ℂ) p.2.1 p.2.2) :
    MatrixPassNatural unitCarrierPassage U (codeCarrierCup : Matrix (V × V) Unit ℂ) := by
  rw [matrixPassNatural_iff_block]
  intro d t
  cases t
  ext c b
  let v : Y → ℂ := Pi.single b 1
  have h := congrFun (action v) (c,d)
  change (U *ᵥ (fun p => (1 : Matrix V V ℂ) p.1.1 p.1.2 * v p.2)) (c,d) =
    v c * (1 : Matrix V V ℂ) d.1 d.2 at h
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
  have entry (z : V × V) :
      (∑ k : Y, U (c,d) (z,k) * ((1 : Matrix V V ℂ) z.1 z.2 * v k)) =
        U (c,d) (z,b) * (1 : Matrix V V ℂ) z.1 z.2 := by
    rw [Finset.sum_eq_single b]
    · simp [v]
    · intro k _ off
      simp [v, Pi.single_eq_of_ne off]
    · simp
  simp only [entry] at h
  simp only [codeCarrierCup, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_unique, passageBlock, unitCarrierPassage, Matrix.submatrix_apply]
  rw [show (1 : Matrix Y Y ℂ) c b = v c by simp [v, Matrix.one_apply, Pi.single_apply]]
  calc
    _ = ∑ z : V × V, U (c,d) (z,b) * (1 : Matrix V V ℂ) z.1 z.2 :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    _ = _ := h.trans (mul_comm _ _)

variable {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)

local notation "R" => ordinaryHadamardFourCycle H
local notation "U" => successiveCablePassage R R
local notation "Mat" => Matrix (Fin q) (Fin q) ℂ

/-- The original one-site uniform state, in the one-column
matrix convention of the carrier naturality equations. -/
def ordinaryUniformPoint (V : Type) : Matrix V Unit ℂ := fun _ _ => 1

variable (symm : ∀ i j, H i j = H j i)
  (phase : ∀ i j, H i j * star (H i j) = 1)
  (gram : H * Hᴴ = (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))

end SymPlGH
