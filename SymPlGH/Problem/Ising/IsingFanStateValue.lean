module

public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Problem.Ising.IsingFanFactorization

/-!
# Colour and Fourier values of an Ising fan

The arm product joins the selected leg of each coordinate to the
first terminal and its other legs to the second. Expanding the
separate Boolean kernels computes the normalized binary Fourier
table and its scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {K : Type*} [Field K]

def IsingFanStateValue.bitSign (p x : Bool) : K := if p && x then -1 else 1
open IsingFanStateValue

private theorem bitSign_parity {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Bool) (x : Bool) :
    (∏ j ∈ S, bitSign (K := K) (p j) x) =
      bitSign (decide ((∑ j ∈ S, if p j then (1 : ℕ) else 0) % 2 = 1)) x := by
  cases x
  · simp [bitSign]
  · have each (j : Fin n) : bitSign (K := K) (p j) true = (-1 : K)^(if p j then (1 : ℕ) else 0) := by
      cases p j <;> simp [bitSign]
    simp only [each]
    rw [Finset.prod_pow_eq_pow_sum]
    let m := ∑ j ∈ S, if p j then (1 : ℕ) else 0
    change (-1 : K)^m = bitSign (decide (m % 2 = 1)) true
    have periodic : (-1 : K)^m = (-1 : K)^(m % 2) := by
      calc
        _ = (-1 : K)^(m % 2 + 2 * (m / 2)) := congrArg (fun k : ℕ => (-1 : K)^k) (Nat.mod_add_div m 2).symm
        _ = _ := by simp [pow_add,pow_mul]
    rw [periodic]
    have rem : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases rem with r | r <;> simp [bitSign,r]

/-- Inverse Boolean kernel with its common factor of two retained. -/
def isingFanArm (weight : Bool → K) (x y : Bool) : K :=
  ∑ p : Bool, weight p * bitSign p x * bitSign p y

variable {d n : ℕ}

private def armTarget (probe : FanProbes K d n) (left right : Cube d) (i : Fin d) (j : Fin n) : Bool :=
  if j = (probe i).1 then left i else right i

private theorem terminal_sign (probe : FanProbes K d n)
    (letters : Fin d → Fin n → Bool) (left right : Cube d) (i : Fin d) :
    (∏ j, bitSign (K := K) (letters i j) (armTarget probe left right i j)) =
      bitSign (fanTerminalBits probe letters i).1 (left i) *
        bitSign (fanTerminalBits probe letters i).2 (right i) := by
  let j := (probe i).1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have rest :
      (∏ k ∈ Finset.univ.erase j, bitSign (K := K) (letters i k) (armTarget probe left right i k)) =
        ∏ k ∈ Finset.univ.erase j, bitSign (letters i k) (right i) := by
    apply Finset.prod_congr rfl
    intro k hk
    have other : k ≠ (probe i).1 := (Finset.mem_erase.mp hk).1
    simp only [armTarget,ite_eq_right other]
  rw [rest,bitSign_parity]
  simp [armTarget,fanTerminalBits,j]

variable [NeZero (2 : K)]

end SymPlGH.IsingProbes
