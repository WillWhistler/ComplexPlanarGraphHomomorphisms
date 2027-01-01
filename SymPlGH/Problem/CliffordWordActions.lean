module

public import PlanarHom.CubeDirections
public import SymPlGH.Core.SignedPermutationMatrix

/-!
# Clifford generators in the Boolean Fourier basis

The prefix sign precedes the flipped position. With this convention the
positive and negative generators square to opposite scalars, and their
ordered product at one position is the diagonal parity sign there.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube flip_flip flip_apply_same flip_apply_ne flips_commute)
open SymPlGH.Core (signedPermutationMatrix signedPermutationMatrix_mul
  signedPermutationMatrix_id signedPermutationMatrix_neg signedPermutationMatrix_mulVec)
open scoped Classical BigOperators Matrix

variable {K : Type} [CommRing K] {n : ℕ}

/-- The parity sign of a Boolean bit. -/
def bitSign (b : Bool) : K := if b then -1 else 1

/-- Negating a bit negates its sign. -/
@[simp] theorem bitSign_not (b : Bool) : bitSign (K := K) (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

/-- Every bit sign squares to one. -/
@[simp] theorem bitSign_sq (b : Bool) : bitSign (K := K) b ^ 2 = 1 := by
  cases b <;> simp [bitSign]

/-- The parity sign of a specified set of positions. -/
def bitSetSign (ports : Finset (Fin n)) (s : Cube n) : K :=
  ∏ i ∈ ports, bitSign (s i)

/-- The bit set sign squares to `1`. -/
@[simp] theorem bitSetSign_sq (ports : Finset (Fin n)) (s : Cube n) :
    bitSetSign (K := K) ports s ^ 2 = 1 := by
  unfold bitSetSign
  rw [← Finset.prod_pow]
  simp

/-- Flipping coordinate `i` multiplies the set sign by `-1` when `i` lies in the set. -/
theorem bitSetSign_flip (ports : Finset (Fin n)) (s : Cube n) (i : Fin n) :
    bitSetSign (K := K) ports (PlanarHom.Boolean.flip s i) =
      (if i ∈ ports then -1 else 1) * bitSetSign ports s := by
  unfold bitSetSign
  by_cases h : i ∈ ports
  · have away : ∏ j ∈ ports.erase i, bitSign (K := K) (PlanarHom.Boolean.flip s i j) =
        ∏ j ∈ ports.erase i, bitSign (s j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [flip_apply_ne s i j (Finset.ne_of_mem_erase hj)]
    rw [← Finset.prod_erase_mul _ _ h, ← Finset.prod_erase_mul _ _ h,
      away, flip_apply_same, bitSign_not, ite_eq_left h, mul_neg, neg_one_mul]
  · rw [ite_eq_right h, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    rw [flip_apply_ne s i j (fun e => h (e ▸ hj))]

/-- The exterior-algebra sign from the positions earlier than the port. -/
def cliffordPrefix (i : Fin n) (s : Cube n) : K :=
  bitSetSign (Finset.univ.filter (· < i)) s

/-- The Clifford prefix sign squares to one. -/
@[simp] theorem cliffordPrefix_mul_self (i : Fin n) (s : Cube n) :
    cliffordPrefix (K := K) i s * cliffordPrefix i s = 1 := by
  rw [← pow_two, cliffordPrefix, bitSetSign_sq]

end SymPlGH.SheetSelector
