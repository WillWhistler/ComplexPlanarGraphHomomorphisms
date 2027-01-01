module

public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotPassageRead
public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotDefect

/-!
# The ordinary round trip around the physical matrix pair

The double passage is the conjugated square times the square
on the disjoint first pair. A commuting third-site operator
can therefore be passed across the complete round trip. Acting
with its transpose on the cup reads the original matrix entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {C : Type} [Fintype C] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "assoc" => Equiv.symm (Equiv.prodAssoc C C C)
local notation "I" => (1 : Matrix C C ℂ)
local notation "I₂" => (1 : Matrix Pair Pair ℂ)

/-- Act on the last original site, holding the first two. -/
def ordinaryThirdSite (X : Matrix C C ℂ) : Matrix Triple Triple ℂ :=
  (I₂ ⊗ₖ X).submatrix assoc assoc

omit [Fintype C] in
/-- Reversing the three sites of the third-site operator of `X` gives `X` tensored with the
    identity on two sites. -/
theorem ordinaryThirdSite_mirror (X : Matrix C C ℂ) :
    (ordinaryThirdSite X).submatrix (ordinaryReverseThree C) (ordinaryReverseThree C) = X ⊗ₖ I₂ := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  change I₂ (c,b) (f,e) * X a d = X a d * I₂ (b,c) (e,f)
  have swapped : I₂ (c,b) (f,e) = I₂ (b,c) (e,f) := by simp [Matrix.one_apply, and_comm]
  rw [swapped, mul_comm]

private theorem thirdSite_apply_cup (X : Matrix C C ℂ) (v : C → ℂ) :
    ordinaryThirdSite X *ᵥ (fun p => v p.1 * I p.2.1 p.2.2) =
      fun p => v p.1 * X p.2.2 p.2.1 := by
  funext ⟨a,b,c⟩
  change (∑ p : Triple, (I₂ (a,b) (p.1,p.2.1) * X c p.2.2) *
    (v p.1 * I p.2.1 p.2.2)) = _
  simp only [Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero]
  simp [ite_and, Finset.sum_ite_eq, mul_comm]

private theorem firstTwo_commutes_thirdSite (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ) :
    Commute (ordinaryFirstTwo R) (ordinaryThirdSite X) := by
  change _ * _ = _ * _
  rw [ordinaryFirstTwo, ordinaryThirdSite, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The two ordinary half-passages in sequence are the anchored
conjugated square followed by the first adjacent square. -/
theorem ordinaryPairRoundTrip_eq_conjugatedSquare (R : Matrix Pair Pair ℂ) (source : Rᴴ*R = 1)
    (target : R*Rᴴ = 1) :
    successiveCablePassage R R * successiveCarrierPassage R R =
      ordinaryConjugatedSquare R * (ordinaryFirstTwo R * ordinaryFirstTwo R) := by
  let U := successiveCablePassage R R
  let V := successiveCarrierPassage R R
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  have aIso : Aᴴ*A = 1 := (ordinaryFirstTwo_unitary R source target).1
  have order := (Matrix.submatrix_mul_equiv U V id assoc id).symm
  rw [Matrix.submatrix_id_id, ordinaryPairToRight_read, ordinaryPairToLeft_read] at order
  change U * V = (A*(B*B)*Aᴴ)*(A*A)
  rw [order, Matrix.mul_assoc (A*(B*B)) Aᴴ, ← Matrix.mul_assoc Aᴴ A, aIso, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- If the conjugated square commutes with the transposed atom
action, the round trip fixes that atom column beside every host
vector. -/
theorem ordinaryPairRoundTrip_fixes_atom_of_two_cups
    (R : Matrix Pair Pair ℂ) (source : Rᴴ*R = 1) (target : R*Rᴴ = 1)
    (pairToRight : ∀ v : C → ℂ, successiveCablePassage R R *ᵥ (fun p => I p.1.1 p.1.2 * v p.2) =
      fun p => v p.1 * I p.2.1 p.2.2)
    (pairToLeft : ∀ v : C → ℂ, successiveCarrierPassage R R *ᵥ (fun p => v p.1 * I p.2.1 p.2.2) =
      fun p => I p.1.1 p.1.2 * v p.2)
    (X : Matrix C C ℂ)
    (commutes : Commute (ordinaryConjugatedSquare R) (ordinaryThirdSite Xᵀ))
    (v : C → ℂ) :
    (successiveCablePassage R R * successiveCarrierPassage R R) *ᵥ
        (fun p => v p.1 * X p.2.1 p.2.2) =
      (fun p => v p.1 * X p.2.1 p.2.2) := by
  let U := successiveCablePassage R R
  let V := successiveCarrierPassage R R
  let G := ordinaryConjugatedSquare R
  let A := ordinaryFirstTwo R
  let L := ordinaryThirdSite Xᵀ
  let cup (p : Triple) := v p.1 * I p.2.1 p.2.2
  have fixed : (U*V) *ᵥ cup = cup := by
    rw [← Matrix.mulVec_mulVec, pairToLeft v, pairToRight v]
  have atom : L *ᵥ cup = fun p => v p.1 * X p.2.1 p.2.2 :=
    thirdSite_apply_cup Xᵀ v
  have disjoint : Commute A L := firstTwo_commutes_thirdSite R _
  have law : Commute (U*V) L := by
    rw [ordinaryPairRoundTrip_eq_conjugatedSquare R source target]
    exact commutes.mul_left (disjoint.mul_left disjoint)
  rw [← atom, Matrix.mulVec_mulVec, law.eq, ← Matrix.mulVec_mulVec, fixed]

end SymPlGH
