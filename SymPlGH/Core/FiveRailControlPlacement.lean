module

public import SymPlGH.Core.FiveRailControl

/-!
# COPY, passage, and multiplication on the controlled contour

The left rail copies its label before the ordinary passage.
The right rail multiplies the output label with its old label.
The spectator rails stay in their original positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P Q X : Type*} [DecidableEq P] [DecidableEq Q] [DecidableEq X]

local notation "Tail" => X×(Q×P)

/-- Copy the left unaltered label beside the ordinary passage. -/
def controlDuplicate : Matrix (Q×(Q×Tail)) (Q×Tail) ℂ :=
  ((coordinateCopy (C := Q)) ⊗ₖ (1 : Matrix Tail Tail ℂ)).submatrix (Equiv.prodAssoc Q Q Tail).symm id

/-- Pass the copied label through the host, leaving the original
left label and the final two rails alone. -/
def controlPass (S : Matrix (X×Q) (Q×X) ℂ) :
    Matrix (Q×(X×(Q×(Q×P)))) (Q×(Q×Tail)) ℂ :=
  (1 : Matrix Q Q ℂ) ⊗ₖ
    (S ⊗ₖ (1 : Matrix (Q×P) (Q×P) ℂ)).submatrix
      (Equiv.prodAssoc X Q (Q×P)).symm (Equiv.prodAssoc Q X (Q×P)).symm

/-- Multiplication ties the output label to the right rail. -/
def controlFold : Matrix (Q×Tail) (Q×(X×(Q×(Q×P)))) ℂ :=
  (1 : Matrix Q Q ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ
    (((coordinateCopy (C := Q))ᴴ ⊗ₖ (1 : Matrix P P ℂ)).submatrix id (Equiv.prodAssoc Q Q P).symm))

private def duplicateLeft (b : Q×Tail) : Q×(Q×Tail) :=
  (b.1,(b.1,b.2))

private def duplicateRight (a : Q×Tail) : Q×(X×(Q×(Q×P))) :=
  (a.1,(a.2.1,(a.2.2.1,a.2.2)))

private theorem controlDuplicate_apply (a : Q×(Q×Tail)) (b : Q×Tail) :
    controlDuplicate a b = if a = duplicateLeft b then 1 else 0 := by
  obtain ⟨i,j,t⟩ := a
  obtain ⟨k,u⟩ := b
  change (if (i,j) = (k,k) then (1 : ℂ) else 0) * (if t = u then 1 else 0) =
    if (i,(j,t)) = (k,(k,u)) then 1 else 0
  by_cases h₁ : i = k <;> by_cases h₂ : j = k <;> by_cases h₃ : t = u <;> simp [h₁,h₂,h₃]

private theorem controlFold_apply (a : Q×Tail) (b : Q×(X×(Q×(Q×P)))) :
    controlFold a b = if b = duplicateRight a then 1 else 0 := by
  obtain ⟨i,x,j,p⟩ := a
  obtain ⟨r,y,s,t,q⟩ := b
  change (if i = r then (1 : ℂ) else 0) * ((if x = y then 1 else 0) *
    (star (if (s,t) = (j,j) then 1 else 0) * (if p = q then 1 else 0))) =
    if (r,(y,(s,(t,q)))) = (i,(x,(j,(j,p)))) then 1 else 0
  simp only [Prod.mk.injEq,ite_mul,mul_ite,one_mul,zero_mul,mul_zero]
  split_ifs <;> simp_all [eq_comm]
  grind

variable [Fintype P] [Fintype Q] [Fintype X]

private theorem controlFold_pass_duplicate_apply (S : Matrix (X×Q) (Q×X) ℂ) (a b : Q×Tail) :
    (controlFold (P := P) (Q := Q) (X := X) *
      (controlPass (P := P) S * controlDuplicate (P := P) (Q := Q) (X := X))) a b =
      controlPass S (duplicateRight a) (duplicateLeft b) := by
  rw [Matrix.mul_apply]
  simp only [controlFold_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply]
  simp only [controlDuplicate_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The native three operations and leading spectator give
the literal five-rail controlled matrix after reassociation. -/
theorem fiveRailControl_eq_copy_pass_fold (S : Matrix (X×Q) (Q×X) ℂ) :
    fiveRailControl (P := P) S =
      ((1 : Matrix P P ℂ) ⊗ₖ (controlFold * (controlPass S * controlDuplicate))).submatrix
        (Equiv.prodAssoc P Q Tail) (Equiv.prodAssoc P Q Tail) := by
  ext ⟨⟨p,i⟩,x,j,u⟩ ⟨⟨q,k⟩,y,l,v⟩
  simp only [Matrix.submatrix_apply,Equiv.prodAssoc_apply,Matrix.kronecker_apply,controlFold_pass_duplicate_apply]
  change (if (p,i) = (q,k) ∧ (j,u) = (l,v) then S (x,j) (i,y) else 0) =
    (if p = q then 1 else 0) * ((if i = k then 1 else 0) * (S (x,j) (k,y) *
      (if (j,u) = (l,v) then 1 else 0)))
  by_cases hp : p = q <;> by_cases hi : i = k <;> by_cases tail : (j,u) = (l,v) <;>
    simp [hp,hi,tail]

end SymPlGH.CopyPartition
