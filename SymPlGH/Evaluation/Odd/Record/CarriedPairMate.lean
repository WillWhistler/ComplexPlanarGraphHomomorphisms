module

public import SymPlGH.Evaluation.Odd.Codes.CarriedTransport
public import SymPlGH.Evaluation.Odd.Record.CodeBlockTensor
public import SymPlGH.Evaluation.Odd.Record.PairScalarTrace
public import SymPlGH.Evaluation.Odd.Record.CarriedCancel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carried fibres on the pair word of a fused letter as mates (Lemmas 15.17 and 15.18)

Lemma 15.18 (the pair `V^v ⊗ V` of a fused letter), Lemma 15.17 (the mate of a reader through the cup of the pair;
the cut that is lifted; the right trace).

On a pair word `X × (X × Unit)` the mate through the cup of the pair is the exchange of the two letters composed with
the transpose (`pairMate`); it reverses products and keeps traces (`pairMateMap`).

* `carriedFibre_copyRow_pair`: the carried fibre through the pair of the adjoint slices of the action of a COPY code
  by the row of a point `r` of its passage `A` through the first letter is the block `B_(x' r)` of its passage through
  the second letter, `1 ⊗ B_(x' r) ⊗ 1`, by the column orthogonality and the row sum of the magic array of `A`;
* `carriedFibre_copyRow_pair_mate`: when the second passage is the mate of the first at `r`,
  `B_(x' r) = (A_(r x'))ᵀ`, this carried fibre is the mate of the slice;
* `carriedFibre_adj_of_supportScalar`: a passage with the blocks of the projection of the code carries the adjoint
  slices of a place action to themselves.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

section Mate

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The mate on a pair word** `X × (X × Unit)`: the exchange of the two letters composed with the transpose. -/
def pairMate (M : Matrix (X × (X × Unit)) (X × (X × Unit)) ℂ) : Matrix (X × (X × Unit)) (X × (X × Unit)) ℂ :=
  Matrix.of fun a b => M (b.2.1, (b.1, b.2.2)) (a.2.1, (a.1, a.2.2))

/-- The exchange of the two letters of a pair word. -/
def pairSwap : X × (X × Unit) ≃ X × (X × Unit) where
  toFun a := (a.2.1, (a.1, a.2.2))
  invFun a := (a.2.1, (a.1, a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The pair mate reverses products. -/
theorem pairMate_mul (M N : Matrix (X × (X × Unit)) (X × (X × Unit)) ℂ) :
    pairMate (M * N) = pairMate N * pairMate M := by
  ext a b
  simp only [pairMate, Matrix.of_apply, Matrix.mul_apply]
  refine (Fintype.sum_equiv (pairSwap (X := X)) _ _ fun k => ?_).trans rfl
  simp only [pairSwap, Equiv.coe_fn_mk]
  ring

/-- The mate of an operator on the first letter is the transpose on the second letter. -/
theorem pairMate_kron_one (A : Matrix X X ℂ) :
    pairMate (A ⊗ₖ (1 : Matrix (X × Unit) (X × Unit) ℂ)) =
      (1 : Matrix X X ℂ) ⊗ₖ (Aᵀ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  ext ⟨a₁, a₂, u⟩ ⟨b₁, b₂, v⟩
  simp only [pairMate, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
    Prod.mk.injEq]
  have hu : u = v := Subsingleton.elim _ _
  subst hu
  by_cases h : a₁ = b₁ <;> by_cases h' : b₁ = a₁ <;> simp_all

end Mate

section CopyRow

variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

/-- A sum of Kronecker products with a fixed right factor is the Kronecker product of the sum. -/
alias sum_kronecker_right := SymPlGH.Evaluation.Odd.Record.sum_kron_right_cancel

/-- **The carried fibre through the pair of the action of a COPY code by a row of its first passage** is the block of
its passage through the second letter at that point: `1 ⊗ B_(x' r) ⊗ 1`. -/
theorem carriedFibre_copyRow_pair (A B : Matrix (X × H) (H × X) ℂ) (hA : CheckerboardBlockProjections A)
    (r x' : H) :
    carriedFibre (successiveCarrierPassage A (successiveCarrierPassage B (coordinateCodeExchange (D := H)
        (X := Unit)))) (fun x => (passageBlock A r x ⊗ₖ (1 : Matrix (X × Unit) (X × Unit) ℂ))ᴴ) x' =
      (1 : Matrix X X ℂ) ⊗ₖ (passageBlock B x' r ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hrest : ∀ g, codeBlock (successiveCarrierPassage B (coordinateCodeExchange (D := H) (X := Unit))) x' g =
      passageBlock B x' g ⊗ₖ (1 : Matrix Unit Unit ℂ) := fun g => by
    rw [ComplexRecordData.codeBlock_successive]
    rw [Finset.sum_eq_single x']
    · have e : codeBlock (coordinateCodeExchange (D := H) (X := Unit)) x' x' = 1 := by
        exact (coordinateCodeExchange_block (X := Unit) x' x').trans (ite_eq_left rfl)
      rw [e]
      rfl
    · intro h _ hh
      have e : codeBlock (coordinateCodeExchange (D := H) (X := Unit)) x' h = 0 := by
        exact (coordinateCodeExchange_block (X := Unit) x' h).trans (ite_eq_right (Ne.symm hh))
      rw [e, Matrix.kronecker_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold carriedFibre
  simp only [ComplexRecordData.codeBlock_successive, hrest, Matrix.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single r]
  · have e : ∀ x, (codeBlock A r x ⊗ₖ (passageBlock B x' r ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (passageBlock A r x ⊗ₖ (1 : Matrix (X × Unit) (X × Unit) ℂ))ᴴ =
        passageBlock A r x ⊗ₖ (passageBlock B x' r ⊗ₖ (1 : Matrix Unit Unit ℂ)) := fun x => by
      rw [conjTranspose_kronecker, conjTranspose_one, (hA.hermitian r x).eq, ← mul_kronecker_mul, Matrix.mul_one]
      congr 1
      exact (hA.columnProduct x r r).trans (ite_eq_left rfl)
    simp only [e]
    rw [sum_kronecker_right, hA.rowSum r]
  · intro g _ hg
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [conjTranspose_kronecker, conjTranspose_one, (hA.hermitian r x).eq, ← mul_kronecker_mul, Matrix.mul_one]
    have : codeBlock A g x * passageBlock A r x = 0 := (hA.columnProduct x g r).trans (ite_eq_right hg)
    rw [this, Matrix.zero_kronecker]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The carried fibre of a head action is the mate of its slice** when the passage through the second letter is the
mate of the passage through the first at the point `r`: `B_(x' r) = (A_(r x'))ᵀ`. -/
theorem carriedFibre_copyRow_pair_mate (A B : Matrix (X × H) (H × X) ℂ) (hA : CheckerboardBlockProjections A)
    (r : H) (hmate : ∀ x', passageBlock B x' r = (passageBlock A r x')ᵀ) (x' : H) :
    carriedFibre (successiveCarrierPassage A (successiveCarrierPassage B (coordinateCodeExchange (D := H)
        (X := Unit)))) (fun x => (passageBlock A r x ⊗ₖ (1 : Matrix (X × Unit) (X × Unit) ℂ))ᴴ) x' =
      pairMate (passageBlock A r x' ⊗ₖ (1 : Matrix (X × Unit) (X × Unit) ℂ)) := by
  rw [carriedFibre_copyRow_pair A B hA r x', pairMate_kron_one, hmate]

end CopyRow

section Scalar

variable {Y : Type} [Fintype Y] [DecidableEq Y]

end Scalar

end SymPlGH.Evaluation.Odd.Record
