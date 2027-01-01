module

public import SymPlGH.Paper.Section14StepsFiveWireBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of a colour through the dual wire and through the wire of the matrices

For a realisable passage `f` of a one-leg wire `A` (a colour wire) through a wire `X`, with entries
`L_{zx}`:

* `mateMat f`, the passage through the dual wire `X^∨` with the transposed array
  `L^∨_{zx} = (L_{xz})^T` (Section 13.1, the mate; Section 14.3, the dual of a wire type): the half
  turn of `f` (`realisablePassage_mate`).
* `inducedPass (passageBlock f)`, the passage through the wire of the matrices `X ⊗ X^∨`, with the
  entries `L̂_{zx}(Z) = ∑_{x'} L_{x'x} Z L_{x'z}` (the induced passage of Section 14.4): the colour passes
  `X` and then `X^∨` (`realisablePassage_induced`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r

/-- **The mate**: the passage `A ⊗ X^∨ → X^∨ ⊗ A` with the entries `(L_{xz})^T`. -/
def mateMat {A X : Type} (f : Matrix (X × A) (A × X) ℂ) : Matrix (X × A) (A × X) ℂ :=
  fᵀ.submatrix (Equiv.prodComm X A) (Equiv.prodComm A X)

theorem passageBlock_mateMat {A X : Type} (f : Matrix (X × A) (A × X) ℂ) (z x : A) :
    passageBlock (mateMat f) z x = (passageBlock f x z)ᵀ := by
  ext a b; rfl

/-- **The mate of a realisable passage is realisable**, between the dual wires. -/
theorem realisablePassage_mate {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {V : FramedWire D A} {W : FramedWire D X} {f : Matrix (X × A) (A × X) ℂ}
    (h : RealisablePassage V W f) : RealisablePassage V.dual W.dual (mateMat f) := by
  have t := bank_dualTranspose h
  have t1 := bank_dual_product_input t
  have t2 := bank_dual_product_output t1
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp] at t2
  exact t2

/-- The wire of the matrices `X ⊗ X^∨`. -/
def FramedWire.matrices {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X) : FramedWire D (X × X) where
  len := W.len + W.len
  word := W.matricesWord
  chart := W.matricesChart
  iso := orderedProductChart_isometry _ _ W.iso W.dual.iso
  unit := by
    have h := D.neutralCodeMapBank_parallel W.unit W.dual.unit
    rwa [one_kronecker_one] at h

theorem bank_assocOutputLeft {a b c n : ℕ} {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin n → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {C : Matrix (Fin c → Colour) K ℂ}
    {F : Matrix (Fin n → Colour) E ℂ} {T : Matrix (I × (J × K)) E ℂ}
    (h : T ∈ D.neutralCodeMapBank word (Fin.append u (Fin.append v w)) F
      (orderedProductChart A (orderedProductChart B C))) :
    T.submatrix (Equiv.prodAssoc I J K) id ∈ D.neutralCodeMapBank word (Fin.append (Fin.append u v) w) F
      (orderedProductChart (orderedProductChart A B) C) :=
  bank_recast h rfl (Nat.add_assoc a b c) rfl (by rw [Fin.append_assoc]) (Equiv.refl E)
    (Equiv.prodAssoc I J K) (by ext; rfl) (orderedProductChart_assocLeft A B C)

/-- The induced passage, as the colour passing `X` and then `X^∨`. -/
theorem inducedPass_eq {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (f : Matrix (X × A) (A × X) ℂ) :
    inducedPass (passageBlock f) = ((((1 : Matrix X X ℂ) ⊗ₖ mateMat f) *
      (f ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc X A X).symm (Equiv.prodAssoc A X X).symm)).submatrix
        (Equiv.prodAssoc X X A) id := by
  ext ⟨⟨ξ, η⟩, z⟩ ⟨x, ⟨ξ', η'⟩⟩
  simp only [inducedPass, induced, Matrix.of_apply, passageBlock, submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mateMat, transpose_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ξ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun x'' _ => ?_
  rw [Finset.sum_eq_single η' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  ring

/-- **The induced passage on the matrices is realisable**: for a realisable passage `f` of a wire `A`
equal to its dual (a colour wire) through `X`, the induced passage through `X ⊗ X^∨`. -/
theorem realisablePassage_induced {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {V : FramedWire D A} {W : FramedWire D X} {f : Matrix (X × A) (A × X) ℂ}
    (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart)
    (h : RealisablePassage V W f) : RealisablePassage V W.matrices (inducedPass (passageBlock f)) := by
  have g := realisablePassage_mate h
  unfold RealisablePassage at g
  change mateMat f ∈ D.neutralCodeMapBank (Fin.append V.dualWord W.dualWord) (Fin.append W.dualWord V.dualWord)
    (orderedProductChart V.dualChart W.dualChart) (orderedProductChart W.dualChart V.dualChart) at g
  rw [selfWord, selfChart] at g
  have p1 := D.neutralCodeMapBank_parallel h W.dual.unit
  have p2 := D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_assocInputRight p1)
  have q1 := D.neutralCodeMapBank_parallel W.unit g
  have s1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W.iso (orderedProductChart_isometry _ _ V.iso W.dual.iso)) p2 q1
  have s2 := bank_assocOutputLeft s1
  rw [inducedPass_eq]
  unfold RealisablePassage
  convert s2 using 2
  all_goals first | rfl | exact HEq.rfl

end SymPlGH.Paper.StepsFiveWire
