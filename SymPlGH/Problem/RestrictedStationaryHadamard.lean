module

public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Core.Matrix.MatrixClassProjection
/-!
# A literal Hadamard on one cell of the stationary atlas

On each old support component, the columns of a selected dual class
repeat up to a whole-column phase along the opposite twin fibres.
The restricted phase Gram counts those fibres with their exact size.
Both saturation equations make the resulting local table square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Core
open scoped BigOperators Classical Matrix

private def restrictedClass {C I B : Type} (p : C → I) (b : I → B) (c : B) :
    {x : C // b (p x) = c} → {i : I // b i = c} :=
  fun x => ⟨p x.val,x.property⟩

private theorem restrictedClass_fibre_card
    {C I B : Type} [Fintype C] (p : C → I) (block : I → B) (c : B)
    (width : ℕ) (fibres : ∀ i, Nat.card {x : C // p x = i} = width)
    (i : {j : I // block j = c}) :
    Nat.card {x : {x : C // block (p x) = c} // restrictedClass p block c x = i} = width := by
  let e : {x : {x : C // block (p x) = c} // restrictedClass p block c x = i} ≃
      {x : C // p x = i.val} := {
    toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
    invFun x := ⟨⟨x.val,(congrArg block x.property).trans i.property⟩,Subtype.ext x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  exact fibres i.val

/-- Count a fibre of a composite numbering using the uniform first fibres. -/
theorem natCard_composite_fibre
    {C I B : Type} [Fintype C] [Fintype I] (p : C → I) (block : I → B) (c : B)
    (width : ℕ) (fibres : ∀ i, Nat.card {x : C // p x = i} = width) :
    Nat.card {x : C // block (p x) = c} = Nat.card {i : I // block i = c} * width := by
  have cards := Fintype.card_congr (Equiv.sigmaFiberEquiv (restrictedClass p block c))
  rw [Fintype.card_sigma] at cards
  have count (i : {j : I // block j = c}) :
      Fintype.card {x : {x : C // block (p x) = c} // restrictedClass p block c x = i} = width := by
    rw [← Nat.card_eq_fintype_card]
    exact restrictedClass_fibre_card p block c width fibres i
  simpa only [count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Nat.card_eq_fintype_card] using cards.symm

/-- A sum over `C` of a function of the class splits as `width` times the sum over classes when all
    fibres have size `width`. -/
theorem sum_over_uniform_classes
    {C I K : Type} [Fintype C] [Fintype I] [Semiring K] (f : C → I) (v : I → K)
    (width : ℕ) (fibres : ∀ i, Nat.card {x : C // f x = i} = width) :
    (∑ x, v (f x)) = (width : K) * ∑ i, v i := by
  have regroup := Fintype.sum_equiv (Equiv.sigmaFiberEquiv f)
    (fun pair : Σ i, {x : C // f x = i} => v pair.1)
    (fun x : C => v (f x)) (fun ⟨i,x⟩ => congrArg v x.property.symm)
  rw [← regroup,Fintype.sum_sigma,Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,fibres,nsmul_eq_mul]

variable {q : ℕ}

end SymPlGH.TwoSorted
