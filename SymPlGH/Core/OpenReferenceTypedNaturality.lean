module

public import SymPlGH.Core.OpenReferenceWordSupport

/-!
# Reference naturality at a change of source

A comparison at the intermediate source is used on the
same reference factor by the two consecutive letters. The
outer comparison uses their two endpoint comparisons.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {F : Type*} [Field F]

local notation "Id[" X "]" => (1 : Matrix X X F)

/-- The comparison can have different coordinates at the two
ends of a carrier passage. -/
def TypedReferenceNatural {U U' V V' X : Type*} [Fintype V] [Fintype U']
    [Fintype X] [DecidableEq X]
    (first : Matrix (X × U') (U × X) F) (second : Matrix (X × V') (V × X) F)
    (source : Matrix V U F) (target : Matrix V' U' F) : Prop :=
  second * (source ⊗ₖ Id[X]) = (Id[X] ⊗ₖ target) * first

variable {U V W U' V' W' X Y : Type*}
  [Fintype V] [Fintype W] [Fintype U'] [Fintype V']
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The comparison at the shared source composes the two squares.
The resulting square uses the two outer charts of the word. -/
theorem TypedReferenceNatural.pair
    {firstL : Matrix (X × V) (U × X) F} {firstR : Matrix (Y × W) (V × Y) F}
    {secondL : Matrix (X × V') (U' × X) F} {secondR : Matrix (Y × W') (V' × Y) F}
    {source : Matrix U' U F} {middle : Matrix V' V F} {target : Matrix W' W F}
    (left : TypedReferenceNatural firstL secondL source middle)
    (right : TypedReferenceNatural firstR secondR middle target) :
    TypedReferenceNatural (referenceCarrierWordPass firstL firstR)
      (referenceCarrierWordPass secondL secondR) source target := by
  let input := source ⊗ₖ Id[X × Y]
  let cut := Id[X] ⊗ₖ (middle ⊗ₖ Id[Y])
  let output := Id[X × Y] ⊗ₖ target
  let next := Equiv.prodAssoc X Y W
  let next' := Equiv.prodAssoc X Y W'
  let L := referenceTrailingIdentity firstL Y
  let L' := referenceTrailingIdentity secondL Y
  let R := (Id[X] ⊗ₖ firstR).submatrix next id
  let R' := (Id[X] ⊗ₖ secondR).submatrix next' id
  have first : L' * input = cut * L := by
    have before : input = referenceTrailingIdentity (source ⊗ₖ Id[X]) Y := by
      rw [show input = source ⊗ₖ (Id[X] ⊗ₖ Id[Y]) from
        congrArg (source ⊗ₖ ·) Matrix.one_kronecker_one.symm]
      exact (Matrix.kronecker_assoc' source Id[X] Id[Y]).symm
    have after : cut = referenceTrailingIdentity (Id[X] ⊗ₖ middle) Y :=
      (Matrix.kronecker_assoc' Id[X] middle Id[Y]).symm
    change secondL * (source ⊗ₖ Id[X]) = (Id[X] ⊗ₖ middle) * firstL at left
    simp only [L,L',before,after,referenceTrailingIdentity_mul,left]
  have second : R' * cut = output * R := by
    have after : output = (Id[X] ⊗ₖ (Id[Y] ⊗ₖ target)).submatrix next' next := by
      rw [show output = (Id[X] ⊗ₖ Id[Y]) ⊗ₖ target from
        congrArg (· ⊗ₖ target) Matrix.one_kronecker_one.symm]
      ext ⟨⟨x,y⟩,w⟩ ⟨⟨x₀,y₀⟩,w₀⟩
      exact mul_assoc (Id[X] x x₀) (Id[Y] y y₀) (target w w₀)
    have before : R' * cut = (Id[X] ⊗ₖ (secondR * (middle ⊗ₖ Id[Y]))).submatrix next' id := by
      have read := Matrix.submatrix_mul_equiv (Id[X] ⊗ₖ secondR) cut next'
        (Equiv.refl (X × (V' × Y))) id
      simpa only [R',cut,Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_kronecker_mul,
        Matrix.mul_one] using read
    have read : output * R = (Id[X] ⊗ₖ ((Id[Y] ⊗ₖ target) * firstR)).submatrix next' id := by
      dsimp only [R]
      rw [after,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    rw [before,read]
    exact congrArg (fun M => (Id[X] ⊗ₖ M).submatrix next' id) right
  change (R' * L') * input = output * (R * L)
  rw [Matrix.mul_assoc,first,← Matrix.mul_assoc,second,Matrix.mul_assoc]

end SymPlGH.CopyPartition
