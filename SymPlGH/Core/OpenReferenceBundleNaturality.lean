module

public import SymPlGH.Core.OpenReferenceTypedNaturality

/-!
# An ordered bundle of references through one carrier

The right reference crosses the carrier first. The left reference
then crosses, retaining the output of the first passage. The two
endpoint comparisons act on their original separate positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {F : Type*} [Field F]
local notation "Id[" X "]" => (1 : Matrix X X F)

/-- Move the two original reference factors across the same carrier. -/
def referenceBundlePass {U U' V V' X : Type*} [Fintype U] [DecidableEq U]
    [Fintype X] [Fintype V'] [DecidableEq V']
    (left : Matrix (X × U') (U × X) F) (right : Matrix (X × V') (V × X) F) :
    Matrix (X × (U' × V')) ((U × V) × X) F :=
  referenceTrailingIdentity left V' * (Id[U] ⊗ₖ right).submatrix id (Equiv.prodAssoc U V X)

variable {U U₁ V V₁ U' U₁' V' V₁' X : Type*} [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype V']
  [Fintype U₁] [Fintype V₁] [DecidableEq V₁] [Fintype V₁'] [DecidableEq V₁']

/-- The ordered bundle compares by the tensor of the two
endpoint maps. Each factor keeps its own source chart. -/
theorem TypedReferenceNatural.bundle
    {f : Matrix (X × U₁) (U × X) F} {f' : Matrix (X × U₁') (U' × X) F}
    {g : Matrix (X × V₁) (V × X) F} {g' : Matrix (X × V₁') (V' × X) F}
    {a : Matrix U' U F} {a₁ : Matrix U₁' U₁ F} {b : Matrix V' V F} {b₁ : Matrix V₁' V₁ F}
    (left : TypedReferenceNatural f f' a a₁) (right : TypedReferenceNatural g g' b b₁) :
    TypedReferenceNatural (referenceBundlePass f g) (referenceBundlePass f' g')
      (a ⊗ₖ b) (a₁ ⊗ₖ b₁) := by
  let before := (a ⊗ₖ b) ⊗ₖ Id[X]
  let middle := a ⊗ₖ (Id[X] ⊗ₖ b₁)
  let after := Id[X] ⊗ₖ (a₁ ⊗ₖ b₁)
  let e := Equiv.prodAssoc U V X
  let e' := Equiv.prodAssoc U' V' X
  let R := (Id[U] ⊗ₖ g).submatrix id e
  let R' := (Id[U'] ⊗ₖ g').submatrix id e'
  let L := referenceTrailingIdentity f V₁
  let L' := referenceTrailingIdentity f' V₁'
  have first : R' * before = middle * R := by
    have regroup : before = (a ⊗ₖ (b ⊗ₖ Id[X])).submatrix e' e := by
      ext ⟨⟨u',v'⟩,x'⟩ ⟨⟨u,v⟩,x⟩
      exact mul_assoc (a u' u) (b v' v) (Id[X] x' x)
    change g' * (b ⊗ₖ Id[X]) = (Id[X] ⊗ₖ b₁) * g at right
    have first := Matrix.submatrix_mul_equiv (Id[U'] ⊗ₖ g') (a ⊗ₖ (b ⊗ₖ Id[X])) id e' e
    have second := Matrix.submatrix_mul_equiv middle (Id[U] ⊗ₖ g) id (Equiv.refl _) e
    dsimp only [R',R,middle] at first second ⊢
    rw [regroup,first]
    change ((Id[U'] ⊗ₖ g') * (a ⊗ₖ (b ⊗ₖ Id[X]))).submatrix id e = _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,right]
    simpa only [Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_kronecker_mul,Matrix.mul_one]
      using second.symm
  have second : L' * middle = after * L := by
    let d := Equiv.prodAssoc U X V₁
    let d' := Equiv.prodAssoc U' X V₁'
    let o := Equiv.prodAssoc X U₁ V₁
    let o' := Equiv.prodAssoc X U₁' V₁'
    have middleRead : middle = ((a ⊗ₖ Id[X]) ⊗ₖ b₁).submatrix d'.symm d.symm :=
      (Matrix.kronecker_assoc' a Id[X] b₁).symm
    have afterRead : after = ((Id[X] ⊗ₖ a₁) ⊗ₖ b₁).submatrix o'.symm o.symm :=
      (Matrix.kronecker_assoc' Id[X] a₁ b₁).symm
    change f' * (a ⊗ₖ Id[X]) = (Id[X] ⊗ₖ a₁) * f at left
    change (f' ⊗ₖ Id[V₁']).submatrix o'.symm d'.symm * middle = after *
      (f ⊗ₖ Id[V₁]).submatrix o.symm d.symm
    rw [middleRead,afterRead,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,left]
  change (L' * R') * before = after * (L * R)
  rw [Matrix.mul_assoc,first,← Matrix.mul_assoc,second,Matrix.mul_assoc]

end SymPlGH.CopyPartition
