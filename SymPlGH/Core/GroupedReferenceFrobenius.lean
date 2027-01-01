module

public import SymPlGH.Core.GroupedReferenceThreeInterchange
public import SymPlGH.Core.GroupedReferenceUnits

/-!
# Frobenius equations on the genuine mixed reference

The two adjacent COPY ranges separate into the corresponding
ranges on the original factors under the same unitary
interchange. Their intersection has the product of the ranks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

local notation "I[" T "]" => (1 : Matrix T T ℂ)

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem individualCopy_ranges (d : Matrix (X × X) X ℂ) (u : Matrix X Unit ℂ)
    (laws : SpecialDaggerFrobeniusMatrix dᴴ u I[X]) :
    let A := copyFirstBlock d
    let B := I[X] ⊗ₖ d
    Commute (A*Aᴴ) (B*Bᴴ) ∧ ((A*Aᴴ)*(B*Bᴴ)).trace = I[X].trace := by
  intro A B
  have middle : Aᴴ*B = d*dᴴ := by
    simpa only [A,B,copyFirstBlock,Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using laws.frobenius.symm
  have through : A*d = B*d := by
    simpa only [A,B,copyFirstBlock,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose laws.assoc
  have meet : (A*Aᴴ)*(B*Bᴴ) = (A*d)*(A*d)ᴴ := by
    calc
      _ = A * (Aᴴ * B) * Bᴴ := by simp only [Matrix.mul_assoc]
      _ = (A*d)*(B*d)ᴴ := by rw [middle,Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← through]
  have copyIso : dᴴ*d = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using laws.special
  have isoA : Aᴴ*A = 1 := by
    dsimp only [A]
    rw [copyFirstBlock_eq,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,copyIso,Matrix.one_mul,Matrix.one_kronecker_one]
  have iso : (A*d)ᴴ*(A*d) = I[X] := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,isoA,Matrix.one_mul,copyIso]
  constructor
  · change (A*Aᴴ)*(B*Bᴴ) = (B*Bᴴ)*(A*Aᴴ)
    have reverse : (B*Bᴴ)*(A*Aᴴ) = (A*d)*(A*d)ᴴ := calc
      _ = ((A*Aᴴ)*(B*Bᴴ))ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      _ = ((A*d)*(A*d)ᴴ)ᴴ := congrArg Matrix.conjTranspose meet
      _ = _ := by rw [Matrix.conjTranspose_mul ((A*d)) ((A*d)ᴴ),Matrix.conjTranspose_conjTranspose]
    exact meet.trans reverse.symm
  · rw [meet,Matrix.trace_mul_comm,iso]

private theorem range_after_interchange {V V' W W' : Type}
    [Fintype V] [DecidableEq V] [Fintype V'] [Fintype W']
    (S : Matrix W W' ℂ) (U : Matrix V V' ℂ) (a : Matrix W' V' ℂ) (b : Matrix W V ℂ)
    (move : S*a = b*U) (inverse : U*Uᴴ=1) :
    b*bᴴ = S*(a*aᴴ)*Sᴴ := by
  calc
    _ = (b*U)*(b*U)ᴴ := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc b,← Matrix.mul_assoc U,inverse,Matrix.one_mul]
    _ = (S*a)*(S*a)ᴴ := by rw [move]
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "G" => A × B

/-- Both three-visit orderings have the same unitary regrouping. -/
theorem groupedReferenceThree_unitary (e : Matrix (B × A) (A × B) ℂ)
    (iso : eᴴ*e=1) (coiso : e*eᴴ=1) :
    let S := groupedReferenceThreeLeft e
    Sᴴ*S=1 ∧ S*Sᴴ=1 := by
  rw [groupedReferenceThreeLeft_eq_right]
  let U := groupInterchange e
  have UIs : Uᴴ*U=1 ∧ U*Uᴴ=1 := orderedInterchange_unitary e iso
  let V := orderedInterchange A (B × B) (successiveCablePassage e e)
  have VIs : Vᴴ*V=1 ∧ V*Vᴴ=1 :=
    orderedInterchange_unitary _ (successiveCablePassage_unitary e e iso coiso iso coiso).1
  let T := I[G] ⊗ₖ U
  have TIso : Tᴴ*T=1 := by
    dsimp only [T]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      UIs.1,Matrix.one_mul,Matrix.one_kronecker_one]
  have TCoiso : T*Tᴴ=1 := by
    dsimp only [T]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      UIs.2,Matrix.one_mul,Matrix.one_kronecker_one]
  change (T*V)ᴴ*(T*V)=1 ∧ (T*V)*(T*V)ᴴ=1
  constructor
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,TIso,Matrix.one_mul,VIs.1]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc T,← Matrix.mul_assoc V,VIs.2,Matrix.one_mul,TCoiso]

/-- The original mixed exchange, natural for both COPYs and units,
makes the grouped raw product special dagger Frobenius. -/
theorem groupedReferenceCopy_specialFrobenius
    (f : Matrix (A × A) A ℂ) (g : Matrix (B × B) B ℂ) (e : Matrix (B × A) (A × B) ℂ)
    (u : Matrix A Unit ℂ) (v : Matrix B Unit ℂ)
    (lf : SpecialDaggerFrobeniusMatrix fᴴ u I[A]) (lg : SpecialDaggerFrobeniusMatrix gᴴ v I[B])
    (iso : eᴴ*e=1) (coiso : e*eᴴ=1)
    (left : MatrixPassNatural e (successiveCablePassage e e) f)
    (right : MatrixPassNatural eᴴ (successiveCablePassage eᴴ eᴴ) g)
    (unitL : MatrixPassNatural unitCarrierPassage e u)
    (unitR : MatrixPassNatural unitCarrierPassage eᴴ v) :
    SpecialDaggerFrobeniusMatrix (groupedReferenceCopy f g e)ᴴ (columnTensor u v) I[G] := by
  let D := groupedReferenceCopy f g e
  let U := groupInterchange e
  let S := groupedReferenceThreeLeft e
  let L := copyFirstBlock D
  let R := I[G] ⊗ₖ D
  let A₁ := copyFirstBlock f
  let A₂ := I[A] ⊗ₖ f
  let B₁ := copyFirstBlock g
  let B₂ := I[B] ⊗ₖ g
  let c := referenceCarrierWordPass e e
  have cCoiso : c*cᴴ=1 := by
    rw [show c = successiveCarrierPassage e e from referenceCarrierWordPass_eq e e]
    exact (successiveCarrierPassage_unitary e e iso coiso iso coiso).2
  have rightSlide : cᴴ * (g ⊗ₖ I[A]) = (I[A] ⊗ₖ g) * eᴴ := by
    rw [show c = successiveCarrierPassage e e from referenceCarrierWordPass_eq e e,
      successiveCarrierPassage_adjoint]
    exact right
  have localRight : c * (I[A] ⊗ₖ g) = (g ⊗ₖ I[A]) * e := by
    calc
      _ = c * ((I[A] ⊗ₖ g) * (eᴴ*e)) := by rw [iso,Matrix.mul_one]
      _ = c * ((cᴴ * (g ⊗ₖ I[A])) * e) := by rw [rightSlide,Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc c,← Matrix.mul_assoc c,cCoiso,Matrix.one_mul]
  have moveL : S*(A₁ ⊗ₖ B₁) = L*U := groupedReferenceThreeLeft_firstCopy f g e localRight
  have moveR : S*(A₂ ⊗ₖ B₂) = R*U := by
    rw [show S=groupedReferenceThreeRight e from groupedReferenceThreeLeft_eq_right e]
    exact groupedReferenceThreeRight_secondCopy f g e left
  have UInv : U*Uᴴ=1 := (orderedInterchange_unitary e iso).2
  have SInv : Sᴴ*S=1 := (groupedReferenceThree_unitary e iso coiso).1
  let T₁ := (A₁*A₁ᴴ) ⊗ₖ (B₁*B₁ᴴ)
  let T₂ := (A₂*A₂ᴴ) ⊗ₖ (B₂*B₂ᴴ)
  have rangeL : L*Lᴴ = S*T₁*Sᴴ := by
    rw [range_after_interchange S U _ _ moveL UInv,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have rangeR : R*Rᴴ = S*T₂*Sᴴ := by
    rw [range_after_interchange S U _ _ moveR UInv,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have compare (x y : Matrix ((A × (A × A)) × (B × (B × B))) ((A × (A × A)) × (B × (B × B))) ℂ) :
      (S*x*Sᴴ)*(S*y*Sᴴ) = S*(x*y)*Sᴴ := by
    calc
      _ = S * (x * ((Sᴴ * S) * y)) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [SInv,Matrix.one_mul]
  have a := individualCopy_ranges f u lf
  have b := individualCopy_ranges g v lg
  have TComm : T₁*T₂=T₂*T₁ := by
    dsimp only [T₁,T₂]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,a.1.eq,b.1.eq]
  have TTrace : (T₁*T₂).trace = I[G].trace := by
    dsimp only [T₁,T₂]
    rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,a.2,b.2,
      ← Matrix.trace_kronecker,Matrix.one_kronecker_one]
  have ⟨lUnit,rUnit⟩ := groupedReferenceCopy_unitLaws f g e u v iso coiso unitL unitR
    lf.leftUnit lf.rightUnit lg.leftUnit lg.rightUnit
  refine specialDaggerFrobeniusMatrix_of_copyRanges D _
    (groupedReferenceCopy_isometry f g e
      (by simpa only [Matrix.conjTranspose_conjTranspose] using lf.special)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using lg.special) iso)
    lUnit rUnit ?_ ?_
  · change (L*Lᴴ)*(R*Rᴴ) = (R*Rᴴ)*(L*Lᴴ)
    rw [rangeL,rangeR,compare,compare,TComm]
  · change ((L*Lᴴ)*(R*Rᴴ)).trace = I[G].trace
    rw [rangeL,rangeR,compare,Matrix.trace_mul_comm,← Matrix.mul_assoc,SInv,Matrix.one_mul,TTrace]

end SymPlGH.CopyPartition
