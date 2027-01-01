module

public import SymPlGH.Core.Native.NativePacketTraceClose

/-!
# Naturality of a cap at the two ends of an ordered packet
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open CopyPartition OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {H X Y Z U : Type} [Fintype H] [DecidableEq H]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]

local notation "I[" X "]" => (1 : Matrix X X ℂ)

omit [Fintype U] [DecidableEq U] [DecidableEq H] in
private theorem reassociation_intertwines
    (X₀ : Matrix (X × H) (H × X) ℂ) (Y₀ : Matrix (Y × H) (H × Y) ℂ)
    (Z₀ : Matrix (Z × H) (H × Z) ℂ) (a b : H) :
    passageBlock (successiveCarrierPassage X₀ (successiveCarrierPassage Y₀ Z₀)) a b *
      ofEquiv (Equiv.prodAssoc X Y Z) = ofEquiv (Equiv.prodAssoc X Y Z) *
        passageBlock (successiveCarrierPassage (successiveCarrierPassage X₀ Y₀) Z₀) a b := by
  rw [mul_ofEquiv,ofEquiv_mul]
  ext ⟨x,y,z⟩ ⟨⟨i,j⟩,k⟩
  simp only [passageBlock_successiveCarrierPassage, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id_eq,
    Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm

omit [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] in
private theorem rightUnit_intertwines (X₀ : Matrix (X × H) (H × X) ℂ) (a b : H) :
    passageBlock X₀ a b * ofEquiv (Equiv.prodUnique X Unit) = ofEquiv (Equiv.prodUnique X Unit) *
      passageBlock (successiveCarrierPassage X₀ (unitCarrierPassage (H := H))ᴴ) a b := by
  rw [mul_ofEquiv,ofEquiv_mul]
  ext i ⟨j,⟨⟩⟩
  change passageBlock X₀ a b i j = passageBlock (successiveCarrierPassage X₀ (unitCarrierPassage (H := H))ᴴ)
    a b (i,()) (j,())
  rw [passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  have unit (t : H) : passageBlock (unitCarrierPassage (H := H))ᴴ a t () () = if a = t then 1 else 0 := by
    change star (I[H] t a) = _
    by_cases same : a = t
    · subst t
      simp
    · simp [same,Ne.symm same]
  simp only [unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq U] in
/-- A second reader natural for a shore remains natural after
closing its adjacent trace cap in the original order. -/
theorem closePairedEndMatrix_natural
    (X₀ : Matrix (X × H) (H × X) ℂ) (Y₀ : Matrix (Y × H) (H × Y) ℂ)
    (Z₀ : Matrix (Z × H) (H × Z) ℂ) (U₀ : Matrix (U × H) (H × U) ℂ)
    (J : Matrix (X × Y) U ℂ) (cap : Matrix Unit (Y × Z) ℂ)
    (reader : successiveCarrierPassage X₀ Y₀ * (I[H] ⊗ₖ J) = (J ⊗ₖ I[H]) * U₀)
    (evaluation : (unitCarrierPassage (H := H))ᴴ * (I[H] ⊗ₖ cap) =
      (cap ⊗ₖ I[H]) * successiveCarrierPassage Y₀ Z₀) :
    X₀ * (I[H] ⊗ₖ closePairedEndMatrix J cap) =
      (closePairedEndMatrix J cap ⊗ₖ I[H]) * successiveCarrierPassage U₀ Z₀ := by
  let E := ofEquiv (Equiv.prodAssoc X Y Z)
  let T := ofEquiv (Equiv.prodUnique X Unit)
  let f := J ⊗ₖ I[Z]
  let g := I[X] ⊗ₖ cap
  have assembly : closePairedEndMatrix J cap = T * g * E * f := by
    unfold closePairedEndMatrix
    rw [← ofEquiv_mul, ← ofEquiv_mul]
    simp only [T,E,f,g,Matrix.mul_assoc]
  rw [matrixCarrierNaturality_iff_block] at reader evaluation ⊢
  intro a b
  have first := successiveCarrierPassage_hostChart_slide (successiveCarrierPassage X₀ Y₀) Z₀ U₀ Z₀
    J I[Z] reader (fun _ _ => by rw [Matrix.mul_one,Matrix.one_mul]) a b
  have capped := successiveCarrierPassage_hostChart_slide X₀ (unitCarrierPassage (H := H))ᴴ
    X₀ (successiveCarrierPassage Y₀ Z₀) I[X] cap (fun _ _ => by rw [Matrix.mul_one,Matrix.one_mul]) evaluation a b
  have assoc := reassociation_intertwines X₀ Y₀ Z₀ a b
  have unit := rightUnit_intertwines X₀ a b
  rw [assembly]
  calc
    _ = ((passageBlock X₀ a b * T) * g) * E * f := by simp only [Matrix.mul_assoc]
    _ = T * (passageBlock (successiveCarrierPassage X₀ (unitCarrierPassage (H := H))ᴴ) a b * g) * E * f := by
      rw [show passageBlock X₀ a b * T = _ from unit]
      simp only [Matrix.mul_assoc]
      rfl
    _ = T * g * (passageBlock (successiveCarrierPassage X₀ (successiveCarrierPassage Y₀ Z₀)) a b * E) * f := by
      rw [show passageBlock (successiveCarrierPassage X₀ (unitCarrierPassage (H := H))ᴴ) a b * g = _ from capped]
      simp only [Matrix.mul_assoc]
      rfl
    _ = T * g * E * (passageBlock (successiveCarrierPassage (successiveCarrierPassage X₀ Y₀) Z₀) a b * f) := by
      rw [show passageBlock (successiveCarrierPassage X₀ (successiveCarrierPassage Y₀ Z₀)) a b * E = _ from assoc]
      simp only [Matrix.mul_assoc]
      rfl
    _ = _ := by
      rw [show passageBlock (successiveCarrierPassage (successiveCarrierPassage X₀ Y₀) Z₀) a b * f = _ from first]
      simp only [Matrix.mul_assoc]
      rfl

omit [Fintype H] [DecidableEq H] [DecidableEq Y] [Fintype U] [DecidableEq U] in
/-- Close the first consecutive pair of outputs with the
first input attached to the other end of the given cap. -/
def closePairedStartMatrix (J : Matrix (Y × Z) U ℂ) (cap : Matrix Unit (X × Y) ℂ) : Matrix Z (X × U) ℂ :=
  ((cap ⊗ₖ I[Z]) * ((I[X] ⊗ₖ J).submatrix (Equiv.prodAssoc X Y Z) id)).submatrix
    (Equiv.uniqueProd Z Unit).symm id

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] in
private theorem leftUnit_intertwines (Z₀ : Matrix (Z × H) (H × Z) ℂ) (a b : H) :
    passageBlock Z₀ a b * ofEquiv (Equiv.uniqueProd Z Unit) = ofEquiv (Equiv.uniqueProd Z Unit) *
      passageBlock (successiveCarrierPassage (unitCarrierPassage (H := H))ᴴ Z₀) a b := by
  rw [mul_ofEquiv,ofEquiv_mul]
  ext i ⟨⟨⟩,j⟩
  change passageBlock Z₀ a b i j = passageBlock (successiveCarrierPassage (unitCarrierPassage (H := H))ᴴ Z₀)
    a b ((),i) ((),j)
  rw [passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply,Matrix.kronecker_apply]
  have unit (t : H) : passageBlock (unitCarrierPassage (H := H))ᴴ t b () () = if t = b then 1 else 0 := by
    change star (I[H] b t) = _
    by_cases same : t = b
    · subst t
      simp
    · simp [same,Ne.symm same]
  simp only [unit,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [DecidableEq U] in
/-- The opposite passage square survives closing the same
typed cap on the first adjacent pair. -/
theorem closePairedStartMatrix_natural
    (X₀ : Matrix (X × H) (H × X) ℂ) (Y₀ : Matrix (Y × H) (H × Y) ℂ)
    (Z₀ : Matrix (Z × H) (H × Z) ℂ) (U₀ : Matrix (U × H) (H × U) ℂ)
    (J : Matrix (Y × Z) U ℂ) (cap : Matrix Unit (X × Y) ℂ)
    (reader : successiveCarrierPassage Y₀ Z₀ * (I[H] ⊗ₖ J) = (J ⊗ₖ I[H]) * U₀)
    (evaluation : (unitCarrierPassage (H := H))ᴴ * (I[H] ⊗ₖ cap) =
      (cap ⊗ₖ I[H]) * successiveCarrierPassage X₀ Y₀) :
    Z₀ * (I[H] ⊗ₖ closePairedStartMatrix J cap) =
      (closePairedStartMatrix J cap ⊗ₖ I[H]) * successiveCarrierPassage X₀ U₀ := by
  let e := Equiv.prodAssoc X Y Z
  let E := ofEquiv e.symm
  let T := ofEquiv (Equiv.uniqueProd Z Unit)
  let f := I[X] ⊗ₖ J
  let g := cap ⊗ₖ I[Z]
  have assembly : closePairedStartMatrix J cap = T * g * E * f := by
    change (g * f.submatrix e.symm.symm id).submatrix (Equiv.uniqueProd Z Unit).symm id = _
    rw [← ofEquiv_mul,← ofEquiv_mul]
    simp only [T,E,e,f,g,Matrix.mul_assoc]
  rw [matrixCarrierNaturality_iff_block] at reader evaluation ⊢
  intro a b
  have first := successiveCarrierPassage_hostChart_slide X₀ (successiveCarrierPassage Y₀ Z₀) X₀ U₀
    I[X] J (fun _ _ => by rw [Matrix.mul_one,Matrix.one_mul]) reader a b
  have capped := successiveCarrierPassage_hostChart_slide (unitCarrierPassage (H := H))ᴴ Z₀
    (successiveCarrierPassage X₀ Y₀) Z₀ cap I[Z] evaluation (fun _ _ => by rw [Matrix.mul_one,Matrix.one_mul]) a b
  have assoc : passageBlock (successiveCarrierPassage (successiveCarrierPassage X₀ Y₀) Z₀) a b * E =
      E * passageBlock (successiveCarrierPassage X₀ (successiveCarrierPassage Y₀ Z₀)) a b := by
    have forward := reassociation_intertwines X₀ Y₀ Z₀ a b
    rw [mul_ofEquiv,ofEquiv_mul] at forward
    simp only [E,mul_ofEquiv,ofEquiv_mul]
    ext i j
    simpa only [e,Matrix.submatrix_apply,id_eq,Equiv.symm_symm,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
      using (congrFun (congrFun forward (e i)) (e.symm j)).symm
  have unit := leftUnit_intertwines Z₀ a b
  rw [assembly]
  calc
    _ = ((passageBlock Z₀ a b * T) * g) * E * f := by simp only [Matrix.mul_assoc]
    _ = T * (passageBlock (successiveCarrierPassage (unitCarrierPassage (H := H))ᴴ Z₀) a b * g) * E * f := by
      rw [show passageBlock Z₀ a b * T = _ from unit]
      simp only [Matrix.mul_assoc]
      rfl
    _ = T * g * (passageBlock (successiveCarrierPassage (successiveCarrierPassage X₀ Y₀) Z₀) a b * E) * f := by
      rw [show passageBlock (successiveCarrierPassage (unitCarrierPassage (H := H))ᴴ Z₀) a b * g = _ from capped]
      simp only [Matrix.mul_assoc]
      rfl
    _ = T * g * E * (passageBlock (successiveCarrierPassage X₀ (successiveCarrierPassage Y₀ Z₀)) a b * f) := by
      rw [assoc]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show passageBlock (successiveCarrierPassage X₀ (successiveCarrierPassage Y₀ Z₀)) a b * f = _ from first]
      simp only [Matrix.mul_assoc]
      rfl

end SymPlGH.NativeOwner
