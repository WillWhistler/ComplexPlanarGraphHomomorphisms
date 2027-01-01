module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedGauge

/-!
# Gauge and character read of one mixed-factor cube face

The chosen odd character is repeated uniformly on the unused
left coordinates. The sum of the four incident powers kills the
left gauge at that face and retains the exact right-corner powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace evenCorner)
open scoped Classical BigOperators

private theorem faceCopies_sum (period : ℕ) (mark : Axis → ℕ) (bounds : ∀ a, mark a ≤ period) (v : Face) :
    (∑ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
      DerivativeCube.copiesAt period mark e.1 e.2) = 2*period := by
  have degree : (DerivativeCube.plane period mark).val.leftDegree v =
      ∑ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
        DerivativeCube.copiesAt period mark e.1 e.2 := by
    refine (StarCube.frameCode.leftDegree_replicateEdgeOccurrences (DerivativeCube.copies period mark) v).trans ?_
    rw [Finset.sum_filter,Finset.sum_filter,← StarCube.edgeNumber.sum_comp]
    simp only [StarCube.frameCode_get,DerivativeCube.copies,Equiv.symm_apply_apply,Fin.val_inj]
  exact degree.symm.trans (DerivativeCube.face_degree period mark v bounds)

/-- The four literal arm characters multiply to the character of
one signed face defect, evaluated at a single unit exponent. -/
theorem product_faceCharacters {A : Type*} [AddCommGroup A] (character : AddChar A ℂ)
    (unit : Axis → ℕ) (state : Corner → A) (v : Face) :
    (∏ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
      character (if evenCorner e.1 then unit e.2 • state e.1 else -(unit e.2 • state e.1))) =
      character (unit (orderedFaceArms v 0).2 • faceDefect v state) := by
  rw [← orderedFaceArms_image v,Finset.prod_image (orderedFaceArms_injective v).injOn,Fin.prod_univ_four]
  simp only [orderedFaceArms_parity,orderedFaceArms_axis,
    show decide ((0 : Fin 4) < 2) = true by decide,show decide ((1 : Fin 4) < 2) = true by decide,
    show decide ((2 : Fin 4) < 2) = false by decide,show decide ((3 : Fin 4) < 2) = false by decide,
    ite_true,Bool.false_eq_true,ite_false,← AddChar.map_add_eq_mul]
  congr 1
  simp only [faceDefect,nsmul_add,nsmul_sub]
  abel_nf

/-- The exact old-face read on a complete prime factor with any
finite unused left coordinates. No coprimality with their dimension
is needed. The remaining right gauge is the literal physical one. -/
theorem faceTable_map_eq_mixedCharacterIndicator {A L : Type*} [AddCommGroup A] [Fintype A] [Fintype L]
    {l r : ℕ} (P : Presentation l r) (embed : P.field.K →+* ℂ)
    (period : ℕ) (mark unit : Axis → ℕ) (bounds : ∀ a, mark a ≤ period)
    (left : Fin l ≃ AddChar A ℂ × L) (right : Fin r → A) (aGauge : Fin l → ℂ) (bGauge : Fin r → ℂ)
    (leftRoot : ∀ i, aGauge i ^ period = 1) (coprime : ∀ a, (Nat.card A).Coprime (unit a))
    (read : ∀ i j c a, embed (P.block i j ^ DerivativeCube.copiesAt period mark c a) =
      aGauge i ^ DerivativeCube.copiesAt period mark c a *
      bGauge j ^ DerivativeCube.copiesAt period mark c a *
      (left i).1 (if evenCorner c then unit a • right j else -(unit a • right j)))
    (v : Face) (y : Corner → Fin r) :
    embed (DerivativeCube.faceTable P period mark v y) =
      faceGaugeGain period mark bGauge v y *
        (if faceDefect v (right ∘ y) = 0 then (Fintype.card L : ℂ) * (Fintype.card A : ℂ) else 0) := by
  let u := unit (orderedFaceArms v 0).2
  let z := u • faceDefect v (right ∘ y)
  let g := faceGaugeGain period mark bGauge v y
  have each (i : Fin l) :
      (∏ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
        embed (P.block i (y e.1) ^ DerivativeCube.copiesAt period mark e.1 e.2)) = g * (left i).1 z := by
    simp only [read,Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum,faceCopies_sum period mark bounds v,Nat.mul_comm 2 period,
      pow_mul,leftRoot,one_pow,one_mul]
    change g * _ = _
    exact congrArg (g * ·) (product_faceCharacters (left i).1 unit (right ∘ y) v)
  have reads : embed (DerivativeCube.faceTable P period mark v y) = g * ∑ i : Fin l, (left i).1 z := by
    unfold DerivativeCube.faceTable
    simp only [map_sum,map_prod,each,Finset.mul_sum]
  rw [reads]
  have charSum : (∑ i : Fin l, (left i).1 z) = (Fintype.card L : ℂ) * ∑ χ : AddChar A ℂ, χ z := by
    rw [left.sum_comp (fun c : AddChar A ℂ × L => c.1 z),Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [charSum,AddChar.sum_apply_eq_ite]
  have injective := (coprime (orderedFaceArms v 0).2).nsmul_right_bijective (G := A) |>.injective
  have iffZero : z = 0 ↔ faceDefect v (right ∘ y) = 0 := injective.eq_iff' (nsmul_zero u)
  rw [iffZero]
  change g * (_ * (if faceDefect v (right ∘ y) = 0 then _ else 0)) = g * _
  split_ifs <;> simp only [mul_zero]

end SymPlGH.TwoSorted.DerivativeCube.Tied
