module

public import SymPlGH.Problem.AttachedLocalBlockFrame
public import SymPlGH.Problem.ChargedSectionPairingRatios
public import SymPlGH.Problem.WeightedHadamardKernel

/-!
# An odd-field block in the original section field

The selected two-path is a strip with its original two ordered
ports. A normalized complex block chart determines exact field
entries and terminal phase factors by reading that same strip at
phase-one representatives.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r}

/-- The charged path itself realizes the weighted two-path with
its original normalized word and common scale. -/
theorem chargedMarkedPath_weightedKernel_read (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ)
    (period : ℕ) (wide : 2 ≤ period)
    (edges : ∀ i j, embed (P.block i j) ^ period = 1)
    (word : List (Fin P.rightFields.length))
    (grade : (word.map R.right_grade).sum ≡ 1 + (period-1) [MOD R.rightOrder])
    (w : Fin r → ℂ) (scale : ℂ)
    (read : ∀ j, embed (gradedProductTable P.rightFields word j) = scale * w j)
    (i j : Fin l) :
    embed ((chargedMarkedPath R 1 (period-1) word grade).tensor ![.inl i,.inl j]) =
      scale * (∑ b, w b * (embed (P.block i b) * star (embed (P.block j b)))) := by
  have periodPos : 0 < period := by omega
  have complement : 1 + (period-1) = period := by omega
  rw [chargedMarkedPath_tensor,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,map_mul,map_pow,map_pow,read,
    power_eq_star_power_of_complement periodPos (edges j b) complement,pow_one,pow_one]
  ring


/-- Relabel only the local colours of a finite anchored frame. The
source graph, ports, orientation and degree certificates are shared. -/
theorem finite_anchoredLocalBlockRays_relabel {X Y K : Type} [Fintype X] [Fintype Y] [Field K]
    (colour : X ≃ Y) (A : X → X → K) (degree : ℕ) {n : ℕ} (word : Fin n → Bool)
    (finite : (projectiveRay K '' anchoredLocalBlockTensors A degree word).Finite) :
    (projectiveRay K '' anchoredLocalBlockTensors
      (fun x y => A (colour.symm x) (colour.symm y)) degree word).Finite := by
  let read : ((Fin n → X) → K) →ₗ[K] ((Fin n → Y) → K) := {
    toFun f pins := f (colour.symm ∘ pins)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply (finite_projectiveRay_image K read _ finite).subset
  rintro _ ⟨_,⟨V,E,_,_,G,draw,side,order,src,dst,inner,reaches,rfl⟩,rfl⟩
  let f (pins : Fin n → X) := weightedPinnedGraphValue G A (fun _ _ => 1) Sum.inl pins
  refine ⟨read f,⟨f,⟨V,E,inferInstance,inferInstance,G,draw,side,order,src,dst,inner,reaches,rfl⟩,rfl⟩,?_⟩
  congr 1
  funext pins
  change weightedPinnedGraphValue G A (fun _ _ => 1) Sum.inl (colour.symm ∘ pins) =
    weightedPinnedGraphValue G (fun x y => A (colour.symm x) (colour.symm y)) (fun _ _ => 1) Sum.inl pins
  simp only [weightedPinnedGraphValue_inl,Finset.prod_const_one,one_mul]
  let rename := (Equiv.refl V).arrowCongr colour
  apply Fintype.sum_equiv rename
  intro f
  have cell (v : Fin n ⊕ V) :
      Sum.elim (colour.symm ∘ pins) f v = colour.symm (Sum.elim pins (rename f) v) := by
    cases v with
    | inl i => rfl
    | inr i =>
        change f i = colour.symm (colour (f i))
        rw [colour.symm_apply_apply]
  apply Finset.prod_congr rfl
  intro e _
  rw [cell,cell]

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P}
    (G : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    {C L B : Type} [Fintype C] [Fintype B]

set_option Elab.async false in
/-- Recover an exact normalized local block and the phase changes
from the actual charged strip. The finite frame is transported at
its original phase-one ports, with the same class widths. -/
theorem exists_finite_anchoredLocalBlockRays_of_complexStrip
    (bare : G.UnmarkedTerminals) (embed : P.field.K →+* ℂ)
    (M : Matrix C C ℂ) (anchor : C) (diagonal : ∀ a, M a a = 1)
    (classOf : Fin l → C) (rep : C → Fin l) (fixed : Function.RightInverse rep classOf)
    (phase : Fin l → ℂ) (phaseOne : ∀ x, phase (rep x) = 1)
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (actual : ∀ i j, embed (G.tensor ![.inl i,.inl j]) =
      scale * (phase i * M (classOf i) (classOf j) * (phase j)⁻¹))
    (period : ℕ) (phaseRoots : ∀ j, phase j ^ period = 1)
    (width : ℕ) (widthLive : (width : P.field.K) ≠ 0)
    (sizes : ∀ x : C, Nat.card {i // classOf i = x} = width)
    (block : C → L) (chosen : L) (separate : ∀ i j, block i ≠ block j → M i j = 0)
    (identify : {x : C // block x = chosen} ≃ B)
    (degree : ℕ) (grade : R.leftOrder ∣ degree) (phasePeriod : period ∣ degree) :
    ∃ A : Matrix B B P.field.K,
      (∀ i j, embed (A i j) = M (identify.symm i).val (identify.symm j).val) ∧
      ∀ {n : ℕ} (word : Fin n → Bool), (rays R (fun _ : Fin n => false)).Finite →
        (projectiveRay P.field.K '' anchoredLocalBlockTensors A degree word).Finite := by
  let tensorRead (i j : Fin l) := G.tensor ![.inl i,.inl j]
  let divisor := tensorRead (rep anchor) (rep anchor)
  have fixedAt (i : C) : classOf (rep i) = i := fixed i
  have scaleRead : embed divisor = scale := by
    have h := actual (rep anchor) (rep anchor)
    rw [phaseOne,fixedAt,diagonal] at h
    simpa using h
  have nonzero : divisor ≠ 0 := (map_ne_zero embed).mp (scaleRead ▸ scaleLive)
  let A : Matrix C C P.field.K := fun i j => tensorRead (rep i) (rep j) / divisor
  let u (i : Fin l) := tensorRead i (rep (classOf i)) / divisor
  have readMatrix (i j : C) : embed (A i j) = M i j := by
    change embed (G.tensor ![.inl (rep i),.inl (rep j)] / divisor) = _
    rw [map_div₀,actual,scaleRead]
    simp [phaseOne,fixedAt,scaleLive]
  have readPhase (i : Fin l) : embed (u i) = phase i := by
    change embed (G.tensor ![.inl i,.inl (rep (classOf i))] / divisor) = _
    rw [map_div₀,actual,scaleRead]
    simp [phaseOne,fixedAt,diagonal,scaleLive]
  have fieldRead (i j : Fin l) :
      G.tensor ![.inl i,.inl j] =
        divisor * (u i * A (classOf i) (classOf j) * (u j)⁻¹) := by
    apply embed.injective
    simp only [map_mul,map_inv₀,scaleRead,readPhase,readMatrix]
    exact actual i j
  have phaseOrder (i : Fin l) : u i ^ period = 1 := by
    apply embed.injective
    rw [map_pow,readPhase,phaseRoots,map_one]
  have representative (i : C) : u (rep i) = 1 := by
    apply embed.injective
    rw [readPhase,phaseOne,map_one]
  have support (i j : C) (different : block i ≠ block j) : A i j = 0 := by
    apply embed.injective
    rw [readMatrix,separate i j different,map_zero]
  refine ⟨fun i j => A (identify.symm i).val (identify.symm j).val,
    fun i j => readMatrix (identify.symm i).val (identify.symm j).val,?_⟩
  intro n word finite
  have cardSizes (x : C) : Fintype.card {i // classOf i = x} = width := by
    rw [← Nat.card_eq_fintype_card]
    exact sizes x
  have frame := G.finite_anchoredLocalBlockRays_of_insertedStrip bare finite A degree period grade
    phasePeriod classOf u divisor nonzero phaseOrder fieldRead width widthLive cardSizes block chosen support
    (fun x => rep x.val) (fun x => fixed x.val) (fun x => representative x.val) word
  let sourceSize := Subtype.fintype (fun x : C => block x = chosen)
  exact @finite_anchoredLocalBlockRays_relabel _ _ _ sourceSize _ _ identify
    (fun i j => A i.val j.val) degree n word frame

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
