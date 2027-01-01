module

public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction

/-!
# Contract a replacement against the same original exterior pieces
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}
  {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype V]
  {XPort : X → Type} {YPort : Y → Type}
  (before : NativeSeamGraph P XPort W) (after : NativeSeamGraph P YPort V)
  (insideBefore : Set W) (insideAfter : Set V) (oldRegion : Finset X) (newRegion : Finset Y)

local notation "K" => P.field.K
local notation "B" => before.CutExterior insideBefore
local notation "A" => after.CutExterior insideAfter
local notation "Old" => before.cutColourChart insideBefore
local notation "New" => after.cutColourChart insideAfter

/-- The product of the retained pieces, holding the exact exterior
colours fixed. -/
def cutExteriorWeight (base : before.CutInterior insideBefore) (a : B) : K :=
  ∏ c ∈ Finset.univ \ oldRegion, entranceLocalTensor before ((Old).symm (a,base)) c

/-- The local equality only needs to hold on the support of the
unchanged exterior. A zero exterior weight kills both terms. -/
theorem tensorContraction_replace_atExterior_onSupport
    (oldBase : before.CutInterior insideBefore) (newBase : after.CutInterior insideAfter)
    (exterior : B ≃ A) (retained : {p : X // p ∉ oldRegion} ≃ {p : Y // p ∉ newRegion})
    (oldClosed : ∀ c ∉ oldRegion, ∀ p, before.seam c p ∉ insideBefore)
    (newClosed : ∀ c ∉ newRegion, ∀ p, after.seam c p ∉ insideAfter)
    (stable : ∀ (a : B) (c : {p : X // p ∉ oldRegion}),
      entranceLocalTensor before ((Old).symm (a,oldBase)) c.val =
        entranceLocalTensor after ((New).symm (exterior a,newBase)) (retained c).val)
    (factor : K)
    (atRegion : ∀ a : B, before.cutExteriorWeight insideBefore oldRegion oldBase a ≠ 0 →
      before.cutInsideTensor insideBefore oldRegion a =
      factor * after.cutInsideTensor insideAfter newRegion (exterior a)) :
    before.tensorContraction = factor * after.tensorContraction := by
  rw [before.tensorContraction_atCut insideBefore oldRegion oldClosed oldBase,
    after.tensorContraction_atCut insideAfter newRegion newClosed newBase]
  unfold cutTensorContraction
  rw [← exterior.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let old_read := fun c => entranceLocalTensor before ((Old).symm (a,oldBase)) c
  let newRead := fun c => entranceLocalTensor after ((New).symm (exterior a,newBase)) c
  have sameProduct : (∏ c ∈ Finset.univ \ oldRegion, old_read c) = ∏ c ∈ Finset.univ \ newRegion, newRead c := by
    rw [Finset.prod_subtype (p := fun c : X => c ∉ oldRegion) (Finset.univ \ oldRegion)
      (fun c => by simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]) old_read,
      Finset.prod_subtype (p := fun c : Y => c ∉ newRegion) (Finset.univ \ newRegion)
        (fun c => by simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]) newRead]
    rw [← retained.prod_comp (fun c => newRead c.val)]
    exact Finset.prod_congr rfl (fun c _ => stable a c)
  change (∏ c ∈ Finset.univ \ oldRegion, old_read c) * before.cutInsideTensor insideBefore oldRegion a =
    factor * ((∏ c ∈ Finset.univ \ newRegion, newRead c) * after.cutInsideTensor insideAfter newRegion (exterior a))
  by_cases active : before.cutExteriorWeight insideBefore oldRegion oldBase a = 0
  · change (∏ c ∈ Finset.univ \ oldRegion, old_read c) = 0 at active
    rw [← sameProduct,active]
    simp only [zero_mul,mul_zero]
  · rw [sameProduct,atRegion a active]
    ac_rfl

end SymPlGH.TwoSorted.NativeSeamGraph
