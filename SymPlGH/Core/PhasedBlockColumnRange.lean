module

public import SymPlGH.Core.GramComponentWeightedProjector

/-!
# Column range of a phased class expansion

Every class vector lifts through the expanded block if the
core is onto. A top Gram gauge of that form survives projection
of the original expanded block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Classical Matrix

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype J]

omit [Fintype X] in
/-- A right-class section gives a literal preimage of a lifted
class vector under the phased block. -/
theorem exists_mulVec_of_phasedClassExpansion
    (A : Matrix X Y ℂ) (K : Matrix I J ℂ) (row : X → I) (col : Y → J)
    (onto : Function.Surjective col)
    (left : X → ℂ) (right : Y → ℂ) (RightLive : ∀ y, right y ≠ 0)
    (entries : ∀ x y, A x y = left x * K (row x) (col y) * right y)
    (v : I → ℂ) (u : J → ℂ) (solves : K.mulVec u = v) :
    ∃ z : Y → ℂ, A.mulVec z = fun x => left x * v (row x) := by
  choose representative sectionEq using onto
  let rep : J ↪ Y := ⟨representative,fun _ _ eq =>
    (sectionEq _).symm.trans ((congrArg col eq).trans (sectionEq _))⟩
  let z (y : Y) := if y = rep (col y) then u (col y) / right y else 0
  have selected (j : J) : col (rep j) = j := sectionEq j
  have onImage (j : J) : z (rep j) = u j / right (rep j) := by
    simp [z,selected]
  refine ⟨z,funext fun x => ?_⟩
  change (∑ y : Y, A x y * z y) = left x * v (row x)
  have fromChosen (y : Y) (outside : y ∉ Finset.univ.map rep) : z y = 0 := by
    unfold z
    refine ite_eq_right (fun same => outside ?_)
    exact Finset.mem_map.mpr ⟨col y,Finset.mem_univ _,same.symm⟩
  calc
    _ = ∑ y ∈ Finset.univ.map rep, A x y * z y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ outside
      rw [fromChosen y outside,mul_zero]
    _ = ∑ j : J, left x * (K (row x) j * u j) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      rw [entries,selected,onImage]
      calc
        _ = left x * K (row x) j * ((u j / right (rep j)) * right (rep j)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (RightLive _),mul_assoc]
    _ = _ := by rw [← Finset.mul_sum, ← solves]; rfl

namespace GramComponentRowSumChart

variable {H : Matrix X X ℂ} {S : Type} (C : GramComponentRowSumChart H S)

/-- Proportional matrix rows give the same factor on the top gauge. -/
theorem gauge_eq_of_proportionalRows {x y : X} (a : ℂ)
    (rows : ∀ z, H x z = a * H y z) : C.gauge x = a * C.gauge y := by
  have relation : H.mulVec C.gauge x = a * H.mulVec C.gauge y := by
    simp only [Matrix.mulVec, dotProduct, rows, mul_assoc, Finset.mul_sum]
  rw [C.gauge_atCap] at relation
  change (C.cap : ℂ) * C.gauge x = a * ((C.cap : ℂ) * C.gauge y) at relation
  rw [mul_left_comm] at relation
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr C.positiveCap.ne') relation

/-- A top gauge in the column range survives the multiplication
of the projector by the original interaction. -/
theorem weightedTopProjection_mul_ne_zero [Nonempty X]
    (A : Matrix X Y ℂ) (u : Y → ℂ) (read : A.mulVec u = C.gauge) :
    C.weightedTopProjection * A ≠ 0 := by
  intro zero
  have atGauge : (C.weightedTopProjection * A).mulVec u = C.gauge := by
    rw [← Matrix.mulVec_mulVec, read]
    exact C.weightedTopProjection_eq_self_of_atCap _ C.gauge_atCap
  rw [zero, Matrix.zero_mulVec] at atGauge
  exact C.gaugeLive _ (congrFun atGauge.symm (Classical.choice inferInstance))

end GramComponentRowSumChart

end SymPlGH.Core
