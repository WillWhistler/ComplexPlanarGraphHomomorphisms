module

public import SymPlGH.Problem.Dressed.DressedGramModulusCaps
public import SymPlGH.Problem.Dressed.DressedGramMomentLaw
public import SymPlGH.Problem.UniformDressedGridMoments

/-!
# Component moments in a supplied strict grid chart

Choose algebraic torsion phases on each actual dressed Gram
component. Its character law also holds in the supplied unit gauge,
since all moments of a fixed degree change by the same scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor tensor_pos)
open SymPlGH.Core (GramComponentPhaseChart)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase qbarComplexPhase_embed)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d e : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

private def gridCoordinatesOnComponent {X A : Type} {width : ℕ}
    (coord : X ≃ A × (Fin width × Cube e)) (a : A) :
    {x : X // (coord x).1 = a} ≃ Fin width × Cube e where
  toFun x := (coord x.val).2
  invFun iz := ⟨coord.symm (a,iz), congrArg Prod.fst (coord.apply_symm_apply (a,iz))⟩
  left_inv x := by
    apply Subtype.ext
    apply coord.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv iz := congrArg Prod.snd (coord.apply_symm_apply (a,iz))

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise character law holds for the unit gauge of
any strict physical grid chart of the actual dressed Gram. -/
theorem dressedGridComponentMoment_character
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (side : Bool) {A : Type} [Fintype A] {width : ℕ}
    (coord : Dom (crossCapRoot side) ≃ A × (Fin width × Cube e))
    (widthPositive : 0 < width)
    (ω : Dom (crossCapRoot side) → ℂ) (unitPhase : ∀ x, ω x * star (ω x) = 1)
    (phase : ∀ x y, qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y)) =
      if (coord x).1 = (coord y).1 then ω x * star (ω y) else 0)
    (diagonal : ℝ) (diagonalPositive : 0 < diagonal)
    (ρ : Fin e → ℝ) (strict : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (modulus : ∀ (x y : Dom (crossCapRoot side)),
      ‖qbarComplexEmbedding (D.dressedGramOn N side x y)‖ =
        if (coord x).1 = (coord y).1 then diagonal * tensor ρ (coord x).2.2 (coord y).2.2 else 0)
    (n : ℕ) (a : A) : ∃ h : Cube e, ∀ s,
      gridComponentMoment coord ω n a s = gridComponentMoment coord ω n a (fun _ => false) *
        (character h s : ℂ) := by
  let H := (D.dressedGramOn N side).map qbarComplexEmbedding
  have support (x y : Dom (crossCapRoot side)) : H x y ≠ 0 ↔ (coord x).1 = (coord y).1 := by
    change qbarComplexEmbedding (D.dressedGramOn N side x y) ≠ 0 ↔ _
    rw [← norm_pos_iff,modulus]
    split_ifs with same
    · exact ⟨fun _ => same,fun _ => mul_pos diagonalPositive (tensor_pos (fun i => (strict i).1) _ _)⟩
    · simp [same]
  have phased (x y : Dom (crossCapRoot side)) : H x y = ω x * (‖H x y‖ : ℂ) * star (ω y) := by
    by_cases same : (coord x).1 = (coord y).1
    · have live := (support x y).mpr same
      have readPhase := phase x y
      rw [ite_eq_left same,qbarComplexPhase_embed] at readPhase
      change H x y / (‖H x y‖ : ℂ) = _ at readPhase
      calc
        H x y = (H x y / (‖H x y‖ : ℂ)) * (‖H x y‖ : ℂ) :=
          (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr live))).symm
        _ = _ := by rw [readPhase]; ring
    · have zero := not_ne_iff.mp (mt (support x y).mp same)
      simp [zero]
  obtain ⟨cap,capPositive,rowCap⟩ := D.dressedGramOn_modulusCaps_constant
    reduced zeroFree notHard N relations side
  let C : GramComponentPhaseChart H A :=
    { component := fun x => (coord x).1
      onto := fun b => ⟨coord.symm (b,⟨0,widthPositive⟩,fun _ => false), by simp only [Equiv.apply_symm_apply]⟩
      phase := ω
      unitPhase := unitPhase
      phased := phased
      support := support
      cap := cap
      positiveCap := capPositive
      rowCap := rowCap }
  let I := {x // C.component x = a}
  let z : Cube e := fun _ => false
  let anchor : Fin width := ⟨0,widthPositive⟩
  let : Nonempty (Fin width) := ⟨anchor⟩
  let numbering : I ≃ Fin width × Cube e := gridCoordinatesOnComponent coord a
  have modOn (x y : I) : ‖qbarComplexEmbedding (D.dressedGramOn N side x.val y.val)‖ =
      diagonal * tensor ρ (numbering x).2 (numbering y).2 := by
    rw [modulus,ite_eq_left (x.property.trans y.property.symm)]
    rfl
  obtain ⟨γ,_,ratio,moments⟩ := D.exists_dressedGramComponent_momentLaw
    N side a relations reduced zeroFree notHard C numbering diagonal diagonalPositive ρ strict modOn
  let o := numbering.symm (anchor,z)
  let scalar := ω o.val / qbarComplexEmbedding (γ o : Qbar)
  have rescale (x : I) : ω x.val = scalar * qbarComplexEmbedding (γ x : Qbar) := by
    have readPhase := phase x.val o.val
    rw [ite_eq_left (x.property.trans o.property.symm),ratio x o,Units.val_div_eq_div_val,map_div₀] at readPhase
    calc
      ω x.val = (ω x.val * star (ω o.val)) * ω o.val := by
        rw [mul_assoc,mul_comm (star (ω o.val)) (ω o.val),unitPhase,mul_one]
      _ = _ := by rw [← readPhase]; unfold scalar; ring
  have moment (s : Cube e) : gridComponentMoment coord ω n a s = scalar ^ n *
      qbarComplexEmbedding (gramCubeMoment numbering (fun x => (γ x : Qbar)) n s) := by
    simp only [gridComponentMoment,gramCubeMoment,map_sum,map_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [← mul_pow,← rescale]
      rfl)
  obtain ⟨h,law⟩ := moments n
  refine ⟨h,fun s => ?_⟩
  rw [moment s,law s,moment z,mul_assoc]

/-- In the common strict physical grid chart, every degree has one
sign character for all dressed Gram components. -/
theorem exists_uniformDressedGridMoments_of_strictChart
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N C : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (gridRelations : D.RespectsActualCrossRelations C)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (left : Dom 0 → Cube e) (right : Dom 1 → Cube e)
    (leftOnto : Function.Surjective left) (rightOnto : Function.Surjective right)
    (κ : Fin e → ℂ) (regular : ∀ j, κ j ^ 2 ≠ 1) (scale : ℂ) (live : scale ≠ 0)
    (gridRead : ∀ x y, qbarComplexEmbedding (C (x,y) : Qbar) =
      scale * cubeCoordinateProduct κ (left x) (right y))
    (side : Bool) {A : Type} [Fintype A] [Nonempty A] {width : ℕ}
    (coord : Dom (crossCapRoot side) ≃ A × (Fin width × Cube e))
    (widthPositive : 0 < width) (readSite : ∀ x, (coord x).2.2 = gridShoreSite left right side x)
    (twinSites : ∀ x y, D.NativeTwins (crossCapRoot side) x y ↔
      (coord x).1 = (coord y).1 ∧ (coord x).2.2 = (coord y).2.2)
    (ω : Dom (crossCapRoot side) → ℂ) (unitPhase : ∀ x, ω x * star (ω x) = 1)
    (phase : ∀ x y, qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y)) =
      if (coord x).1 = (coord y).1 then ω x * star (ω y) else 0)
    (diagonal : ℝ) (diagonalPositive : 0 < diagonal)
    (ρ : Fin e → ℝ) (strict : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (modulus : ∀ (x y : Dom (crossCapRoot side)),
      ‖qbarComplexEmbedding (D.dressedGramOn N side x y)‖ =
        if (coord x).1 = (coord y).1 then diagonal * tensor ρ (coord x).2.2 (coord y).2.2 else 0) :
    ∀ n : ℕ, ∃ h : Cube e, ∀ a s,
      gridComponentMoment coord ω n a s = gridComponentMoment coord ω n a (fun _ => false) *
        (character h s : ℂ) :=
  D.exists_uniformDressedGridMoments N C relations gridRelations reduced zeroFree notHard left right
    leftOnto rightOnto κ regular scale live gridRead side coord widthPositive readSite twinSites ω unitPhase
    phase diagonal diagonalPositive ρ strict modulus
    (D.dressedGridComponentMoment_character N relations reduced zeroFree notHard side coord widthPositive
      ω unitPhase phase diagonal diagonalPositive ρ strict modulus)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
