module

public import SymPlGH.Problem.Paid.PaidDressedGridMoments
public import SymPlGH.Problem.Paid.PaidUniformGridReadouts

/-!
# The uniform physical moment of a dressed Gram

The physical chart supplies the componentwise moment law and common
strict Gram modulus. The exact paid reduction then identifies the
same character on every component at each degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor character_zero)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d e : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- One character works on all components at each degree in the
physical grid chart. The input contains the common strict Gram
chart and the componentwise moment law. -/
theorem exists_uniformDressedGridMoments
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
        if (coord x).1 = (coord y).1 then diagonal * tensor ρ (coord x).2.2 (coord y).2.2 else 0)
    (componentLaw : ∀ (n : ℕ) (a : A), ∃ h : Cube e, ∀ s,
      gridComponentMoment coord ω n a s = gridComponentMoment coord ω n a (fun _ => false) *
        (character h s : ℂ)) :
    ∀ n : ℕ, ∃ h : Cube e, ∀ a s,
      gridComponentMoment coord ω n a s = gridComponentMoment coord ω n a (fun _ => false) *
        (character h s : ℂ) := by
  intro n
  by_cases order : n = 0
  · subst n
    refine ⟨fun _ => false,fun a s => ?_⟩
    simp only [gridComponentMoment,pow_zero,Finset.sum_const,character_zero,Complex.ofReal_one,mul_one]
  let positive : 0 < n := Nat.pos_of_ne_zero order
  let coef (a : A) := gridComponentMoment coord ω n a (fun _ => false)
  choose h law using componentLaw n
  obtain ⟨E,lift,b,L,M,U,B,P,base,gram,equal,moment,grid,fieldRead,orig,baseTag,gramTag,equalTag,
    momentTag,gridTag,LPositive,amplitude,readGram,readEqual,readMoment,readGrid,⟨paid⟩⟩ :=
    D.exists_paidDressedGridMoments N C relations gridRelations reduced zeroFree notHard left right
      leftOnto rightOnto κ regular scale live gridRead side coord widthPositive readSite twinSites ω unitPhase
      phase n positive coef h law
  exact D.exists_uniformGridMoments_of_paidGridReadouts reduced zeroFree notHard E lift.toRingHom fieldRead
    M U B P base gram equal moment grid (crossCapRoot side) orig baseTag momentTag gramTag equalTag gridTag paid
    coord widthPositive (fun x y same => ((twinSites x y).mp same).1) ω n coef h L LPositive amplitude readMoment law
    diagonal diagonalPositive ρ strict (fun x y => by
      change ‖qbarComplexEmbedding (E.intoQbar (M gram x.val y.val))‖ = _
      rw [readGram]
      exact modulus x y) readEqual readGrid

end SymPlGH.TwoSorted.TwinPhaseCompletionData
