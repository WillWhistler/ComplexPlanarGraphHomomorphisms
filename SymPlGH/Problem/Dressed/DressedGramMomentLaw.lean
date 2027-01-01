module

public import SymPlGH.Problem.Paid.PaidGramComponentPublic
public import SymPlGH.Problem.QbarStrictGramMoments
public import SymPlGH.Problem.Dressed.DressedComponentPhaseTorsion

/-!
# The moment law on an actual paid Gram component

Read the root-of-unity phases on the original physical rows.
The exact diagonal and zero-to-unit moduli supply the positive
entries of the component's strict Ising chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor tensor_diag tensor_unitBit unitBit)
open SymPlGH.Core (GramComponentPhaseChart)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexNorm qbarComplexPhase qbarComplexNorm_embed qbarComplexPhase_embed)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

variable (N : crossDomains l r 0 × crossDomains l r 1 → Qbarˣ) (side : Bool)
  {I : Type} [Fintype I] (component : crossDomains l r (crossCapRoot side) → I) (selected : I)

abbrev DressedGramMomentLaw.Comp {X I : Type} (component : X → I) (selected : I) :=
  {x : X // component x = selected}
open DressedGramMomentLaw

variable {e k : ℕ} (coord : Comp component selected ≃ Fin k × Cube e)

set_option backward.isDefEq.respectTransparency false in
/-- With an exhibited strict component chart and actual torsion
phases, the sign-character law follows from the original public
oracle. The exact interaction on the component is itself paid. -/
theorem dressedGramComponent_momentLaw_of_phases
    [Nonempty (Fin k)] (relations : D.RespectsActualCrossRelations N)
    (support : ∀ x y, D.dressedGramOn N side x y ≠ 0 ↔ component x = component y)
    (diagonal : ℝ) (diagonalPositive : 0 < diagonal)
    (ρ : Fin e → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (modulus : ∀ (x y : Comp component selected),
      ‖qbarComplexEmbedding (D.dressedGramOn N side x.val y.val)‖ =
        diagonal * tensor ρ (coord x).2 (coord y).2)
    (γ : Comp component selected → Qbarˣ) (torsion : ∀ x, IsOfFinOrder (γ x))
    (phase : ∀ (x y : Comp component selected),
      qbarComplexPhase (D.dressedGramOn N side x.val y.val) = ((γ x / γ y : Qbarˣ) : Qbar))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (n : ℕ) :
    ∃ bits : Cube e, ∀ s : Cube e,
      qbarComplexEmbedding (gramCubeMoment coord (fun x => (γ x : Qbar)) n s) =
      qbarComplexEmbedding (gramCubeMoment coord (fun x => (γ x : Qbar)) n (fun _ => false)) *
        (character bits s : ℂ) := by
  let C := Comp component selected
  let H (x y : C) := D.dressedGramOn N side x.val y.val
  let anchor := Classical.choice (inferInstance : Nonempty (Fin k))
  let o : C := coord.symm (anchor,fun _ => false)
  let u (j : Fin e) : C := coord.symm (anchor,unitBit j)
  let c := qbarComplexNorm (H o o)
  have readC : qbarComplexEmbedding c = (diagonal : ℂ) := by
    simp only [c, qbarComplexNorm_embed, H, modulus, tensor_diag, mul_one]
  have cLive : c ≠ 0 := by
    intro zero
    rw [zero,map_zero] at readC
    exact (Complex.ofReal_ne_zero.mpr diagonalPositive.ne') readC.symm
  let ρQ (j : Fin e) := qbarComplexNorm (H o (u j)) / c
  have readRho (j : Fin e) : qbarComplexEmbedding (ρQ j) = (ρ j : ℂ) := by
    simp only [ρQ,map_div₀,qbarComplexNorm_embed,H,modulus,o,u,Equiv.apply_symm_apply,
      tensor_unitBit,readC,Complex.ofReal_mul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr diagonalPositive.ne')
  let rUnit (j : Fin e) : Qbarˣ :=
    Units.mk0 (ρQ j) (fun zero => (Complex.ofReal_ne_zero.mpr (strict j).1.ne')
      ((readRho j).symm.trans (by rw [zero,map_zero])))
  let sUnit := Units.mk0 c cLive
  let colour : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let numbered := colour.trans coord
  obtain ⟨P,entries,paid⟩ := D.exists_nonhard_dressedGramComponent N relations side component
    selected support colour notHard
  have gramRead (x y : C) :
      H x y = ((γ x / γ y * sUnit * cubeCoordinateProduct rUnit (coord x).2 (coord y).2 : Qbarˣ) : Qbar) := by
    apply qbarComplexEmbedding.injective
    have reconstruction : qbarComplexEmbedding (H x y) =
        qbarComplexEmbedding (qbarComplexPhase (H x y)) * (‖qbarComplexEmbedding (H x y)‖ : ℂ) := by
      have live : H x y ≠ 0 := (support x.val y.val).mpr (x.property.trans y.property.symm)
      rw [qbarComplexPhase_embed, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr ((map_ne_zero qbarComplexEmbedding).mpr live)))]
    have tensorRead :
        qbarComplexEmbedding (cubeCoordinateProduct rUnit (coord x).2 (coord y).2 : Qbarˣ) =
          (tensor ρ (coord x).2 (coord y).2 : ℂ) := by
      simp only [cubeCoordinateProduct,tensor,PlanarHom.Boolean.W,Units.coe_prod,map_prod,Complex.ofReal_prod]
      exact Finset.prod_congr rfl (fun j _ => by
        by_cases eq : (coord x).2 j = (coord y).2 j
        · simp [eq]
        · simp [eq,rUnit,readRho])
    rw [reconstruction, show qbarComplexPhase (H x y) = _ from phase x y]
    simp only [H,modulus,Units.val_mul,map_mul,Complex.ofReal_mul,tensorRead,sUnit,Units.val_mk0,readC]
    ac_rfl
  have read (x y : Fin (Fintype.card C)) :
      P.field.intoQbar (P.block x y) =
        (((γ (colour x)) / (γ (colour y))) * sUnit *
          cubeCoordinateProduct rUnit (numbered x).2 (numbered y).2 : Qbarˣ) :=
    (entries x y).trans (gramRead (colour x) (colour y))
  have contraction (j : Fin e) : ‖qbarComplexEmbedding (rUnit j : Qbar)‖ < 1 := by
    change ‖qbarComplexEmbedding (ρQ j)‖ < 1
    rw [readRho,Complex.norm_of_nonneg (strict j).1.le]
    exact (strict j).2
  obtain ⟨bits,law⟩ :=
    qbarStrictGramMoments_character_of_notHard P numbered (γ ∘ colour) rUnit sUnit
      (fun i => torsion (colour i)) contraction read paid n
  have moment (s : Cube e) : gramCubeMoment numbered (fun i => (γ (colour i) : Qbar)) n s =
      gramCubeMoment coord (fun x => (γ x : Qbar)) n s := by
    unfold gramCubeMoment
    exact Finset.sum_congr rfl (fun j _ => by
      change (γ (colour (colour.symm (coord.symm (j,s)))) : Qbar)^n = _
      rw [Equiv.apply_symm_apply])
  exact ⟨bits,fun s => by simpa only [Function.comp_apply,moment] using law s⟩

variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

/-- The Gram moment law with the original physical torsion phases chosen by a reference colour of
the selected support component. -/
theorem exists_dressedGramComponent_momentLaw
    [Nonempty (Fin k)] (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (C : GramComponentPhaseChart ((D.dressedGramOn N side).map qbarComplexEmbedding) I)
    (coord : Comp C.component selected ≃ Fin k × Cube e)
    (diagonal : ℝ) (diagonalPositive : 0 < diagonal)
    (ρ : Fin e → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (modulus : ∀ (x y : Comp C.component selected),
      ‖qbarComplexEmbedding (D.dressedGramOn N side x.val y.val)‖ =
        diagonal * tensor ρ (coord x).2 (coord y).2) :
    ∃ γ : Comp C.component selected → Qbarˣ,
      (∀ x, IsOfFinOrder (γ x)) ∧
      (∀ x y, qbarComplexPhase (D.dressedGramOn N side x.val y.val) =
        ((γ x / γ y : Qbarˣ) : Qbar)) ∧
      ∀ n : ℕ, ∃ bits : Cube e, ∀ s : Cube e,
        qbarComplexEmbedding (gramCubeMoment coord (fun x => (γ x : Qbar)) n s) =
        qbarComplexEmbedding (gramCubeMoment coord (fun x => (γ x : Qbar)) n (fun _ => false)) *
          (character bits s : ℂ) := by
  obtain ⟨phase,read,torsion⟩ := D.exists_dressedComponentPhaseGauge_finiteOrder reduced zeroFree
    notHard N relations side C
  let root : Comp C.component selected := coord.symm (Classical.choice inferInstance,fun _ => false)
  let γ : Comp C.component selected → Qbarˣ := fun x => phase x.val / phase root.val
  have gammaRoot (x : Comp C.component selected) : IsOfFinOrder (γ x) :=
    torsion _ _ (x.property.trans root.property.symm)
  have gammaRead (x y : Comp C.component selected) :
      qbarComplexPhase (D.dressedGramOn N side x.val y.val) = ((γ x / γ y : Qbarˣ) : Qbar) := by
    have same := x.property.trans y.property.symm
    rw [read,ite_eq_left same]
    apply congrArg Units.val
    exact (div_div_div_cancel_right (phase x.val) (phase y.val) (phase root.val)).symm
  have support (x y : Dom (crossCapRoot side)) :
      D.dressedGramOn N side x y ≠ 0 ↔ C.component x = C.component y := by
    rw [← map_ne_zero qbarComplexEmbedding]
    exact C.support x y
  exact ⟨γ,gammaRoot,gammaRead,fun n =>
    D.dressedGramComponent_momentLaw_of_phases N side C.component selected coord relations support
      diagonal diagonalPositive ρ strict modulus γ gammaRoot gammaRead notHard n⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
