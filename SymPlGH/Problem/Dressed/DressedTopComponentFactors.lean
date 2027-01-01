module

public import SymPlGH.Problem.Dressed.DressedCoreGridFrame

/-!
# Finite-order row and column factors of the projected block

The left and right exact projectors have rank one on their own
components. Normalizing at a representative on each side gives
a two-sided factorization of the zero-free projected block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical Matrix BigOperators

private theorem exactProjector_rowFactor
    {X I : Type} [Fintype X]
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (phase : X → Qbarˣ)
    (read : ∀ x y, qbarComplexPhase (H x y) =
      if C.component x = C.component y then ((phase x / phase y : Qbarˣ) : Qbar) else 0)
    {x x' : X} (same : C.component x = C.component x') (y : X) :
    qbarGramTopProjection H x y =
      ((phase x / phase x' : Qbarˣ) : Qbar) * qbarGramTopProjection H x' y := by
  have support (a b : X) : H a b ≠ 0 ↔ C.component a = C.component b :=
    (map_ne_zero qbarComplexEmbedding).symm.trans (C.support a b)
  have row : gramRowSupport H x = gramRowSupport H x' := by
    ext z
    simp only [gramRowSupport,Finset.mem_filter,Finset.mem_univ,true_and,support,same]
  unfold qbarGramTopProjection
  first | rw [row,read x y,read x' y,same] | (rw [row]; dsimp only; rw [read x y, read x' y, same])
  by_cases inSupport : C.component x' = C.component y
  · simp only [inSupport,ite_true,Units.val_div_eq_div_val]
    have live : (phase x' : Qbar) ≠ 0 := (phase x').ne_zero
    field_simp
  · simp only [inSupport,ite_false,zero_div,mul_zero]

private theorem exactProjector_columnFactor
    {X I : Type} [Fintype X]
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (phase : X → Qbarˣ)
    (read : ∀ x y, qbarComplexPhase (H x y) =
      if C.component x = C.component y then ((phase x / phase y : Qbarˣ) : Qbar) else 0)
    {y y' : X} (same : C.component y = C.component y') (x : X) :
    qbarGramTopProjection H x y =
      qbarGramTopProjection H x y' * ((phase y' / phase y : Qbarˣ) : Qbar) := by
  unfold qbarGramTopProjection
  rw [read x y,read x y',same]
  by_cases inSupport : C.component x = C.component y'
  · simp only [inSupport,ite_true,Units.val_div_eq_div_val]
    have live : (phase y' : Qbar) ≠ 0 := (phase y').ne_zero
    field_simp
  · simp only [inSupport,ite_false,zero_div,zero_mul]

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Top component factors with the given Gram matrix exist. -/
theorem DressedCoreGridFrame.exists_topComponentFactors_with_gram
    [Nonempty (Dom 0)] [Nonempty (Dom 1)] (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (left : Dom 0 → Qbarˣ) (right : Dom 1 → Qbarˣ)
      (factor : Fin G.count → Fin G.count → Qbarˣ),
      (∀ x, IsOfFinOrder (left x)) ∧ (∀ y, IsOfFinOrder (right y)) ∧
      (∀ x y, G.top (x,y) = left x * factor (G.leftChart.component x) (G.rightChart.component y) * right y) ∧
      (∀ x y, qbarComplexPhase (D.dressedGramOn G.seed false x y) =
        if G.leftChart.component x = G.leftChart.component y then ((left x / left y : Qbarˣ) : Qbar) else 0) ∧
      (∀ x y, qbarComplexPhase (D.dressedGramOn G.seed true x y) =
        if G.rightChart.component x = G.rightChart.component y then ((right y / right x : Qbarˣ) : Qbar) else 0) := by
  let B := D.dressedCrossTable 1
  let H := D.dressedCrossTable G.seed * exactCrossAdjoint (D.dressedCrossTable G.seed)
  let K := exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed
  obtain ⟨left,leftRead,leftTorsion⟩ := D.exists_dressedComponentPhaseGauge_finiteOrder reduced zeroFree
    notHard G.seed G.seedRelations false G.leftChart
  obtain ⟨right,rightRead,rightTorsion⟩ := D.exists_dressedComponentPhaseGauge_finiteOrder reduced zeroFree
    notHard G.seed G.seedRelations true G.rightChart
  choose x₀ readX using G.leftChart.onto
  choose y₀ readY using G.rightChart.onto
  let leftRef (x : Dom 0) := x₀ (G.leftChart.component x)
  let rightRef (y : Dom 1) := y₀ (G.rightChart.component y)
  let leftFactor (x : Dom 0) := left x / left (leftRef x)
  let rightFactor (y : Dom 1) := right (rightRef y) / right y
  let core (a b : Fin G.count) := G.top (x₀ a,y₀ b)
  have leftProjection (x : Dom 0) (y : Dom 1) :
      (G.top (x,y) : Qbar) = (leftFactor x : Qbar) * (G.top (leftRef x,y) : Qbar) := by
    rw [G.topLeft,G.topLeft]
    change (qbarGramTopProjection H * B) x y =
      (leftFactor x : Qbar) * (qbarGramTopProjection H * B) (leftRef x) y
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have phase := exactProjector_rowFactor H G.leftChart left leftRead (x := x) (x' := leftRef x) (readX _).symm t
    rw [phase,mul_assoc]
  have rightProjection (x : Dom 0) (y : Dom 1) :
      (G.top (x,y) : Qbar) = (G.top (x,rightRef y) : Qbar) * (rightFactor y : Qbar) := by
    rw [G.topRight,G.topRight]
    change (B * qbarGramTopProjection K) x y =
      (B * qbarGramTopProjection K) x (rightRef y) * (rightFactor y : Qbar)
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have phase := exactProjector_columnFactor K G.rightChart right rightRead (y := y) (y' := rightRef y) (readY _).symm t
    rw [phase,mul_assoc]
  refine ⟨leftFactor,rightFactor,core,fun x => leftTorsion x _ (readX _).symm,
    fun y => rightTorsion _ y (readY _),?_,?_,?_⟩
  · intro x y
    apply Units.ext
    change (G.top (x,y) : Qbar) = (leftFactor x : Qbar) *
      (G.top (leftRef x,rightRef y) : Qbar) * (rightFactor y : Qbar)
    rw [leftProjection x y,rightProjection (leftRef x) y,mul_assoc]
  · intro x y
    rw [leftRead]
    by_cases same : G.leftChart.component x = G.leftChart.component y
    · simp only [same,ite_true,leftFactor,leftRef]
      congr 1
      apply Units.ext
      simp only [Units.val_div_eq_div_val]
      have a := (left (x₀ (G.leftChart.component y))).ne_zero
      have b := (left y).ne_zero
      field_simp
    · simp [same]
  · intro x y
    rw [rightRead]
    by_cases same : G.rightChart.component x = G.rightChart.component y
    · simp only [same,ite_true,rightFactor,rightRef]
      congr 1
      apply Units.ext
      simp only [Units.val_div_eq_div_val]
      have a := (right (y₀ (G.rightChart.component y))).ne_zero
      have b := (right x).ne_zero
      have c := (right y).ne_zero
      field_simp
    · simp [same]

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
