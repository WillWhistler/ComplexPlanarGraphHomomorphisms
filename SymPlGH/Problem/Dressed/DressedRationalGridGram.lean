module

public import SymPlGH.Problem.Dressed.DressedPhysicalTensor
public import SymPlGH.Problem.Dressed.DressedGridPhysicalCoordinates
public import SymPlGH.Problem.Positive.PositiveHadamardGridGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# Strict Gram charts at a rational grid dressing

The quotient of a positive rational grid by the base grid is a
legal saturated dressing. Its same-shore Grams have the physical
component gauges and strict moduli on the original grid sites.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor tensor_symm tensor_pos)
open SymPlGH SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexNorm_embed qbarComplexPhase qbarComplexPhase_embed)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable {G : D.DressedCoreGridFrame} (T : G.PhysicalGridTensor)
local notation "Dom" => crossDomains l r

/-- Orient the physical moment gauge according to the actual Gram. -/
def PhysicalGridTensor.shoreMomentGauge : (side : Bool) → Dom (crossCapRoot side) → ℂ
  | false => fun x => qbarComplexEmbedding (T.left x : Qbar)
  | true => fun y => star (qbarComplexEmbedding (T.right y : Qbar))

private theorem complexUnit_of_finiteOrder (a : Qbarˣ) (order : IsOfFinOrder a) :
    qbarComplexEmbedding (a : Qbar) * star (qbarComplexEmbedding (a : Qbar)) = 1 := by
  have modulus := congrArg qbarComplexEmbedding (norm_eq_one_of_finiteOrder a order)
  rw [qbarComplexNorm_embed,map_one] at modulus
  have one : ‖qbarComplexEmbedding (a : Qbar)‖ = 1 :=
    Complex.ofReal_injective (modulus.trans Complex.ofReal_one.symm)
  rw [Complex.star_def,Complex.mul_conj',one,Complex.ofReal_one,one_pow]

/-- The shore moment gauge has unit modulus. -/
theorem PhysicalGridTensor.shoreMomentGauge_unit
    (side : Bool) (x : Dom (crossCapRoot side)) : T.shoreMomentGauge side x * star (T.shoreMomentGauge side x) = 1 := by
  cases side
  · exact complexUnit_of_finiteOrder _ (T.leftOrder x)
  · simp only [PhysicalGridTensor.shoreMomentGauge,star_star]
    exact (mul_comm _ _).trans (complexUnit_of_finiteOrder _ (T.rightOrder x))

private theorem cubeCoordinateProduct_ofReal {e : ℕ} (κ : Fin e → ℝ) (s t : Cube e) :
    cubeCoordinateProduct (fun i => (κ i : ℂ)) s t = (tensor κ s t : ℂ) := by
  simp only [cubeCoordinateProduct,tensor,Complex.ofReal_prod,PlanarHom.Boolean.W]
  exact Finset.prod_congr rfl (fun i _ => by by_cases same : s i = t i <;> simp [same])

private theorem gaugeNorm_eq_one {z : ℂ} (unit : z * star z = 1) : ‖z‖ = 1 := by
  have norm := congrArg (fun z : ℂ => ‖z‖) unit
  rw [norm_mul,norm_star,norm_one] at norm
  exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp (norm.trans (one_mul 1).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem modulusPhase_of_gridGram_read {X I : Type} [DecidableEq I]
    (H : X → X → Qbar) (component : X → I) (s : X → Cube G.dimension)
    (ω : X → ℂ) (unit : ∀ x, ω x * star (ω x) = 1)
    (diagonal : ℝ) (positive : 0 < diagonal)
    (ρ : Fin G.dimension → ℝ) (ρPositive : ∀ i, 0 < ρ i)
    (read : ∀ x y, qbarComplexEmbedding (H x y) = if component x = component y then
      ω x * star (ω y) * (diagonal * tensor ρ (s x) (s y) : ℝ) else 0) :
    ∀ x y, (‖qbarComplexEmbedding (H x y)‖ = if component x = component y then
      diagonal * tensor ρ (s x) (s y) else 0) ∧
    qbarComplexEmbedding (qbarComplexPhase (H x y)) = if component x = component y then
      ω x * star (ω y) else 0 := by
  intro x y
  rw [qbarComplexPhase_embed,read x y]
  by_cases same : component x = component y
  · simp only [same,ite_true,norm_mul,norm_star,gaugeNorm_eq_one (unit _),one_mul]
    have live := mul_pos positive (tensor_pos ρPositive (s x) (s y))
    rw [Complex.norm_of_nonneg live.le,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr live.ne')]
    exact ⟨rfl,rfl⟩
  · simp [same]

set_option backward.isDefEq.respectTransparency false in
/-- A paid positive grid gives an exact dressed Gram whose normalized
Ising parameters are strict on the same cube sites on either shore. -/
theorem PhysicalGridTensor.exists_strictDressing
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (N C : Dom 0 × Dom 1 → Qbarˣ) (σ : ℂ) (κ : Fin G.dimension → ℝ),
      D.RespectsActualCrossRelations N ∧ D.RespectsActualCrossRelations C ∧
      σ ≠ 0 ∧ (∀ i, 0 < κ i ∧ κ i ≠ 1) ∧
      (∀ x y, qbarComplexEmbedding (C (x,y) : Qbar) =
        σ * cubeCoordinateProduct (fun i => (κ i : ℂ)) (G.leftCoordinate x).2 (G.rightCoordinate y).2) ∧
      ∀ side : Bool, ∃ diagonal : ℝ, 0 < diagonal ∧
        ∀ x y : Dom (crossCapRoot side),
        (‖qbarComplexEmbedding (D.dressedGramOn N side x y)‖ =
          if (G.shoreCoordinate side x).1 = (G.shoreCoordinate side y).1 then
            diagonal * tensor (fun i => cubeGramParameter (κ i))
              (G.shoreCoordinate side x).2 (G.shoreCoordinate side y).2 else 0) ∧
        qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y)) =
          if (G.shoreCoordinate side x).1 = (G.shoreCoordinate side y).1 then
            T.shoreMomentGauge side x * star (T.shoreMomentGauge side y) else 0 := by
  obtain ⟨C,scale,p,gridRelations,_,pPos,gridEntries⟩ := G.rationalGrid
  let N := C / G.quotient
  have relations : D.RespectsActualCrossRelations N := by
    intro e h
    change torusCharacter e (C / G.quotient) = 1
    rw [map_div,gridRelations e h,G.quotientRelations e h,div_one]
  let σ : ℂ := (scale : ℚ)
  let κ (i : Fin G.dimension) : ℝ := (p i : ℚ)
  have sigmaLive : σ ≠ 0 := Rat.cast_ne_zero.mpr scale.ne_zero
  have param (i : Fin G.dimension) : 0 < κ i ∧ κ i ≠ 1 := by
    constructor
    · change 0 < ((p i : ℚ) : ℝ)
      exact_mod_cast (pPos i).1
    · intro eq
      apply (pPos i).2
      change ((p i : ℚ) : ℝ) = 1 at eq
      exact_mod_cast eq
  have gridRead (x : Dom 0) (y : Dom 1) : qbarComplexEmbedding (C (x,y) : Qbar) =
      σ * cubeCoordinateProduct (fun i => (κ i : ℂ)) (G.leftCoordinate x).2 (G.rightCoordinate y).2 := by
    rw [gridEntries x y,map_mul,show qbarComplexEmbedding
      (cubeCoordinateProduct _ _ _) = _ from map_cubeCoordinateProduct qbarComplexEmbedding.toMonoidHom _ _ _]
    have rational (t : ℚ) : qbarComplexEmbedding (algebraMap ℚ Qbar t) = (t : ℂ) := map_ratCast _ _
    change qbarComplexEmbedding (algebraMap ℚ Qbar (scale : ℚ)) *
      cubeCoordinateProduct (fun i => qbarComplexEmbedding (algebraMap ℚ Qbar (p i : ℚ)))
        (G.leftCoordinate x).2 (G.rightCoordinate y).2 = _
    simp only [rational,σ,κ,Complex.ofReal_ratCast]
  let A : Matrix (Fin G.count) (Fin G.count) ℂ := fun a b => qbarComplexEmbedding (T.hadamard a b : Qbar)
  let c := qbarComplexEmbedding ((T.scale / G.scale : Qbarˣ) : Qbar) * σ
  have cLive : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (T.scale / G.scale).ne_zero) sigmaLive
  let L (x : Dom 0) := qbarComplexEmbedding (T.left x : Qbar)
  let R (y : Dom 1) := qbarComplexEmbedding (T.right y : Qbar)
  let W : Matrix (Cube G.dimension) (Cube G.dimension) ℂ := fun s t => c * (tensor κ s t : ℂ)
  have interaction (x : Dom 0) (y : Dom 1) : D.dressedRows N false x y =
      L x * A (G.leftCoordinate x).1 (G.rightCoordinate y).1 *
        W (G.leftCoordinate x).2 (G.rightCoordinate y).2 * R y := by
    have dress : D.dressedCrossTable N x y = D.dressedCrossTable 1 x y * (N (x,y) : Qbar) := by
      simp [dressedCrossTable]
    let k := cubeCoordinateProduct (fun h => (G.parameter h : Qbar)) (G.leftCoordinate x).2 (G.rightCoordinate y).2
    have quotient : (G.quotient (x,y) : Qbar) = (G.scale : Qbar) * k := G.quotientGrid x y
    have kLive : k ≠ 0 := fun h => (G.quotient (x,y)).ne_zero (by rw [quotient,h,mul_zero])
    have product : D.dressedCrossTable N x y = ((T.scale / G.scale : Qbarˣ) : Qbar) *
        (T.left x : Qbar) * (T.right y : Qbar) *
        (T.hadamard (G.leftCoordinate x).1 (G.rightCoordinate y).1 : Qbar) * (C (x,y) : Qbar) := by
      rw [dress,T.read]
      change (T.scale : Qbar) * _ * _ * _ * k * ((C (x,y) / G.quotient (x,y) : Qbarˣ) : Qbar) = _
      rw [Units.val_div_eq_div_val,quotient,Units.val_div_eq_div_val]
      field_simp [kLive,G.scale.ne_zero]
    change qbarComplexEmbedding (D.dressedCrossTable N x y) = _
    simp only [product,map_mul,gridRead,cubeCoordinateProduct_ofReal,L,A,W,c]
    ring
  have reverse (y : Dom 1) (x : Dom 0) : D.dressedRows N true y x =
      star (R y) * Aᴴ (G.rightCoordinate y).1 (G.leftCoordinate x).1 *
        (star c * (tensor κ (G.rightCoordinate y).2 (G.leftCoordinate x).2 : ℂ)) * star (L x) := by
    have adj := congrFun (congrFun (exactCrossAdjoint_complex (D.dressedCrossTable N)) y) x
    change D.dressedRows N true y x = star (D.dressedRows N false x y) at adj
    simp only [adj,interaction,Matrix.conjTranspose_apply,star_mul,W]
    rw [show star (tensor κ (G.leftCoordinate x).2 (G.rightCoordinate y).2 : ℂ) =
      (tensor κ (G.rightCoordinate y).2 (G.leftCoordinate x).2 : ℂ) by
        rw [Complex.star_def,Complex.conj_ofReal,tensor_symm]]
    ring
  have orderPositive : 0 < Fintype.card (Fin G.count) := Fintype.card_pos_iff.mpr
    ⟨(G.leftCoordinate (Classical.choice (inferInstance : Nonempty (Dom 0)))).1⟩
  let ρ (i : Fin G.dimension) := cubeGramParameter (κ i)
  have ρPositive (i : Fin G.dimension) : 0 < ρ i := (cubeGramParameter_strict (param i).1 (param i).2).1
  refine ⟨N,C,σ,κ,relations,gridRelations,sigmaLive,param,gridRead,fun side => ?_⟩
  obtain ⟨width,positive,fibres⟩ := G.exists_shoreGridWidth reduced zeroFree notHard (!side)
  cases side
  · let diag := positiveGridGramDiagonal width (Fintype.card (Fin G.count)) c κ
    have diagPositive := positiveGridGramDiagonal_pos κ positive orderPositive cLive
    have read (x y : Dom 0) : qbarComplexEmbedding (D.dressedGramOn N false x y) =
        if (G.leftCoordinate x).1 = (G.leftCoordinate y).1 then L x * star (L y) *
          (diag * tensor ρ (G.leftCoordinate x).2 (G.leftCoordinate y).2 : ℝ) else 0 := by
      change ((D.dressedGramOn N false).map qbarComplexEmbedding) x y = _
      rw [← D.dressedRows_gram N false]
      exact positiveHadamardGrid_gram_entry (D.dressedRows N false) G.leftCoordinate G.rightCoordinate
        width fibres L R (fun y => complexUnit_of_finiteOrder _ (T.rightOrder y)) A
        T.isHadamard.mul_conjTranspose c κ interaction x y
    exact ⟨diag,diagPositive,modulusPhase_of_gridGram_read (D.dressedGramOn N false)
      (fun x => (G.leftCoordinate x).1) (fun x => (G.leftCoordinate x).2) L
      (T.shoreMomentGauge_unit false) diag diagPositive ρ ρPositive read⟩
  · let diag := positiveGridGramDiagonal width (Fintype.card (Fin G.count)) (star c) κ
    have diagPositive := positiveGridGramDiagonal_pos κ positive orderPositive (star_ne_zero.mpr cLive)
    have read (x y : Dom 1) : qbarComplexEmbedding (D.dressedGramOn N true x y) =
        if (G.rightCoordinate x).1 = (G.rightCoordinate y).1 then star (R x) * star (star (R y)) *
          (diag * tensor ρ (G.rightCoordinate x).2 (G.rightCoordinate y).2 : ℝ) else 0 := by
      change ((D.dressedGramOn N true).map qbarComplexEmbedding) x y = _
      rw [← D.dressedRows_gram N true]
      exact positiveHadamardGrid_gram_entry (D.dressedRows N true) G.rightCoordinate G.leftCoordinate
        width fibres (fun y => star (R y)) (fun x => star (L x))
        (fun x => by rw [star_star,mul_comm]; exact complexUnit_of_finiteOrder _ (T.leftOrder x))
        Aᴴ T.isHadamard.conjTranspose.mul_conjTranspose (star c) κ reverse x y
    exact ⟨diag,diagPositive,modulusPhase_of_gridGram_read (D.dressedGramOn N true)
      (fun x => (G.rightCoordinate x).1) (fun x => (G.rightCoordinate x).2) (fun y => star (R y))
      (T.shoreMomentGauge_unit true) diag diagPositive ρ ρPositive read⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
