module

public import SymPlGH.Core.GramComponentPhaseReindex
public import SymPlGH.Problem.Dressed.DressedGramNormalizedChart
public import SymPlGH.Problem.Dressed.DressedComponentPhaseTorsion
public import SymPlGH.Problem.Dressed.DressedOriginalAnchor
public import SymPlGH.Problem.Dressed.DressedTopGramAnchor

/-!
# Numbered Gram charts for a paid dressed block

On either physical shore the exact paid block has a unit
component chart and finite-order entry phases. The numbered
table carries the two anchor properties through the original
colour orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexPhase qbarComplexPhase_embed)
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- The dressed cross table as a numbered complex matrix. -/
def numberedDressedMatrix (N : Dom 0 × Dom 1 → Qbarˣ) : Matrix (Fin l) (Fin r) ℂ :=
  ((D.dressedCrossTable N).map qbarComplexEmbedding).submatrix (leftDomainEquiv l r) (rightDomainEquiv l r)

/-- The complex embedding of the dressed cross table times its exact adjoint, reindexed by the left
    domain, is `M Mᴴ` for the numbered dressed matrix `M`. -/
theorem numberedDressedLeftGram_eq (N : Dom 0 × Dom 1 → Qbarˣ) :
    (((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding).submatrix
      (leftDomainEquiv l r) (leftDomainEquiv l r)) =
      D.numberedDressedMatrix N * (D.numberedDressedMatrix N)ᴴ := by
  let A := (D.dressedCrossTable N).map qbarComplexEmbedding
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  rw [Matrix.map_mul,exactCrossAdjoint_complex]
  change (A * Aᴴ).submatrix e e = _
  rw [← Matrix.submatrix_mul_equiv A Aᴴ e f e,← Matrix.conjTranspose_submatrix]
  rfl

private theorem gramPhase_torsion
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (side : Bool) {I : Type}
    (C : GramComponentPhaseChart ((D.dressedGramOn N side).map qbarComplexEmbedding) I) :
    ∀ (x y : Dom (crossCapRoot side)), D.dressedGramOn N side x y ≠ 0 →
      IsOfFinOrder (qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y))) := by
  obtain ⟨phase,read,torsion⟩ := D.exists_dressedComponentPhaseGauge_finiteOrder reduced zeroFree
    notHard N relations side C
  intro x y nz
  have same := (C.support x y).mp ((map_ne_zero qbarComplexEmbedding).mpr nz)
  rw [read,ite_eq_left same]
  exact qbarComplexEmbedding.toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.mpr (torsion x y same))

set_option backward.isDefEq.respectTransparency false in
/-- Numbered dressed charts exist. -/
theorem exists_numberedDressedCharts
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    let A := D.numberedDressedMatrix N
    let B := D.numberedDressedMatrix 1
    let G := A * Aᴴ
    let H := Aᴴ * A
    ∃ (a b : ℕ) (left : GramComponentPhaseChart G (Fin a))
      (_right : GramComponentPhaseChart H (Fin b)),
      (∀ i j, G i j ≠ 0 → IsOfFinOrder (G i j / (‖G i j‖ : ℂ))) ∧
      (∀ i j, H i j ≠ 0 → IsOfFinOrder (H i j / (‖H i j‖ : ℂ))) ∧
      (∀ i j, (left.componentTopProjection * A) i j ≠ 0) ∧
      left.componentTopProjection * B ≠ 0 := by
  obtain ⟨Cl,_,_,L,_,_,_,_,_,_⟩ := D.exists_dressedGramPhysicalChart_core N relations reduced zeroFree notHard false
  obtain ⟨Cr,_,_,R,_,_,_,_,_,_⟩ := D.exists_dressedGramPhysicalChart_core N relations reduced zeroFree notHard true
  let X := (D.dressedCrossTable N).map qbarComplexEmbedding
  let X₁ := (D.dressedCrossTable 1).map qbarComplexEmbedding
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  let G₀ := D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
  let H₀ := exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N
  let A := D.numberedDressedMatrix N
  let B := D.numberedDressedMatrix 1
  let G := A * Aᴴ
  let H := Aᴴ * A
  change GramComponentPhaseChart (G₀.map qbarComplexEmbedding) (Fin Cl.count) at L
  change GramComponentPhaseChart (H₀.map qbarComplexEmbedding) (Fin Cr.count) at R
  have hRead : H₀.map qbarComplexEmbedding = Xᴴ * X := by
    dsimp only [H₀,X]
    rw [Matrix.map_mul,exactCrossAdjoint_complex]
  have gIndex : (G₀.map qbarComplexEmbedding).submatrix e e = G :=
    D.numberedDressedLeftGram_eq N
  have hIndex : (H₀.map qbarComplexEmbedding).submatrix f f = H := by
    rw [hRead,← Matrix.submatrix_mul_equiv Xᴴ X f e f,← Matrix.conjTranspose_submatrix]
    rfl
  let left : GramComponentPhaseChart G (Fin Cl.count) := gIndex ▸ L.reindex e
  let right : GramComponentPhaseChart H (Fin Cr.count) := hIndex ▸ R.reindex f
  have leftProj : left.componentTopProjection = L.componentTopProjection.submatrix e e :=
    L.reindex_topProjection e gIndex
  have placed (Y : Matrix (Dom 0) (Dom 1) ℂ) :
      (L.componentTopProjection * Y).submatrix e f =
        left.componentTopProjection * Y.submatrix e f := by
    rw [leftProj,Matrix.submatrix_mul_equiv]
  refine ⟨Cl.count,Cr.count,left,right,?_,?_,?_,?_⟩
  · intro i j nz
    have read : qbarComplexEmbedding (G₀ (e i) (e j)) = G i j :=
      congrFun (congrFun gIndex i) j
    have liveEntry : G₀ (e i) (e j) ≠ 0 := (map_ne_zero qbarComplexEmbedding).mp (read.trans_ne nz)
    have finite := D.gramPhase_torsion N relations reduced zeroFree notHard false L (e i) (e j) liveEntry
    change IsOfFinOrder (qbarComplexEmbedding (qbarComplexPhase (G₀ (e i) (e j)))) at finite
    rwa [qbarComplexPhase_embed,read] at finite
  · intro i j nz
    have read : qbarComplexEmbedding (H₀ (f i) (f j)) = H i j :=
      congrFun (congrFun hIndex i) j
    have liveEntry : H₀ (f i) (f j) ≠ 0 := (map_ne_zero qbarComplexEmbedding).mp (read.trans_ne nz)
    have finite := D.gramPhase_torsion N relations reduced zeroFree notHard true R (f i) (f j) liveEntry
    change IsOfFinOrder (qbarComplexEmbedding (qbarComplexPhase (H₀ (f i) (f j)))) at finite
    rwa [qbarComplexPhase_embed,read] at finite
  · intro i j
    change (left.componentTopProjection * X.submatrix e f) i j ≠ 0
    rw [← placed]
    exact D.dressedLeftTopProjection_zeroFree N relations zeroFree notHard L (e i) (f j)
  · change left.componentTopProjection * X₁.submatrix e f ≠ 0
    rw [← placed]
    intro zero
    apply D.dressedTopProjection_mul_original_nonzero reduced invertible N relations L
    ext x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := f.surjective y
    exact congrFun (congrFun zero i) j

end SymPlGH.TwoSorted.TwinPhaseCompletionData
