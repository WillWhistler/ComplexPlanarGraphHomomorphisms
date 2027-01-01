module

public import SymPlGH.Core.GramComponentTopSpace
public import SymPlGH.Problem.Paid.PaidWeightedGramCharts
public import SymPlGH.Problem.Dressed.DressedGramModulusCaps

/-!
# Normalized cube charts for the actual dressed Gram

The dressing and its adjoint are paid in one exact field. The two
ordered placements give strict quotient cube charts and uniform
physical fibres. The positive common diagonal restores the
unnormalized Gram without changing its support or phase.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Core
open PlanarHom.Boolean (Cube tensor)
open scoped Classical Matrix

namespace NormalizedGramComponentChart

variable {X Y : Type} [Fintype Y] {A : Matrix X Y ℂ} (C : NormalizedGramComponentChart A)

/-- Restore the physical Gram from its normalized row Gram. -/
theorem rowGram_eq_const_mul_normalized {A : Matrix X Y ℂ}
    (live : ∀ x, ∃ y, A x y ≠ 0) (diagonal : ℝ) (positive : 0 < diagonal)
    (read : ∀ x, (A * Aᴴ) x x = (diagonal : ℂ)) (x y : X) :
    (A * Aᴴ) x y = (diagonal : ℂ) * unitNormalizedRowGram A x y := by
  have diag (v : X) : rowSquaredNorm A v = diagonal := by
    have sum : (A * Aᴴ) v v = (rowSquaredNorm A v : ℂ) := by
      rw [rowSquaredNorm, Complex.ofReal_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun a _ => by
        simpa only [Matrix.conjTranspose_apply, starRingEnd_apply, Complex.ofReal_pow]
          using Complex.mul_conj' (A v a))
    exact Complex.ofReal_injective (sum.symm.trans (read v))
  rw [originalGram_amplitude_factor A live, diag x, diag y, mul_right_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt positive.le]

/-- A positive common scalar keeps the physical component support
and its unimodular gauge. The cap is read on the scaled table. -/
def toPhysicalPhaseChart [Fintype X]
    (H : Matrix X X ℂ) (diagonal : ℝ) (positive : 0 < diagonal)
    (read : ∀ x y, H x y = (diagonal : ℂ) * unitNormalizedRowGram A x y)
    (cap : ℝ) (capPositive : 0 < cap) (capRead : ∀ x, (∑ y, ‖H x y‖) = cap) :
    GramComponentPhaseChart H (Fin C.count) where
  component := C.component
  onto := C.component_surjective
  phase := C.phase
  unitPhase := fun x => by
    simpa only [Complex.star_def, C.phaseNorm, one_pow, Complex.ofReal_one]
      using Complex.mul_conj' (C.phase x)
  phased := fun x y => by
    nth_rw 1 [read x y]
    rw [C.phased x y]
    have scale : ‖H x y‖ = diagonal * ‖unitNormalizedRowGram A x y‖ := by
      rw [read x y, norm_mul, Complex.norm_of_nonneg positive.le]
    first | rw [scale, Complex.ofReal_mul] | (rw [scale]; dsimp only; rw [Complex.ofReal_mul])
    ring
  support := fun x y => by
    rw [read x y, mul_ne_zero_iff, and_iff_right (Complex.ofReal_ne_zero.mpr positive.ne')]
    exact C.support x y
  cap := cap
  positiveCap := capPositive
  rowCap := capRead

end NormalizedGramComponentChart

namespace TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- Orient the dressed interaction from the selected shore, using
the adjoint on the right so its row Gram is the physical Gram. -/
def dressedRows (N : Dom 0 × Dom 1 → Qbarˣ) :
    (side : Bool) → Matrix (Dom (crossCapRoot side)) (Dom (crossCapRoot (!side))) ℂ
  | false => (D.dressedCrossTable N).map qbarComplexEmbedding
  | true => (exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding

/-- The dressed rows times their conjugate transpose is the complex image of the dressed Gram
    matrix on that side. -/
theorem dressedRows_gram (N : Dom 0 × Dom 1 → Qbarˣ) (side : Bool) :
    D.dressedRows N side * (D.dressedRows N side)ᴴ = (D.dressedGramOn N side).map qbarComplexEmbedding := by
  cases side
  · change _ = ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding)
    rw [Matrix.map_mul, exactCrossAdjoint_complex]
    rfl
  · change _ = ((exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N).map qbarComplexEmbedding)
    rw [Matrix.map_mul,exactCrossAdjoint_complex]
    rw [dressedRows,exactCrossAdjoint_complex]
    let A := (D.dressedCrossTable N).map qbarComplexEmbedding
    change Aᴴ * Aᴴᴴ = Aᴴ * A
    rw [Matrix.conjTranspose_conjTranspose]

/-- The dressed rows have no zero entries. -/
theorem dressedRows_live [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (zeroFree : ∀ i j, D.core i j ≠ 0) (side : Bool)
    (x : Dom (crossCapRoot side)) (y : Dom (crossCapRoot (!side))) : D.dressedRows N side x y ≠ 0 := by
  have live (i : Dom 0) (j : Dom 1) : D.dressedRows N false i j ≠ 0 := by
    apply (map_ne_zero qbarComplexEmbedding).mpr
    change F.intoQbar (D.nativeTable i.val j.val) * (N (i,j) : Qbar) ≠ 0
    exact mul_ne_zero ((map_ne_zero F.intoQbar).mpr (D.nativeTable_zeroFree zeroFree i j)) (N (i,j)).ne_zero
  cases side
  · exact live x y
  · change ((exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) x y ≠ 0
    rw [exactCrossAdjoint_complex]
    exact star_ne_zero.mpr (live y x)

set_option backward.isDefEq.respectTransparency false in
/-- Literal public nonhardness gives the normalized Gram cube chart
of the dressed table and all of its physical class sizes. -/
theorem exists_dressedRows_uniformChart
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (side : Bool) :
    let A := D.dressedRows N side
    ∃ (_C : NormalizedGramComponentChart A) (width : ℕ), 0 < width ∧
      ∀ u : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = u} = width := by
  dsimp only
  obtain ⟨E,_,b,M,B,_,forward,_,reverse,_,_,_,forwardTag,_,reverseTag,forwardRead,_,reverseRead,⟨paid⟩⟩ :=
    D.exists_paidDressedCrossAdjoint N relations
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  have chooseChart (row col : Fin 2) [Nonempty (Dom row)] [Nonempty (Dom col)]
      (selected : Fin b) (placed : B selected row col) (live : ∀ (x : Dom row) (y : Dom col),
        M selected x.val y.val ≠ 0) :
      let A : Matrix (Dom row) (Dom col) ℂ := fun x y => E.complexEmbedding (M selected x.val y.val)
      ∃ (_C : NormalizedGramComponentChart A) (width : ℕ), 0 < width ∧
        ∀ u : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = u} = width := by
    let A : Matrix (Dom row) (Dom col) ℂ := fun x y => E.complexEmbedding (M selected x.val y.val)
    change ∃ (_C : NormalizedGramComponentChart A) (width : ℕ), 0 < width ∧ _
    obtain ⟨_,_,⟨C⟩⟩ := paidZeroFreeBlock_rowGramStructure D.originalPresentation.symmetricBlockPresentation
      E M U Dom B emptyPolicies selected row col placed live paid notHard
    obtain ⟨uniform,_⟩ := paidZeroFreeBlock_uniformProportionalClassSizes
      D.originalPresentation.symmetricBlockPresentation E M U Dom B emptyPolicies selected row col
      placed live paid notHard
    let x := Classical.choice (inferInstance : Nonempty (Dom row))
    let width := Fintype.card {y // FlatRowsProportional A x y}
    refine ⟨C,width,Fintype.card_pos_iff.mpr ?_,fun u => ?_⟩
    · exact ⟨⟨x, 1,one_ne_zero,fun y => (one_mul _).symm⟩⟩
    · exact (proportionalRowClass_fibre_card A u).trans (uniform _ _)
  cases side
  · have eq : D.dressedRows N false = (fun x y => E.complexEmbedding (M forward x.val y.val)) := by
      ext x y
      change qbarComplexEmbedding (D.dressedCrossTable N x y) =
        qbarComplexEmbedding (E.intoQbar (M forward x.val y.val))
      rw [forwardRead]
    rw [eq]
    apply chooseChart 0 1 forward forwardTag
    intro x y dead
    exact D.dressedRows_live N zeroFree false x y (by rw [eq]; change E.complexEmbedding _ = 0; rw [dead,map_zero])
  · have eq : D.dressedRows N true = (fun x y => E.complexEmbedding (M reverse x.val y.val)) := by
      ext x y
      change qbarComplexEmbedding (exactCrossAdjoint (D.dressedCrossTable N) x y) =
        qbarComplexEmbedding (E.intoQbar (M reverse x.val y.val))
      rw [reverseRead]
    rw [eq]
    apply chooseChart 1 0 reverse reverseTag
    intro x y dead
    exact D.dressedRows_live N zeroFree true x y (by rw [eq]; change E.complexEmbedding _ = 0; rw [dead,map_zero])

/-- The Gram matrix of the dressed rows has a constant positive diagonal. -/
theorem dressedRows_gram_positiveDiagonal
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (side : Bool) :
    ∃ diagonal : ℝ, 0 < diagonal ∧ ∀ x,
      (D.dressedRows N side * (D.dressedRows N side)ᴴ) x x = (diagonal : ℂ) := by
  obtain ⟨⟨a,pa,ra⟩,⟨b,pb,rb⟩⟩ := D.dressedCrossGram_constantDiagonal reduced zeroFree notHard N relations
  cases side
  · exact ⟨a,pa,ra⟩
  · refine ⟨b,pb,fun y => ?_⟩
    change (((exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) *
      ((exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding)ᴴ) y y = _
    rw [exactCrossAdjoint_complex,Matrix.conjTranspose_conjTranspose]
    exact rb y

/-- Both normalized quotient data and an actual unit-phase chart
with a positive common modulus row sum are available on either shore. -/
theorem exists_dressedGramPhysicalChart_core
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (side : Bool) :
    let A := D.dressedRows N side
    let H := (D.dressedGramOn N side).map qbarComplexEmbedding
    ∃ (C : NormalizedGramComponentChart A) (width : ℕ) (diagonal : ℝ)
        (P : GramComponentPhaseChart H (Fin C.count)),
      0 < width ∧ (∀ u : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = u} = width) ∧
      0 < diagonal ∧ P.component = C.component ∧ P.phase = C.phase ∧
      ∀ x y, H x y = (diagonal : ℂ) * unitNormalizedRowGram A x y := by
  let A := D.dressedRows N side
  let H := (D.dressedGramOn N side).map qbarComplexEmbedding
  obtain ⟨C,width,widthPositive,uniform⟩ := D.exists_dressedRows_uniformChart N relations zeroFree notHard side
  obtain ⟨diagonal,diagonalPositive,diagonalRead⟩ :=
    D.dressedRows_gram_positiveDiagonal N relations reduced zeroFree notHard side
  have opposite : Nonempty (Dom (crossCapRoot (!side))) := by cases side <;> assumption
  have live (x : Dom (crossCapRoot side)) : ∃ y, A x y ≠ 0 :=
    ⟨Classical.choice opposite, D.dressedRows_live N zeroFree side _ _⟩
  have read (x y) : H x y = (diagonal : ℂ) * unitNormalizedRowGram A x y := by
    rw [show H = A * Aᴴ from (D.dressedRows_gram N side).symm]
    exact NormalizedGramComponentChart.rowGram_eq_const_mul_normalized live diagonal
      diagonalPositive diagonalRead x y
  obtain ⟨cap,capPositive,capRead⟩ := D.dressedGramOn_modulusCaps_constant reduced zeroFree notHard N relations side
  let P := C.toPhysicalPhaseChart H diagonal diagonalPositive read cap capPositive capRead
  exact ⟨C,width,diagonal,P,widthPositive,uniform,diagonalPositive,rfl,rfl,read⟩

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
