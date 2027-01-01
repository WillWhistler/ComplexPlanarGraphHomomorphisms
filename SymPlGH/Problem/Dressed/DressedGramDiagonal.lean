module

public import SymPlGH.Problem.Actual.ActualCrossCaps
public import SymPlGH.Problem.Paid.PaidDressedCrossAdjoint
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

/-!
# Constant positive diagonals of the dressed Gram matrices

The parallel pair of an interaction and its conjugate is its
entrywise squared modulus. Capping the pair on either shore
reads the corresponding Gram diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TypedIncidence SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

private theorem norm_torsion_image {z : F.K} (finite : IsOfFinOrder z) :
    ‖F.complexEmbedding z‖ = 1 := by
  obtain ⟨n,positive,equal⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
  apply Complex.norm_eq_one_of_pow_eq_one _ positive.ne'
  rw [← map_pow, equal, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- The dressed cross Gram matrix has constant diagonal. -/
theorem dressedCrossGram_constantDiagonal
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N) :
    let A := (D.dressedCrossTable N).map qbarComplexEmbedding
    (∃ a : ℝ, 0 < a ∧ ∀ x, (A * Aᴴ) x x = (a : ℂ)) ∧
    (∃ b : ℝ, 0 < b ∧ ∀ y, (Aᴴ * A) y y = (b : ℂ)) := by
  dsimp only
  obtain ⟨E,lift,b,M,B,base,forward,conjugate,_,liftRead,baseRead,baseTag,forwardTag,conjugateTag,_,
    forwardRead,conjugateRead,_,⟨access⟩⟩ := D.exists_paidDressedCrossAdjoint N relations
  let A := (D.dressedCrossTable N).map qbarComplexEmbedding
  let square (x : Dom 0) (y : Dom 1) := ‖A x y‖^2
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  let policy (x y : Fin 2) := x = 0 ∧ y = 1
  let normTable : Matrix (Fin (l+r)) (Fin (l+r)) E.K := fun x y =>
    M forward x y * M conjugate x y
  let M₁ := appendOne M normTable
  let B₁ := appendOne B policy
  let selected := Fin.last b
  have copiedTag : B₁ (base.castAdd 1) 0 1 := by
    change appendOne B policy (base.castAdd 1) 0 1
    rwa [appendOne_old]
  have pairTag : B₁ selected 0 1 := by
    rw [show B₁ selected = policy from appendOne_aux _ _]
    exact ⟨rfl,rfl⟩
  let paid := access.comp (appendParallelProductStructuredFiniteQuery
    E.planarHomBasis M U Dom B emptyPolicies policy forward conjugate
    (by rintro s t ⟨rfl,rfl⟩; exact ⟨forwardTag,conjugateTag⟩))
  have read (x : Dom 0) (y : Dom 1) :
      E.complexEmbedding (M₁ selected x.val y.val) = (square x y : ℂ) := by
    rw [show M₁ selected = normTable from appendOne_aux _ _]
    change qbarComplexEmbedding (E.intoQbar (M forward x.val y.val * M conjugate x.val y.val)) = _
    simp only [map_mul, forwardRead, conjugateRead, SymPlGH.Statement.qbarConj_embed]
    change A x y * star (A x y) = _
    simpa only [square, Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' (A x y)
  have squarePos (x : Dom 0) (y : Dom 1) : 0 < square x y := by
    apply pow_pos (norm_pos_iff.mpr _)
    change qbarComplexEmbedding
      (F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar)) ≠ 0
    exact (map_ne_zero qbarComplexEmbedding).mpr
      (mul_ne_zero ((map_ne_zero F.intoQbar).mpr (D.nativeTable_zeroFree zeroFree x y)) (N (x,y)).ne_zero)
  have twin (x x' : Dom 0) (y y' : Dom 1) (sameX : D.NativeTwins 0 x x')
      (sameY : D.NativeTwins 1 y y') : square x y = square x' y' := by
    obtain ⟨α,finiteα,row,_⟩ := D.nativeTable_twinResponse 0 x x' sameX
    obtain ⟨β,finiteβ,_,col⟩ := D.nativeTable_twinResponse 1 y y' sameY
    change ‖qbarComplexEmbedding (F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar))‖^2 =
      ‖qbarComplexEmbedding (F.intoQbar (D.nativeTable x'.val y'.val) * (N (x',y') : Qbar))‖^2
    have normα : ‖qbarComplexEmbedding (F.intoQbar α)‖ = 1 := norm_torsion_image finiteα
    have normβ : ‖qbarComplexEmbedding (F.intoQbar β)‖ = 1 := norm_torsion_image finiteβ
    first | rw [row, col, relations.twin_constant D sameX sameY] | (rw [row]; dsimp only; rw [col, relations.twin_constant D sameX sameY])
    simp only [map_mul,norm_mul,normα,normβ,one_mul]
  obtain ⟨row, col⟩ := D.positiveCaps_constant_of_paidCross reduced zeroFree notHard E lift.toRingHom
    M₁ U B₁ emptyPolicies (base.castAdd 1) selected liftRead
    ((appendOne_old _ _ _).trans baseRead) copiedTag pairTag paid square squarePos read twin
  let x₀ : Dom 0 := Classical.choice inferInstance
  let y₀ : Dom 1 := Classical.choice inferInstance
  constructor
  · refine ⟨∑ y, square x₀ y, Finset.sum_pos (fun y _ => squarePos x₀ y) Finset.univ_nonempty, fun x => ?_⟩
    change (A * Aᴴ) x x = _
    rw [← row x x₀, Complex.ofReal_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun y _ => by
      simpa only [square, Complex.ofReal_pow, Matrix.conjTranspose_apply, starRingEnd_apply]
        using Complex.mul_conj' (A x y))
  · refine ⟨∑ x, square x y₀, Finset.sum_pos (fun x _ => squarePos x y₀) Finset.univ_nonempty, fun y => ?_⟩
    change (Aᴴ * A) y y = _
    rw [← col y y₀, Complex.ofReal_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun x _ => by
      simpa only [square, Complex.ofReal_pow, Matrix.conjTranspose_apply, starRingEnd_apply]
        using (mul_comm _ _).trans (Complex.mul_conj' (A x y)))

end SymPlGH.TwoSorted.TwinPhaseCompletionData
