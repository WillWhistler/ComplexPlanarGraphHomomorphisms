module

public import SymPlGH.Problem.Paid.PaidDressedGramCoefficient
public import SymPlGH.Problem.Paid.PaidOrderedCrossProduct
public import SymPlGH.Problem.Native.NativePhaseCycleUniform
public import SymPlGH.Problem.Public.PublicGramAnchor
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Core.GramComponentTopProjector
public import SymPlGH.Core.GramComponentReindex

/-!
# The physical top projection of a dressed interaction

Use the placed dressed edge as the single cross label of an
exact public block. Numbering the physical colours and applying
the paid Gram anchor gives a zero-free projection in the original
typed domains.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

abbrev FieldBits_dressedTopGramAnchor (E : ExactFieldPresentation) := (numberFieldEncoding E.planarHomBasis).toFinEncoding

set_option backward.isDefEq.respectTransparency false in
/-- The dressed cross table, with its original two physical shores,
reduces to the original public problem over the exact field extension. -/
theorem exists_dressedCrossPublicQuery
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N) :
    ∃ (P : SymPlGH.TwoSorted.Presentation l r),
      (∀ i j, P.field.intoQbar (P.block i j) =
        D.dressedCrossTable N (leftDomainEquiv l r i) (rightDomainEquiv l r j)) ∧
      Nonempty (StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (FieldBits_dressedTopGramAnchor P.field) (FieldBits_dressedTopGramAnchor F) (value P.symmetricBlockPresentation)
        (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨E,_,b,M,B,_,forward,_,_,_,_,_,placed,_,_,read,_,_,⟨access⟩⟩ :=
    D.exists_paidDressedCrossAdjoint N relations
  let block (i : Fin l) (j : Fin r) := M forward (Fin.castAdd r i) (Fin.natAdd l j)
  have placeWord (label : Fin b) (mem : label ∈ [forward]) : B label 0 1 := by
    rw [List.mem_singleton.mp mem]
    exact placed
  have readWord (i : Fin l) (j : Fin r) :
      wordMatrices (fun _ : Fin 1 => [forward]) M 0 (Fin.castAdd r i) (Fin.natAdd l j) = block i j := by
    simp [wordMatrices,block]
  let query := orderedCrossWordToPublicFiniteQuery E block M B [forward] placeWord readWord access
  refine ⟨unmarkedPresentation E block, fun i j => ?_,⟨query.recodeValues
    (ghPublicAnswerReader E) (Program.identity (FieldBits_dressedTopGramAnchor F))
    (ghPublicAnswerReader_run E) (fun _ => rfl)⟩⟩
  exact read (leftDomainEquiv l r i) (rightDomainEquiv l r j)

private theorem reindex_transport_projector {X I : Type} [Fintype X] {H H' : Matrix X X ℂ}
    (C : GramComponentRowSumChart H I) (eq : H = H') :
    (eq ▸ C : GramComponentRowSumChart H' I).weightedTopProjection = C.weightedTopProjection := by
  subst H'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The physical top projection times the dressed interaction has
no zeros. The right Gram chart of each restricted source block is
supplied by the costed public restriction theorem. -/
theorem dressedLeftTopProjection_zeroFree [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {I : Type} [Fintype I]
    (C : GramComponentPhaseChart
      ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) I) :
    ∀ (x : Dom 0) (y : Dom 1),
      (C.componentTopProjection * (D.dressedCrossTable N).map qbarComplexEmbedding) x y ≠ 0 := by
  obtain ⟨P,read,⟨query⟩⟩ := D.exists_dressedCrossPublicQuery N relations
  have localNotHard := notTuringHard_of_publicFiniteQuery P.symmetricBlockPresentation
    D.originalPresentation.symmetricBlockPresentation query notHard
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  let _ : Nonempty (Fin r) := ⟨f.symm (Classical.choice inferInstance)⟩
  have blockLive (i : Fin l) (j : Fin r) : P.block i j ≠ 0 := by
    apply (map_ne_zero P.field.intoQbar).mp
    rw [read]
    change F.intoQbar (D.nativeTable (e i).val (f j).val) * (N (e i,f j) : Qbar) ≠ 0
    exact mul_ne_zero ((map_ne_zero F.intoQbar).mpr (D.nativeTable_zeroFree zeroFree (e i) (f j)))
      (Units.ne_zero _)
  let A := (D.dressedCrossTable N).map qbarComplexEmbedding
  have matrixRead : A.submatrix e f = P.complexMatrix := by
    ext i j
    exact congrArg qbarComplexEmbedding (read i j).symm
  let G := (D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding
  have Gread : G = A * Aᴴ := by
    change ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) = _
    rw [Matrix.map_mul, exactCrossAdjoint_complex]
  have shoreRead : G.submatrix e e = P.complexMatrix * P.complexMatrixᴴ := by
    rw [Gread, ← Matrix.submatrix_mul_equiv A Aᴴ e f e, ← Matrix.conjTranspose_submatrix,matrixRead]
  let C' : GramComponentRowSumChart (P.complexMatrix * P.complexMatrixᴴ) I :=
    shoreRead ▸ C.rowSumChart.reindex e
  have projector : C'.weightedTopProjection = C.componentTopProjection.submatrix e e := by
    calc
      _ = (C.rowSumChart.reindex e).weightedTopProjection := reindex_transport_projector _ shoreRead
      _ = _ := (C.rowSumChart.reindex_weightedTopProjection e).trans
        (congrArg (fun P : Matrix (Dom 0) (Dom 0) ℂ => P.submatrix e e)
          C.componentTopProjection_eq_weighted.symm)
  have projected : C'.weightedTopProjection * P.complexMatrix =
      (C.componentTopProjection * A).submatrix e f := by
    rw [projector, ← matrixRead, Matrix.submatrix_mul_equiv]
  have anchor := publicZeroFreeBlock_leftAnchor P blockLive localNotHard C'
  rw [projected] at anchor
  intro x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := f.surjective y
  exact anchor i j

end SymPlGH.TwoSorted.TwinPhaseCompletionData
