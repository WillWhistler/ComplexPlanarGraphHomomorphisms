module

public import SymPlGH.Problem.PhasedBlockTwinResponse
public import SymPlGH.Problem.TwoSorted.TwoSortedCrossDomainQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinMeasure
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.Nonplanar.NonplanarRowRays

/-!
# Native data of a reduced phased core

The intrinsic domains are the two original shores. Proportional
rows of the expanded block are precisely the physical class fibres
when the core has distinct proportional-row classes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.FixedRealRootRestrictions

variable {F : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d)

/-- The one binary table of the original native typed language. -/
abbrev nativeTable : Fin (l + r) → Fin (l + r) → F.K :=
  D.originalPresentation.symmetricBlockPresentation.interaction.table

/-- Equality of the represented physical twin classes at a shore. -/
def NativeTwins (tag : Fin 2) (x y : crossDomains l r tag) : Prop :=
  phasedBlockClass D.leftClass D.rightClass x.val =
    phasedBlockClass D.leftClass D.rightClass y.val

private theorem left_finite_order (i : Fin l) : IsOfFinOrder (D.leftPhase i) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨D.period, D.period_pos, D.leftPhase_pow i⟩

private theorem right_finite_order (j : Fin r) : IsOfFinOrder (D.rightPhase j) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨D.period, D.period_pos, D.rightPhase_pow j⟩

/-- Native twins have proportional native table rows. -/
theorem nativeTable_twinResponse (tag : Fin 2) (x y : crossDomains l r tag)
    (same : D.NativeTwins tag x y) :
    ∃ ζ : F.K, IsOfFinOrder ζ ∧
      (∀ z, D.nativeTable x.val z = ζ * D.nativeTable y.val z) ∧
      (∀ z, D.nativeTable z x.val = ζ * D.nativeTable z y.val) :=
  symmetricPhasedBlock_twinResponse D.leftClass D.rightClass D.core D.leftPhase D.rightPhase
    D.left_finite_order D.right_finite_order x.val y.val same

private theorem crossDomains_cover (x : Fin (l + r)) :
    x ∈ crossDomains l r 0 ∨ x ∈ crossDomains l r 1 := by
  cases h : colourSide x <;> simp [crossDomains, Bipartite.domains, h]

/-- A zero-free core gives a zero-free native table. -/
theorem nativeTable_zeroFree
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (x : crossDomains l r 0) (y : crossDomains l r 1) :
    D.nativeTable x.val y.val ≠ 0 := by
  obtain ⟨i, hx⟩ := finSumFinEquiv.surjective x.val
  obtain ⟨j, hy⟩ := finSumFinEquiv.surjective y.val
  have xLeft := x.property
  have yRight := y.property
  rw [← hx] at xLeft ⊢
  rw [← hy] at yRight ⊢
  rcases i with i | i
  · rcases j with j | j
    · exact False.elim (by
        change Fin.castAdd r j ∈ crossDomains l r 1 at yRight
        simp [crossDomains, Bipartite.domains] at yRight)
    · change symmetricBlock (phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase)
        (Fin.castAdd r i) (Fin.natAdd l j) ≠ 0
      rw [symmetricBlock_left_right]
      exact mul_ne_zero (mul_ne_zero (D.left_finite_order i).isUnit.ne_zero (zeroFree _ _))
        (D.right_finite_order j).isUnit.ne_zero
  · exfalso
    change Fin.natAdd l i ∈ crossDomains l r 0 at xLeft
    simp [crossDomains, Bipartite.domains] at xLeft

private theorem nativeClass_of_fullRowProportional (reduced : D.HasReducedCore)
    (x y : Fin (l + r))
    (prop : RowProportional D.originalPresentation.symmetricBlockPresentation.interaction x y) :
    phasedBlockClass D.leftClass D.rightClass x =
      phasedBlockClass D.leftClass D.rightClass y := by
  let e : Fin l ⊕ Fin r ≃ Fin (l + r) := finSumFinEquiv
  let f : Fin c ⊕ Fin d ≃ Fin (c + d) := finSumFinEquiv
  let classOf := f ∘ phasedBlockClass D.leftClass D.rightClass
  let amplitude (i : Fin (l + r)) := (e.symm i).elim D.leftPhase D.rightPhase
  have surjective : Function.Surjective classOf := by
    intro i
    obtain ⟨s, rfl⟩ := f.surjective i
    cases s with
    | inl i =>
      obtain ⟨j, hj⟩ := reduced.leftSurjective i
      exact ⟨e (Sum.inl j), by simp [classOf, phasedBlockClass, e, hj]⟩
    | inr i =>
      obtain ⟨j, hj⟩ := reduced.rightSurjective i
      exact ⟨e (Sum.inr j), by simp [classOf, phasedBlockClass, e, hj]⟩
  have nonzero (i : Fin (l + r)) : amplitude i ≠ 0 := by
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases j with j | j
    · simpa [amplitude] using (D.left_finite_order j).isUnit.ne_zero
    · simpa [amplitude] using (D.right_finite_order j).isUnit.ne_zero
  let A : SymmetricInteraction F.K (l + r) :=
    D.originalPresentation.symmetricBlockPresentation.interaction
  let N : SymmetricInteraction F.K (c + d) :=
    D.completedPresentation.symmetricBlockPresentation.interaction
  have entry (i j : Fin (l + r)) :
      A.table i j = amplitude i * N.table (classOf i) (classOf j) * amplitude j := by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i <;> cases j <;>
      simp [A, N, classOf, phasedBlockClass, amplitude, e, f, Presentation.symmetricBlockPresentation,
        originalPresentation, completedPresentation, phasedPresentation, phasedBlock,
        mul_assoc, mul_left_comm, mul_comm]
  exact f.injective (reduced.reduced _ _
    ((rowProportional_iff_of_amplitudeExpansion A N classOf surjective amplitude nonzero entry x y).mp prop))

/-- The row test on the two intrinsic domains determines the
original left-twin class. The only full-table entries omitted by the
restriction are the same-shore zeros. -/
theorem nativeTwins_of_proportionalRows
    [Nonempty (crossDomains l r 1)] (reduced : D.HasReducedCore)
    (zeroFree : ∀ i j, D.core i j ≠ 0) (x y : crossDomains l r 0)
    (related : FlatRowsProportional
      (fun (i : crossDomains l r 0) (j : crossDomains l r 1) =>
        F.complexEmbedding (D.nativeTable i.val j.val)) x y) :
    D.NativeTwins 0 x y := by
  obtain ⟨ζ, live, reads⟩ := related
  let j : crossDomains l r 1 := Classical.choice inferInstance
  obtain ⟨a, aLive, scale⟩ := SymPlGH.Problem.proportional_reflect_complexEmbedding
    F.complexEmbedding (fun z : crossDomains l r 1 => D.nativeTable x.val z.val)
    (fun z => D.nativeTable y.val z.val) j (D.nativeTable_zeroFree zeroFree y j) ζ live reads
  apply D.nativeClass_of_fullRowProportional reduced x.val y.val
  refine ⟨a, aLive, fun z => ?_⟩
  rcases crossDomains_cover z with left | right
  · change colourSide z = false at left
    have same (i : crossDomains l r 0) : colourSide i.val = colourSide z :=
      (show colourSide i.val = false from i.property).trans left.symm
    change D.nativeTable x.val z = a * D.nativeTable y.val z
    rw [show D.nativeTable x.val z = 0 from
      symmetricBlock_zero_of_sameSide D.originalPresentation.block _ _ (same x),
      show D.nativeTable y.val z = 0 from
        symmetricBlock_zero_of_sameSide D.originalPresentation.block _ _ (same y), mul_zero]
  · exact scale ⟨z, right⟩

/-- The column test gives the original right-twin class. -/
theorem nativeTwins_of_proportionalColumns
    [Nonempty (crossDomains l r 0)] (reduced : D.HasReducedCore)
    (zeroFree : ∀ i j, D.core i j ≠ 0) (x y : crossDomains l r 1)
    (related : FlatRowsProportional
      (fun (i : crossDomains l r 1) (j : crossDomains l r 0) =>
        F.complexEmbedding (D.nativeTable j.val i.val)) x y) :
    D.NativeTwins 1 x y := by
  obtain ⟨ζ, live, reads⟩ := related
  let j : crossDomains l r 0 := Classical.choice inferInstance
  obtain ⟨a, aLive, scale⟩ := SymPlGH.Problem.proportional_reflect_complexEmbedding
    F.complexEmbedding (fun z : crossDomains l r 0 => D.nativeTable z.val x.val)
    (fun z => D.nativeTable z.val y.val) j (D.nativeTable_zeroFree zeroFree j y) ζ live reads
  apply D.nativeClass_of_fullRowProportional reduced x.val y.val
  refine ⟨a, aLive, fun z => ?_⟩
  change D.nativeTable x.val z = a * D.nativeTable y.val z
  rcases crossDomains_cover z with left | right
  · exact (D.originalPresentation.symmetricBlockPresentation.interaction.symmetric x.val z).trans
      ((scale ⟨z, left⟩).trans
        (congrArg (a * ·) (D.originalPresentation.symmetricBlockPresentation.interaction.symmetric z y.val)))
  · change colourSide z = true at right
    have same (i : crossDomains l r 1) : colourSide i.val = colourSide z :=
      (show colourSide i.val = true from i.property).trans right.symm
    rw [show D.nativeTable x.val z = 0 from
      symmetricBlock_zero_of_sameSide D.originalPresentation.block _ _ (same x),
      show D.nativeTable y.val z = 0 from
        symmetricBlock_zero_of_sameSide D.originalPresentation.block _ _ (same y), mul_zero]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
