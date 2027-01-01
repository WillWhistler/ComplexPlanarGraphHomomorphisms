module

public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Core.MixedProbeTransportRestriction
public import SymPlGH.Problem.Native.NativeFullRankOutputCurrent
public import SymPlGH.Problem.Native.NativeCarriedVacuumTransport

/-!
# Restrict the native two-rail cable to the transported current

The native channel supplies the occupied output chart. The
whole raw cable and its adjoint restrict to the two charted
carriers. The physical unit law keeps the exact marked atom.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Coordinates

variable {I D G : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Fintype G]

/-- Read the whole original transport equation in its exact
physical blocks. Every input current column is kept. -/
theorem oldCarrierCurrentSlide_blocks
    (A : Matrix (I × D) (D × I) ℂ)
    (J K : Matrix (I × I) G ℂ) (beta : Matrix (G × D) (D × G) ℂ)
    (slide : mixedProbePassage A (oppositeProbePassage A) * ((1 : Matrix D D ℂ) ⊗ₖ J) =
      (K ⊗ₖ (1 : Matrix D D ℂ)) * beta)
    (z w : I) (a : G) :
    (∑ g, K (z,w) g • beta.submatrix (fun x => (g,x)) (fun y => (y,a))) =
      ∑ i, ∑ j, J (i,j) a • (oldCarrierPassageBlock A w j * oldCarrierPassageBlock A z i) := by
  let W := mixedProbePassage A (oppositeProbePassage A)
  ext x y
  have left : ((K ⊗ₖ (1 : Matrix D D ℂ)) * beta) ((z,w),x) (y,a) =
      ∑ g, K (z,w) g * beta (g,x) (y,a) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have right : (W * ((1 : Matrix D D ℂ) ⊗ₖ J)) ((z,w),x) (y,a) =
      ∑ i, ∑ j, J (i,j) a * (oldCarrierPassageBlock A w j * oldCarrierPassageBlock A z i) x y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Fintype.sum_prod_type, W, oldCarrierTwoRail_apply, mul_comm]
  have entry := (congrArg (fun E : Matrix ((I × I) × D) (D × G) ℂ => E ((z,w),x) (y,a)) slide).symm
  change ((K ⊗ₖ (1 : Matrix D D ℂ)) * beta) ((z,w),x) (y,a) =
    (W * ((1 : Matrix D D ℂ) ⊗ₖ J)) ((z,w),x) (y,a) at entry
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, left, right] using entry

variable [DecidableEq G]

/-- Reading the transported marked column at one physical
entry gives a scalar times the whole old-carrier identity. -/
theorem oldCarrierCurrentVacuum_blocks
    (A : Matrix (I × D) (D × I) ℂ)
    (J K : Matrix (I × I) G ℂ) (beta : Matrix (G × D) (D × G) ℂ)
    (slide : mixedProbePassage A (oppositeProbePassage A) * ((1 : Matrix D D ℂ) ⊗ₖ J) =
      (K ⊗ₖ (1 : Matrix D D ℂ)) * beta)
    (a : G)
    (vac : beta * cornerRegisterEmbedding (sourceVacuum (X := D) a) =
      cornerRegisterEmbedding (targetVacuum (X := D) a))
    (z w : I) :
    (∑ i, ∑ j, J (i,j) a • (oldCarrierPassageBlock A w j * oldCarrierPassageBlock A z i)) =
      K (z,w) a • (1 : Matrix D D ℂ) := by
  have atBlock (g : G) : beta.submatrix (fun x => (g,x)) (fun y => (y,a)) =
      if g = a then 1 else 0 := by
    ext x y
    have h := congrArg (fun M : Matrix (G × D) D ℂ => M (g,x) y) vac
    change (∑ p : D × G, beta (g,x) p * (if p = (y,a) then 1 else 0)) =
      (if (g,x) = (a,y) then 1 else 0) at h
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    by_cases equal : g = a
    · simpa only [Matrix.submatrix_apply, equal, ite_true, Matrix.one_apply, Prod.mk.injEq, true_and] using h
    · simpa only [Matrix.submatrix_apply, equal, ite_false, Matrix.zero_apply, Prod.mk.injEq, false_and]
        using h
  rw [← oldCarrierCurrentSlide_blocks A J K beta slide z w a]
  simp only [atBlock, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Coordinates

namespace NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "η" => (1 : I → ℂ)

/-- Read the two exact charted restrictions of the native twirl
and preserve the marked vacuum on the whole old carrier. -/
theorem exists_nativeWholeCarrierRestriction
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (root : Atom) (line : ∀ a, C.split.codeAtom a *ᵥ η = if a = root then η else 0)
    (A : Matrix (I × D) (D × I) ℂ)
    (rows : ∀ z, ∑ i, oldCarrierPassageBlock A z i = 1)
    (columns : ∀ i, ∑ z, oldCarrierPassageBlock A z i = 1)
    (U : Matrix (I × I) Z ℂ) (V : Matrix I I ℂ)
    (vIso : Vᴴ*V = 1) (vCoiso : V*Vᴴ = 1) (vUnit : V *ᵥ η = η)
    (source : ∀ x, x ∈ krausColumnSpan U ↔ ∃ s, C.carriedAtomProbeChart V root *ᵥ s = x)
    {mass : ℕ} (positive : 0 < mass)
    (outputRank : (krausColumnFactor (mixedProbeFactor A (oppositeProbePassage A) U)).rank =
      C.split.blockCount)
    (placed : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (mixedProbeFactor A (oppositeProbePassage A) U) mass))
    (mate : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (mixedProbeFactor A (oppositeProbePassage A) U) mass)ᴴ)
    (iso : (mixedProbePassage A (oppositeProbePassage A))ᴴ * mixedProbePassage A (oppositeProbePassage A) = 1)
    (image : (mixedProbePassage A (oppositeProbePassage A) *ᵥ ·) ''
        (probeCurrent (D := D) (krausColumnSpan U) : Set (D × (I × I) → ℂ)) =
          {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan (mixedProbeFactor A (oppositeProbePassage A) U)}) :
    ∃ W : Matrix I I ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧ W *ᵥ η = η ∧
      (∃ p : Equiv.Perm Atom, ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) ∧
      NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel W) ∧
      (∀ x, x ∈ krausColumnSpan (mixedProbeFactor A (oppositeProbePassage A) U) ↔
        ∃ s, C.carriedAtomProbeChart W root *ᵥ s = x) ∧
      ∃ beta : Matrix (Atom × D) (D × Atom) ℂ,
        let J := C.carriedAtomProbeChart V root
        let K := C.carriedAtomProbeChart W root
        let cable := mixedProbePassage A (oppositeProbePassage A)
        cable * ((1 : Matrix D D ℂ) ⊗ₖ J) = (K ⊗ₖ (1 : Matrix D D ℂ)) * beta ∧
          betaᴴ * beta = 1 ∧ beta * betaᴴ = 1 ∧
          cableᴴ * (K ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ J) * betaᴴ ∧
          beta * cornerRegisterEmbedding (sourceVacuum (X := D) root) =
            cornerRegisterEmbedding (targetVacuum (X := D) root) := by
  let cable := mixedProbePassage A (oppositeProbePassage A)
  obtain ⟨W,wIso,wCoiso,wUnit,p,actual,target⟩ :=
    C.exists_nativeFullRankOutputCurrent complete finite root _ outputRank positive placed mate
  let J := C.carriedAtomProbeChart V root
  let K := C.carriedAtomProbeChart W root
  let beta := restrictBetweenCurrentCharts J K cable
  obtain ⟨slide,bIso,bCoiso,inverse⟩ :=
    restrictBetweenCurrentCharts_of_mixedImage A (oppositeProbePassage A) J K
      (C.carriedAtomProbeChart_isometry V vIso vCoiso root)
      (C.carriedAtomProbeChart_isometry W wIso wCoiso root) _ _ source target iso image
  have vac := C.carriedCurrent_transportVacuum root V W vUnit wUnit line
    (oldCarrierPassageBlock A) rows columns beta bIso (Classical.choice ‹Nonempty I›)
    (fun w => oldCarrierCurrentSlide_blocks A J K beta slide _ w root)
  exact ⟨W,wIso,wCoiso,wUnit,p,actual,target,beta,slide,bIso,bCoiso,inverse,vac⟩

end NativeUniformCodeModel
end SymPlGH.TwoSorted
