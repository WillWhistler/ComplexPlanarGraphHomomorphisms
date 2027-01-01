module

public import SymPlGH.Core.CurrentTransportSupport
public import SymPlGH.Problem.Native.NativeWholeCarrierRestriction
public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts

/-!
# Components of the transported native current

The output vacuum is the averaged trace of the transported
input vacuum. Its zero entries annihilate every output Kraus
column. The based output unitary therefore permutes the
physical components in the original common code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.Core
open SymPlGH.ChannelProjection (entries)
open scoped Matrix ComplexOrder Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom
local notation "η" => (1 : I → ℂ)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem commute_uniformAtom_of_permutation
    (root : Atom) (line : ∀ a, A₀ a *ᵥ η = if a = root then η else 0)
    (W : Matrix I I ℂ) (iso : Wᴴ * W = 1) (unit : W *ᵥ η = η)
    (p : Equiv.Perm Atom) (permutes : ∀ a, W * A₀ a * Wᴴ = A₀ (p a)) :
    Commute W (A₀ root) := by
  have dual : Wᴴ *ᵥ η = η := by
    calc
      _ = Wᴴ *ᵥ (W *ᵥ η) := by rw [unit]
      _ = _ := by rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have marks : A₀ (p root) *ᵥ η = η := by
    rw [← permutes root, ← Matrix.mulVec_mulVec, dual, ← Matrix.mulVec_mulVec, line, ite_eq_left rfl, unit]
  have same : p root = root := by
    by_contra off
    rw [line, ite_eq_right off] at marks
    exact zero_ne_one (congrFun marks (Classical.choice ‹Nonempty I›))
  change W * A₀ root = A₀ root * W
  calc
    _ = (W * A₀ root * Wᴴ) * W := by rw [Matrix.mul_assoc (W * A₀ root), iso, Matrix.mul_one]
    _ = _ := by rw [permutes root,same]

/-- An exact two-rail comparison of based current charts sends
the physical components by a permutation. The input vacuum
supports the input Kraus span, and the output chart columns
are the original columns of the full-rank twirl's span. -/
theorem transportedCurrent_components
    (root : Atom) (line : ∀ a, A₀ a *ᵥ η = if a = root then η else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (MarkedRectangularOperator.neutralChannelWord side)).Finite)
    (A : Matrix (I × D) (D × I) ℂ)
    (hermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (idempotent : ∀ z i, IsIdempotentElem (oldCarrierPassageBlock A z i))
    (U : Matrix (I × I) Z ℂ) (V W : Matrix I I ℂ)
    (wIso : Wᴴ*W=1) (wUnit : W *ᵥ η = η)
    (p : Equiv.Perm Atom) (permutes : ∀ a, W * A₀ a * Wᴴ = A₀ (p a))
    (beta : Matrix (Atom × D) (D × Atom) ℂ)
    (nonnegative : ∀ i j, 0 ≤ C.carriedAtomProbeChart V root (i,j) root)
    (source : ∀ v ∈ krausColumnSpan U, ∀ i j, C.carriedAtomProbeChart V root (i,j) root = 0 → v (i,j) = 0)
    (target : ∀ a, (C.carriedAtomProbeChart W root).col a ∈
      krausColumnSpan (mixedProbeFactor A (oppositeProbePassage A) U))
    (slide : mixedProbePassage A (oppositeProbePassage A) *
        ((1 : Matrix D D ℂ) ⊗ₖ C.carriedAtomProbeChart V root) =
      (C.carriedAtomProbeChart W root ⊗ₖ (1 : Matrix D D ℂ)) * beta)
    (vac : beta * cornerRegisterEmbedding (sourceVacuum (X := D) root) =
      cornerRegisterEmbedding (targetVacuum (X := D) root)) :
    ∃ (classes : Setoid I) (size : ℕ) (π : Equiv.Perm (Quotient classes)),
      0 < size ∧ (∀ i, (matrixAverageClass classes i).card = size) ∧
      A₀ root = (matrixClassAverage classes).map Complex.ofReal ∧
      ∀ i j, Quotient.mk classes i ≠ π (Quotient.mk classes j) → W i j = 0 := by
  let J := C.carriedAtomProbeChart V root
  let K := C.carriedAtomProbeChart W root
  let M : Matrix I I ℂ := fun i j => J (i,j) root
  let N : Matrix I I ℂ := fun i j => K (i,j) root
  obtain ⟨nNonnegative,products⟩ := transported_vacuum_support (oldCarrierPassageBlock A)
    hermitian idempotent M N nonnegative
    (fun z w => oldCarrierCurrentVacuum_blocks A J K beta slide root vac z w)
  let B := W * A₀ root
  let α := C.codeAtomLength root
  have αNonnegative : 0 ≤ α := Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  have read (z w : I) : B z w = α * N z w :=
    congrFun (C.carriedAtomProbeChart_scaled W root root) (z,w)
  have supported (z w : I) (zero : B z w = 0) : W z w = 0 := by
    have nZero : N z w = 0 := (mul_eq_zero.mp ((read z w).symm.trans zero)).resolve_left
      (C.atomChartLength_live root)
    have coefficient (a : Atom) : (W * A₀ a) z w = 0 := by
      have vanishes := mixedProbeKrausSpan_zero_at A U M source z w
        (fun i j => products z w i j nZero) _ (target a)
      have scaled := congrFun (C.carriedAtomProbeChart_scaled W root a) (z,w)
      change (W * A₀ a) z w = α * K (z,w) a at scaled
      rw [scaled,show K (z,w) a = 0 from vanishes,mul_zero]
    have writeW : W = ∑ a, W * A₀ a := by rw [← Matrix.mul_sum, C.split.codeAtom_sum, Matrix.mul_one]
    rw [writeW,Matrix.sum_apply]
    simp only [coefficient,Finset.sum_const_zero]
  have e : B * A₀ root = W * A₀ root := by
    change (W * A₀ root) * A₀ root = _
    rw [Matrix.mul_assoc, C.split.codeAtom_mul, ite_eq_left rfl]
  exact C.exists_nativeComponentPermutation root line typed complete finite W B wIso
    (C.commute_uniformAtom_of_permutation root line W wIso wUnit p permutes) e
    (fun z w => (read z w).symm ▸ mul_nonneg αNonnegative (nNonnegative z w)) supported

end SymPlGH.TwoSorted.NativeUniformCodeModel
