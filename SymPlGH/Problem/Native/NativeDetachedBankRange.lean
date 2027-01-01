module

public import SymPlGH.Problem.Native.NativeCurrentContainment
public import SymPlGH.Problem.Native.NativeFilledReaderCurrent
public import SymPlGH.Core.TransparentFilledSourceCube

/-!
# The original filled reader identifies its bank label

The original Kraus columns recover the unitary representative
through the coisometric coefficient rows. A candidate projector
fixes the original reader precisely at its saturated current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent

open SymPlGH SymPlGH.CopyPartition SymPlGH.Core Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} (F : D.FilledReaderCurrent pass ψ)

private def entryCoordinates : Matrix I I ℂ →ₗ[ℂ] ((I × I) → ℂ) where
  toFun := entries
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Each original reader column belongs to the range of its
occupied bank entry. -/
theorem kraus_mem_occupiedRange (u : X) : entries (filledReaderKraus pass ψ u) ∈ F.placed.occupiedRange := by
  classical
  let W := F.placed.representative
  let S := F.placed.occupiedRange.comap (entryCoordinates (I := I))
  change filledReaderKraus pass ψ u ∈ S
  rw [F.reader]
  apply S.sum_mem
  intro a _
  apply S.smul_mem
  change entries (W * F.individual.codeAtom a) ∈ F.placed.occupiedRange
  apply (F.placed.mem_occupiedRange_iff _).mpr
  refine ⟨fun g => if F.commonOwner g = a then 1 else 0,?_⟩
  rw [F.individualAtom,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases owner : F.commonOwner g = a <;> simp [owner,W]

private theorem representative_mem_of_kraus_mem (S : Submodule ℂ ((I × I) → ℂ))
    (contains : ∀ u, entries (filledReaderKraus pass ψ u) ∈ S) :
    entries F.placed.representative ∈ S := by
  let T := S.comap (entryCoordinates (I := I))
  let W := F.placed.representative
  have basis (a : Fin F.individual.blockCount) : W * F.individual.codeAtom a ∈ T := by
    rw [← readerSpatial_recover F.individual.codeAtom W F.coefficient F.coefficientCoiso
      (filledReaderKraus pass ψ) F.reader a]
    exact T.sum_mem fun u _ => T.smul_mem _ (contains u)
  have expansion : W = ∑ a, W * F.individual.codeAtom a := by
    rw [← Matrix.mul_sum,F.individual.codeAtom_sum,Matrix.mul_one]
  change W ∈ T
  rw [expansion]
  exact T.sum_mem (fun a _ => basis a)

/-- A fixed candidate passes the exact reader test if and only
if it is the original saturated label. -/
theorem occupiedProjector_fixes_iff_label (b : D.Label) :
    b.selected.occupiedProjector * filledReaderMap pass ψ = filledReaderMap pass ψ ↔
      b = ActualCurrentBank.label F.placed := by
  let M := b.selected
  let A := filledReaderMap pass ψ
  have columns : M.occupiedProjector * A = A ↔
      ∀ u, entries (filledReaderKraus pass ψ u) ∈ M.occupiedRange := by
    constructor
    · intro fixed u
      have col := congrArg (fun N : Matrix (I × I) X ℂ => N.col u) fixed
      rw [Matrix.col_mul_eq_mulVec_col] at col
      exact (M.occupiedProjector_mulVec_eq_iff _).mp col
    · intro inRange
      ext p u
      have col := (M.occupiedProjector_mulVec_eq_iff _).mpr (inRange u)
      exact congrFun col p
  change M.occupiedProjector * A = A ↔ _
  rw [columns]
  constructor
  · intro contains
    apply Subtype.ext
    change b.val = F.placed.occupiedRange
    rw [← b.selected_range]
    exact (F.placed.occupiedRange_eq_of_mem_representative M
      (F.representative_mem_of_kraus_mem M.occupiedRange contains)).symm
  · intro label
    have same : M.occupiedRange = F.placed.occupiedRange := by
      change b.selected.occupiedRange = _
      rw [b.selected_range,label]
      rfl
    intro u
    rw [same]
    exact F.kraus_mem_occupiedRange u

end SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent
