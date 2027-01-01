module

public import SymPlGH.Problem.Native.NativeOwnerBankChart

/-!
# The identity label in each original source-one bank
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Id" => (1 : Matrix I I ℂ)

/-- The original common code is a genuinely placed identity
current with the original component and chart numbering. -/
theorem exists_identityBankPlacement :
    ∃ M : NativeBasedCurrentPlacement C D.root D.classes, M.representative = Id := by
  let A := C.split.codeAtom
  have factor : leftKrausFactor Id (C.codeAtomMatrix.submatrix Prod.swap id) =
      checkerboardCodeAtomFactor A := by
    ext ⟨i,j⟩ a
    change (Id * A a) j i = A a j i
    rw [Matrix.one_mul]
  have channel : C.carriedCurrentChannel Id = C.expectation := by
    unfold NativeUniformCodeModel.carriedCurrentChannel
    rw [factor]
    exact (C.split.normalizedGramChannel_codeAtoms C.oneMultiplicity).symm
  have chart : C.carriedAtomProbeChart Id D.root = C.codeAtomProbeChart D.root := by
    ext ⟨i,j⟩ a
    rw [C.carriedAtomProbeChart_entry,Matrix.one_mul]
    rfl
  obtain ⟨G,s,live,read⟩ := C.exists_nativeCodeAtomProbeIdentity D.control.complete D.root
  refine ⟨{ representative := Id
            iso := by simp
            coiso := by simp
            unit := Matrix.one_mulVec _
            componentPermutation := Equiv.refl _
            components := ?_
            channel := channel.symm ▸ C.member.1
            projector := G
            projectorScale := Units.mk0 s live
            projectorRead := ?_ },rfl⟩
  · intro i j separate
    exact Matrix.one_apply_ne (fun same => separate (by cases same; rfl))
  · rw [NativeUniformCodeModel.physicalCarriedAtomChart,chart]
    exact read

/-- The identity sits in the same bank that indexes all owner
slots. No separate collection of empty-shore cuts is required. -/
def identityBankLabel : D.Label :=
  ActualCurrentBank.label (Classical.choose D.exists_identityBankPlacement)

end SymPlGH.TwoSorted.NativeBankShoreData
