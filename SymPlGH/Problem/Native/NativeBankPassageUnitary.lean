module

public import SymPlGH.Problem.Native.NativeOwnerBankEntry

/-!
# Unitary reads of the chosen current on the two original shores
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "scale" => (Real.sqrt (Fintype.card I : ℝ) : ℂ)

omit [Nonempty I] in
private theorem fixed_line : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 :=
  (D.line D.root).trans (ite_eq_left rfl)

/-- The two own-shore lifts give both inverse equations
for the same marked current passage. -/
theorem ownBankRead_unitary (x : D.Label) :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    let S := checkerboardCurrentOppositePassage scale J
    Sᴴ * S = 1 ∧ S * Sᴴ = 1 := by
  intro J S
  let M := x.selected
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost
    D.root D.fixed_line M
  obtain ⟨rightIso,leftIso,range⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components
    D.root D.finiteSite M.representative M.iso p atoms D.classes D.size D.sizeLive D.sizes D.average
    M.componentPermutation M.components
  let F := checkerboardCurrentRightChart scale J
  let G := checkerboardCurrentLeftChart scale J
  have move : F * S = G := checkerboardCurrentOppositePassage_chart scale J rightIso range
  have iso : Sᴴ * S = 1 := by
    calc
      _ = Sᴴ * (Fᴴ * F) * S := by rw [show Fᴴ * F = 1 from rightIso,Matrix.mul_one]
      _ = (F * S)ᴴ * (F * S) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [move]; exact leftIso
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm I Atom)).mp iso⟩

/-- The paid source-one opposite cable uses both inverse equations
of the original selected restricted carrier. -/
theorem oppositeBankRead_unitary
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (source : Source) (x : D.Label) :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    let S := checkerboardSourceCrossing source.matrix
    let U := restrictProbePassage J (mixedProbePassage S S)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro J S U
  let M := x.selected
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost
    D.root D.fixed_line M
  obtain ⟨old,_,read,_⟩ := C.exists_bankCurrent_asOldPassage D.control probe.complete
    D.finiteHost D.finiteSite D.size D.sizeLive D.sizes D.average M p atoms source source
    probe.wire probe.wireScale (MarkedCheckerboardWrapper.table_map_encoderControlWire probe)
  change old.passage = Uᴴ at read
  have left := old.coiso
  have right := old.iso
  rw [read,Matrix.conjTranspose_conjTranspose] at left right
  exact ⟨left,right⟩

end SymPlGH.TwoSorted.NativeBankShoreData
