module

public import SymPlGH.Problem.Native.NativeOwnerBankChart
public import SymPlGH.Problem.Marked.MarkedOwnerNaturality

/-!
# The placed passages and vacuum of a fixed bank entry

The same current projection is used in both passages and in
the vacuum. The original source crossing selects the opposite
passage, with no choice of an unrelated carrier or chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed}
  (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Atom" => Fin C.split.blockCount
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

/-- The morphisms of an occupied bank entry on the original
same-shore and other-shore host cuts. -/
structure PlacedBankEntry
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label) (source : Source) where
  own : (D.labelChart x).1 ⊗ (hostChart D.control).1 ⟶
      (hostChart D.control).1 ⊗ (D.labelChart x).1
  ownRead :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    ((D.labelChart x).2.tensor (hostChart D.control).2).read
      ((hostChart D.control).2.tensor (D.labelChart x).2) own =
      (checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J)ᴴ
  opposite : (D.labelChart x).1 ⊗ (hostChart probe).1 ⟶
      (hostChart probe).1 ⊗ (D.labelChart x).1
  oppositeRead :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    let S := checkerboardSourceCrossing source.matrix
    ((D.labelChart x).2.tensor (hostChart probe).2).read
      ((hostChart probe).2.tensor (D.labelChart x).2) opposite =
      (restrictProbePassage J (mixedProbePassage S S))ᴴ
  vacuum : 𝟙_ E ⟶ (D.labelChart x).1
  vacuumRead :
    (Chart.unit (R := R) (embed := embed)).read (D.labelChart x).2 vacuum = Chart.vacuumColumn D.root

variable [Nonempty I]

/-- Construct the three marked morphisms of an occupied
source-one bank entry from its original resources. -/
theorem exists_placedBankEntry
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label) (source : Source) :
    Nonempty (D.PlacedBankEntry probe x source) := by
  let M := x.selected
  let J := C.carriedAtomProbeChart M.representative D.root
  let P := checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
  have marked : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 :=
    (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root marked M
  obtain ⟨G,s,readG⟩ := C.exists_markedBankOwnPassage D.control M
  obtain ⟨f,ownRead⟩ := exists_placedOccupiedPassage M D.control Pᴴ G s readG
  obtain ⟨old,chart,passage,_⟩ := C.exists_bankCurrent_asOldPassage D.control probe.complete
    D.finiteHost D.finiteSite D.size D.sizeLive D.sizes D.average M p atoms source source
    probe.wire probe.wireScale (MarkedCheckerboardWrapper.table_map_encoderControlWire probe)
  have readOld := old.passageRead
  rw [chart] at readOld
  obtain ⟨g,oppRead⟩ := exists_placedOccupiedPassage M probe old.passage old.placed old.passageScale readOld
  obtain ⟨v,vac⟩ := D.exists_placedOccupiedVacuum x
  exact ⟨{
    own := f
    ownRead := ownRead
    opposite := g
    oppositeRead := oppRead.trans passage
    vacuum := v
    vacuumRead := vac }⟩

/-- One fixed choice of each actual entry for the bank. -/
def placedBankEntry (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label) (source : Source) : D.PlacedBankEntry probe x source :=
  Classical.choice (D.exists_placedBankEntry probe x source)

end SymPlGH.TwoSorted.NativeBankShoreData
