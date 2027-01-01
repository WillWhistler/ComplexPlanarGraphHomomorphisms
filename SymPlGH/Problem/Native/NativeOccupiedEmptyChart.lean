module

public import SymPlGH.Problem.Native.NativeOccupiedInversePassage
public import SymPlGH.Problem.NativeSource.NativeSourceOneEmptyPacket
public import SymPlGH.Problem.Native.NativeOccupiedStructuralRead

/-!
# The ending unit of an emitted native word

The literal empty packet occupies the scalar cut. Its two
unchanged host wires are the unit passage in occupied coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH SymPlGH.CopyPartition SymPlGH.PhysicalPassage CategoryTheory MonoidalCategory
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "C" => NativeOccupiedCut.Category R embed
local notation "Z" => (Chart.unit : Chart R embed (𝟙_ C) Unit)
local notation "Empty" => chartOf MarkedOwnerCut.empty (NativePacketCut.empty R embed)

private theorem empty_matrix : (Empty).2.matrix = (Z).matrix := by
  ext ⟨⟩ ⟨⟩
  exact (Matrix.one_apply_eq ()).symm

def includeEmpty : 𝟙_ C ⟶ (Empty).1 :=
  paidHom (A := 𝟙_ C) (B := (Empty).1) .empty .empty
    (NativePacketCut.PaidMap.identity (NativePacketCut.empty R embed))

def removeEmpty : (Empty).1 ⟶ 𝟙_ C :=
  paidHom (A := (Empty).1) (B := 𝟙_ C) .empty .empty
    (NativePacketCut.PaidMap.identity (NativePacketCut.empty R embed))

set_option backward.isDefEq.respectTransparency.types false in
theorem includeEmpty_read : (Z).read (Empty).2 includeEmpty = 1 :=
  paidHom_read (A := 𝟙_ C) (B := (Empty).1) .empty .empty
    (NativePacketCut.PaidMap.identity (NativePacketCut.empty R embed)) (Z) (Empty).2 empty_matrix.symm rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem removeEmpty_read : (Empty).2.read (Z) removeEmpty = 1 :=
  paidHom_read (A := (Empty).1) (B := 𝟙_ C) .empty .empty
    (NativePacketCut.PaidMap.identity (NativePacketCut.empty R embed)) (Empty).2 (Z) rfl empty_matrix.symm

/-- Include the original empty native packet at its scalar cut. -/
def emptyChartIso : 𝟙_ C ≅ (Empty).1 where
  hom := includeEmpty
  inv := removeEmpty
  hom_inv_id := by
    apply (Z).read_injective (Z)
    rw [Chart.read_comp _ (Empty).2,includeEmpty_read,removeEmpty_read,Chart.read_id,Matrix.one_mul]
  inv_hom_id := by
    apply (Empty).2.read_injective (Empty).2
    rw [Chart.read_comp _ (Z),includeEmpty_read,removeEmpty_read,Chart.read_id,Matrix.one_mul]

variable {I : Type} [Fintype I] [DecidableEq I]
  {A : NativeOccupiedCut.Category R embed} (h : Chart R embed A I)

variable {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (host : CheckerboardEncoderControl R side colour embed)

local notation "Host" => chartOf (MarkedOwnerCut.site side) (CheckerboardEncoderControl.hostPacketCut host)
local notation "E" => emptyChartIso (R := R) (embed := embed)

end SymPlGH.TwoSorted.NativeOccupiedCut
