module

public import SymPlGH.Problem.Native.NativeCurrentTransportInterface
public import SymPlGH.Problem.Native.NativeFiniteCurrentBank

/-!
# The fixed bank of actual based current supports

The bank is indexed by the physical supports of the actual
currents. Each entry has one chosen placement in the original
atom order. Equal supports give the same bank label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed}

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

namespace NativeBasedCurrentPlacement

/-- The actual occupied subspace on the original matrix host. -/
def occupiedRange {root : Fin C.split.blockCount} {classes : Setoid I}
    (M : NativeBasedCurrentPlacement C root classes) :
    Submodule ℂ ((I × I) → ℂ) :=
  LinearMap.range (C.carriedAtomProbeChart M.representative root).mulVecLin

/-- Read the selected actual projector at the original
numbered physical colours. -/
theorem projectorRead_numbered {root : Fin C.split.blockCount} {classes : Setoid I}
    (M : NativeBasedCurrentPlacement C root classes) :
    let J := C.carriedAtomProbeChart M.representative root
    (M.projector.table.submatrix pins pins).map embed =
      embed (M.projectorScale : P.field.K) • (J * Jᴴ) := by
  intro J
  let K := physicalPinChart pins
  have chart : (K * J).submatrix pins id = J := by
    rw [Matrix.submatrix_mul _ _ pins id id Function.bijective_id, physicalPinChart_read,
      Matrix.submatrix_id_id, Matrix.one_mul]
  have cut := congrArg
    (fun A : Matrix (Fin 2 → Fin l ⊕ Fin r) (Fin 2 → Fin l ⊕ Fin r) ℂ => A.submatrix pins pins)
    M.projectorRead
  change (M.projector.table.submatrix pins pins).map embed =
    embed (M.projectorScale : P.field.K) • ((K * J) * (K * J)ᴴ).submatrix pins pins at cut
  rwa [Matrix.submatrix_mul _ _ pins id pins Function.bijective_id,
    ← Matrix.conjTranspose_submatrix _ pins id, chart] at cut

end NativeBasedCurrentPlacement

/-- The bank label identifies the occupied subspace of the
original host. Choosing a different representative of the same
current cannot change this label. -/
abbrev ActualCurrentBank (C : NativeUniformCodeModel R side colour embed)
    (root : Fin C.split.blockCount) (classes : Setoid I) :=
  ↥(Set.range fun M : NativeBasedCurrentPlacement C root classes => M.occupiedRange)

namespace ActualCurrentBank

variable {root : Fin C.split.blockCount} {classes : Setoid I}

/-- Return the bank label of a placed current. -/
def label (M : NativeBasedCurrentPlacement C root classes) : ActualCurrentBank C root classes :=
  ⟨M.occupiedRange, ⟨M,rfl⟩⟩

/-- Two current placements have the same bank label exactly when they have the same occupied range. -/
theorem label_eq_iff (M N : NativeBasedCurrentPlacement C root classes) :
    label M = label N ↔ M.occupiedRange = N.occupiedRange :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Fix one original placement for this bank entry. Finiteness
is used at a fixed datum, so the choice belongs to that datum. -/
def selected (x : ActualCurrentBank C root classes) : NativeBasedCurrentPlacement C root classes :=
  Classical.choose x.property

/-- The selected placement of a bank entry occupies that entry's range. -/
theorem selected_range (x : ActualCurrentBank C root classes) :
    (selected x).occupiedRange = x.val :=
  Classical.choose_spec x.property

/-- The label of the selected current of `x` is `x`. -/
theorem selected_label (x : ActualCurrentBank C root classes) : label (selected x) = x :=
  Subtype.ext (selected_range x)

/-- Every bank entry is witnessed by its originally placed
projector. Finite rays on that cut make the bank itself finite. -/
theorem finite (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    Finite (ActualCurrentBank C root classes) := by
  have supports := C.finite_placedCurrentRanges root finite
  have bank :
      (Set.range (fun M : NativeBasedCurrentPlacement C root classes => M.occupiedRange)).Finite := by
    apply supports.subset
    rintro _ ⟨M,rfl⟩
    exact ⟨M.representative,M.iso,M.coiso,rfl,M.projector,embed (M.projectorScale : P.field.K),
      (map_ne_zero embed).mpr M.projectorScale.ne_zero,M.projectorRead_numbered⟩
  let bankFintype := bank.fintype
  exact @Finite.of_fintype _ bankFintype

/-- Fixed numerical labels for the compiler's bank tables. -/
def numbering (finiteRays : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    ActualCurrentBank C root classes ≃ Fin (Nat.card (ActualCurrentBank C root classes)) :=
  @Finite.equivFin _ (finite finiteRays)

end ActualCurrentBank

end SymPlGH.TwoSorted
