module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagPhysicalNumbering
public import Mathlib.Data.List.NodupEquivFin

/-!
# Dense physical triangle order

Filtering the padded physical `(wire, end, face side, tuple)` box by
the tuple's occurrence gives every admissible flag triangle exactly
once. This list order is computable from the finite BLP tables. The
comparison with the semantic `Fintype.equivFin` order is an explicit
permutation, rather than an assumption that the orders agree.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core

variable {v wires n labels : ℕ}

/-- The occurrence test at one padded physical triangle index. -/
def PhysicalTriangleAllowed
    (D : FiniteNetworkBasicLP v wires n labels)
    (index : Fin ((wires * (2 * 2)) * n)) : Prop :=
  let slotTuple := physicalFullTriangleIndex.symm index
  D.occurrence slotTuple.2 =
    D.endOccurrence slotTuple.1.1 slotTuple.1.2.1

/-- Whether `PhysicalTriangleAllowed D index` holds is decidable. -/
instance instDecidablePhysicalTriangleAllowed
    (D : FiniteNetworkBasicLP v wires n labels)
    (index : Fin ((wires * (2 * 2)) * n)) :
    Decidable (PhysicalTriangleAllowed D index) := by
  unfold PhysicalTriangleAllowed
  infer_instance

/-- Dense source order of the admissible positions in the padded
physical box. -/
def physicalDenseTriangleIndices
    (D : FiniteNetworkBasicLP v wires n labels) :
    List (Fin ((wires * (2 * 2)) * n)) :=
  (List.finRange ((wires * (2 * 2)) * n)).filter
    (fun index => decide (PhysicalTriangleAllowed D index))

/-- An index is a dense triangle index exactly when it is allowed. -/
theorem mem_physicalDenseTriangleIndices
    (D : FiniteNetworkBasicLP v wires n labels)
    (index : Fin ((wires * (2 * 2)) * n)) :
    index ∈ physicalDenseTriangleIndices D ↔
      PhysicalTriangleAllowed D index := by
  simp [physicalDenseTriangleIndices]

/-- The dense triangle indices are distinct. -/
theorem physicalDenseTriangleIndices_nodup
    (D : FiniteNetworkBasicLP v wires n labels) :
    (physicalDenseTriangleIndices D).Nodup := by
  exact (List.nodup_finRange _).filter _

def memAllowedEquiv
    (D : FiniteNetworkBasicLP v wires n labels) :
    {index : Fin ((wires * (2 * 2)) * n) //
      index ∈ physicalDenseTriangleIndices D} ≃
    {index : Fin ((wires * (2 * 2)) * n) //
      PhysicalTriangleAllowed D index} where
  toFun index :=
    ⟨index.1, (mem_physicalDenseTriangleIndices D index.1).mp index.2⟩
  invFun index :=
    ⟨index.1, (mem_physicalDenseTriangleIndices D index.1).mpr index.2⟩
  left_inv index := by cases index; rfl
  right_inv index := by cases index; rfl

/-- An admissible padded index is the same finite object as a flag
triangle, with only its index representation changed. -/
def allowedPhysicalTriangleEquiv
    (D : FiniteNetworkBasicLP v wires n labels) :
    {index : Fin ((wires * (2 * 2)) * n) //
      PhysicalTriangleAllowed D index} ≃
        FiniteNetworkFlagTriangle D where
  toFun index :=
    ⟨physicalFullTriangleIndex.symm index.1, index.2⟩
  invFun triangle :=
    ⟨physicalFullTriangleIndex triangle.1, by
      simpa [PhysicalTriangleAllowed] using triangle.2⟩
  left_inv index := by
    apply Subtype.ext
    simp
  right_inv triangle := by
    apply Subtype.ext
    simp

/-- The filtered physical list gives a dense consecutive numbering of
exactly the admissible flag triangles. -/
def physicalDenseTriangleEquiv
    (D : FiniteNetworkBasicLP v wires n labels) :
    Fin (physicalDenseTriangleIndices D).length ≃
      FiniteNetworkFlagTriangle D :=
  ((physicalDenseTriangleIndices_nodup D).getEquiv
    (physicalDenseTriangleIndices D)).trans
      ((memAllowedEquiv D).trans
          (allowedPhysicalTriangleEquiv D))

/-- Relabel a semantic numbered triangle by its actual physical
position in the filtered list. -/
noncomputable def semanticToPhysicalDenseTriangle
    (D : FiniteNetworkBasicLP v wires n labels) :
    Fin (Fintype.card (FiniteNetworkFlagTriangle D)) ≃
      Fin (physicalDenseTriangleIndices D).length :=
  (FiniteNetworkCornerIncidence.triangleNumbering D).symm.trans
    (physicalDenseTriangleEquiv D).symm

/-- The physical dense entry at the image of a semantic triangle is
the original admissible triangle. -/
@[simp] theorem physicalDenseTriangleEquiv_semanticToPhysical
    (D : FiniteNetworkBasicLP v wires n labels)
    (triangle : Fin (Fintype.card (FiniteNetworkFlagTriangle D))) :
    physicalDenseTriangleEquiv D
      (semanticToPhysicalDenseTriangle D triangle) =
        (FiniteNetworkCornerIncidence.triangleNumbering D).symm
          triangle := by
  simp [semanticToPhysicalDenseTriangle]

end SymPlGH.Bridge
