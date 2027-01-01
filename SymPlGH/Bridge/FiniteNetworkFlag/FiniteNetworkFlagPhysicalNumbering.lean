module

public import SymPlGH.Core.Finite.FiniteNetworkPairComplexNumbering
public import Mathlib.Tactic

/-!
# Explicit physical indices for network flag edges and triangles

The semantic cup proof uses arbitrary finite `Fintype.equivFin`
numberings. A source printer instead uses fixed product/sum offsets.
Every admissible triangle receives an injective index in the padded
wire-end-side-tuple box. Dense compaction of that box is a separate
printing step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core

variable {v wires n labels corners : ℕ}

/-- The literal Boolean-to-binary-digit convention used in physical
packet indices. -/
def boolFinTwo : Bool ≃ Fin 2 where
  toFun side := if side then 1 else 0
  invFun digit := digit.val = 1
  left_inv := by intro side; cases side <;> rfl
  right_inv := by intro digit; fin_cases digit <;> rfl

/-- One wire with one Boolean end or face side, in row-major order. -/
def physicalWireSideIndex :
    Fin wires × Bool ≃ Fin (wires * 2) :=
  (Equiv.prodCongr (Equiv.refl _) boolFinTwo).trans
    finProdFinEquiv

/-- The two side bits of one flag triangle. -/
def physicalSidePairIndex :
    Bool × Bool ≃ Fin (2 * 2) :=
  (Equiv.prodCongr boolFinTwo boolFinTwo).trans
    finProdFinEquiv

/-- All physical wire-end-side slots, before tuple admissibility. -/
def physicalFlagSlotIndex :
    FiniteNetworkFlagSlot wires ≃ Fin (wires * (2 * 2)) :=
  (Equiv.prodCongr (Equiv.refl _) physicalSidePairIndex).trans
    finProdFinEquiv

/-- The padded box of all possible slot-tuple pairs. -/
def physicalFullTriangleIndex :
    FiniteNetworkFlagSlot wires × Fin n ≃
      Fin ((wires * (2 * 2)) * n) :=
  (Equiv.prodCongr physicalFlagSlotIndex (Equiv.refl _)).trans
    finProdFinEquiv

/-- An actual admissible triangle's source index in the padded box. -/
def physicalTriangleIndex
    (D : FiniteNetworkBasicLP v wires n labels)
    (triangle : FiniteNetworkFlagTriangle D) :
    Fin ((wires * (2 * 2)) * n) :=
  physicalFullTriangleIndex triangle.1

/-- Consecutive physical edge ranges are: local end-tuple edges,
wire-side-label edges, then face-corner-tuple edges. -/
def physicalEdgeIndex :
    FiniteNetworkFlagEdge wires n labels corners ≃
      Fin (((wires * 2) * n) +
        (((wires * 2) * labels) + corners * n)) :=
  let endEdges : Fin wires × Bool × Fin n ≃
      Fin ((wires * 2) * n) :=
    (Equiv.prodAssoc (Fin wires) Bool (Fin n)).symm.trans
      ((Equiv.prodCongr (physicalWireSideIndex (wires := wires))
        (Equiv.refl (Fin n))).trans finProdFinEquiv)
  let sideEdges : Fin wires × Bool × Fin labels ≃
      Fin ((wires * 2) * labels) :=
    (Equiv.prodAssoc (Fin wires) Bool (Fin labels)).symm.trans
      ((Equiv.prodCongr (physicalWireSideIndex (wires := wires))
        (Equiv.refl (Fin labels))).trans finProdFinEquiv)
  let cornerEdges : Fin corners × Fin n ≃ Fin (corners * n) :=
    finProdFinEquiv
  (Equiv.sumCongr endEdges
    ((Equiv.sumCongr sideEdges cornerEdges).trans
      finSumFinEquiv)).trans finSumFinEquiv

/-- The source edge numbering differs from the semantic numbering by
this explicit finite permutation. -/
noncomputable def semanticToPhysicalEdge
    {wires n labels corners : ℕ} :
    Fin (Fintype.card
      (FiniteNetworkFlagEdge wires n labels corners)) ≃
      Fin (((wires * 2) * n) +
        (((wires * 2) * labels) + corners * n)) :=
  (FiniteNetworkCornerIncidence.edgeNumbering
    (wires := wires) (n := n) (labels := labels)
    (corners := corners)).symm.trans physicalEdgeIndex

/-- The semantic dense triangle number maps injectively to the
source's padded physical index. The omitted padded positions are
exactly the tuple occurrences excluded from the finite flag complex. -/
noncomputable def semanticToPhysicalTriangle
    (D : FiniteNetworkBasicLP v wires n labels) :
    Fin (Fintype.card (FiniteNetworkFlagTriangle D)) →
      Fin ((wires * (2 * 2)) * n) :=
  physicalTriangleIndex D ∘
    (FiniteNetworkCornerIncidence.triangleNumbering D).symm

/-- Reading a semantic triangle then taking its source index is
literally the direct physical index of that triangle. -/
@[simp] theorem semanticToPhysicalTriangle_apply_numbering
    (D : FiniteNetworkBasicLP v wires n labels)
    (triangle : FiniteNetworkFlagTriangle D) :
    semanticToPhysicalTriangle D
      (FiniteNetworkCornerIncidence.triangleNumbering D triangle) =
        physicalTriangleIndex D triangle := by
  simp [semanticToPhysicalTriangle]

/-- The explicit edge offset likewise agrees with the semantic
numbering after its comparison permutation. -/
@[simp] theorem semanticToPhysicalEdge_apply_numbering
    (edge : FiniteNetworkFlagEdge wires n labels corners) :
    semanticToPhysicalEdge
      (FiniteNetworkCornerIncidence.edgeNumbering
        (wires := wires) (n := n) (labels := labels)
        (corners := corners) edge) =
      physicalEdgeIndex edge := by
  simp [semanticToPhysicalEdge]

end SymPlGH.Bridge
