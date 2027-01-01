module

public import SymPlGH.Bridge.Palette.PaletteFormalClosure
public import SymPlGH.Bridge.Palette.PaletteOperatorTrace

/-!
# Actual closure of homogeneous palette boundaries

A state with only output ports and an effect with only input ports have
opposite boundary sides. Their reversed tensor contraction is the value
of their planar vertical composite. The composite is a genuine closed
fixed-palette gadget, so the scalar is recovered from an actual Holant
instance. Mixed colour words require a separate closure certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d n : ℕ}

/-- Reverse every port assignment; this permutation is its own inverse. -/
def reverseBoundaryAssignment (d n : ℕ) :
    (Fin n → Domain d) ≃ (Fin n → Domain d) where
  toFun assignment := assignment ∘ Fin.revPerm
  invFun assignment := assignment ∘ Fin.revPerm
  left_inv := by
    intro assignment
    funext port
    simp [Function.comp_def]
  right_inv := by
    intro assignment
    funext port
    simp [Function.comp_def]

/-- Reindex the reversed contraction by the assignment seen on the
input side of a state-effect gluing. -/
theorem reversedBoundaryPairing_eq_state_effect_sum
    (first second : boundaryTensor (F := F) (d := d) n) :
    reversedBoundaryPairing n first second =
      ∑ middle : Fin n → Domain d,
        first (middle ∘ Fin.revPerm) * second middle := by
  unfold reversedBoundaryPairing
  apply Fintype.sum_equiv (reverseBoundaryAssignment d n)
  intro assignment
  change first assignment * second (assignment ∘ Fin.revPerm) =
    first ((assignment ∘ Fin.revPerm) ∘ Fin.revPerm) *
      second (assignment ∘ Fin.revPerm)
  have hreverse :
      (assignment ∘ Fin.revPerm) ∘ Fin.revPerm = assignment := by
    funext port
    simp [Function.comp_def]
  rw [hreverse]

/-- The algebraic contraction is the value of a concrete closed
vertical composite. This also covers width zero and an empty domain. -/
theorem reversedBoundaryPairing_eq_closedVerticalCompose
    (first second : OrderedGadget F d n) :
    reversedBoundaryPairing n first.evaluate second.evaluate =
      ((first.castPortCount (Nat.zero_add n).symm).rectangularVerticalCompose
        (second.castPortCount (Nat.add_zero n).symm)).evaluate Fin.elim0 := by
  have hzero :
      (rectangularOperatorAssignment 0 0
        (Fin.elim0 : Fin 0 → Domain d) Fin.elim0) =
        (Fin.elim0 : Fin (0 + 0) → Domain d) := by
    funext port
    exact port.elim0
  rw [← hzero, evaluate_rectangularVerticalCompose_operator]
  rw [reversedBoundaryPairing_eq_state_effect_sum]
  apply Finset.sum_congr rfl
  intro middle _
  rw [evaluate_castPortCount, evaluate_castPortCount]
  congr 1
  · congr 1
    funext port
    simp [rectangularOperatorAssignment, Function.comp_def]
  · congr 1
    funext port
    change middle port = Fin.append middle
      (fun x : Fin 0 => (Fin.revPerm x).elim0) (Fin.castAdd 0 port)
    exact (Fin.append_left middle _ port).symm

end SymPlGH.Bridge
