module

public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Evaluation.Frames.RegularSlots
public import SymPlGH.Evaluation.Frames.SlotPassage

/-!
# Opened points: the slot passage and the central point images (Lemma 13.19)

See Lemma 13.19: each coordinate embedding `γ_i : D_s → K` taking a
function to its value at slot `i` intertwines the passages, and if a physical point is carried by the
point flips, its coordinate images are central.

* `CodeFamily.opening_slotPassage`: through every carrier of the family, the slot embeddings of the
  regular algebra of `s` intertwine the passage of `K` with the passage of the code `s`.
* `CodeFamily.regularSlots_central`: at a point carried by the point flips, the point images are
  central. The frame is a carrier of its own code (`CodeFamily.frameCarrier`); the cable of the
  frame through itself is the block exchange of the regular product, the slot maps intertwine the
  passages of the code through the frame, and the point is transparent to the frame, so its slot
  images pass the frame trivially, which is centrality in the regular product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- The slot embedding of the pointed slots is the slot map in one-letter coordinates. -/
theorem regularSlots_γ (full : Fintype.card (F.X s) = n + 2) (p : F.X s) (i : Fin (n + 2)) :
    (F.regularSlots s n full p).γ i =
      (physicalRegularSlotMap (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) i).submatrix id
        (oneCodeIndex (F.X s)).symm := by
  ext a x
  simp [regularSlots, slotImage, physicalRegularSlotPoint, Matrix.mul_apply, oneWireBasisPoint,
    oneCodeIndex]
  rfl

/-- **The slot embeddings intertwine the passages** (Lemma 13.19, opened points): through every
carrier `Y` of the family, `c (γ_i ⊗ I) = (I ⊗ γ_i) c_D` with `c` the cabled passage of the
`n + 2` slots and `c_D` the passage of the code `s`. -/
theorem opening_slotPassage (full : Fintype.card (F.X s) = n + 2) (p : F.X s)
    {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    (F.regularSlots s n full p).Passes (orderedCablePassage (P.pass s) (n + 2)) (P.pass s) := by
  intro i
  have h := (F.slotMap_passNatural s P n i).reindex (oneCodeIndex (F.X s)).symm (Equiv.refl _)
  have one : reindexMatrixPassage (oneCodeIndex (F.X s)).symm (orderedCablePassage (P.pass s) 1) =
      P.pass s := by
    rw [orderedCablePassage_one]
    ext ⟨y, a⟩ ⟨b, y'⟩
    rfl
  have cable : reindexMatrixPassage (Equiv.refl (Fin (n + 2) → F.X s))
      (orderedCablePassage (P.pass s) (n + 2)) = orderedCablePassage (P.pass s) (n + 2) := by
    ext ⟨y, a⟩ ⟨b, y'⟩
    rfl
  rw [one, cable] at h
  rw [F.regularSlots_γ s n full p i]
  exact h

/-- **The point images are central** (Lemma 13.19): at full width, the images of a point
carried by the point flips are central in the regular algebra of `s`. -/
theorem regularSlots_central (full : Fintype.card (F.X s) = n + 2) {p : F.X s}
    (flips : F.PointFlips s p) : (F.regularSlots s n full p).Central := by
  intro i k b
  have slot := (F.single s).slotMap_passNatural () (F.frameCarrier s n) n i
  have central := physicalRegularSlotPoint_central (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (orderedCablePassage (F.framePass s (n + 2)) 1) (oneWireBasisPoint (fun _ => p))
    (F.frame_pointTransparent flips n) i
    (by rw [F.physicalCableBlockExchange_eq_frame s n]; exact slot)
  have entry := congrFun (congrFun central k) b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insertLeftUnit, insertRightUnit,
    Matrix.one_apply] at entry
  exact entry

end CodeFamily

end SymPlGH.Evaluation.Frames
