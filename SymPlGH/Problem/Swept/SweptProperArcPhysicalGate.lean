module

public import SymPlGH.Problem.Swept.SweptChordCells
public import SymPlGH.Problem.RoundDiskChord
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.RedexDiskCrosscutGluing
public import SymPlGH.Problem.Swept.SweptChordPhysicalGate

/-!
# Physical boundary windows of the original swept cells

Straightening fixes every external point. The window of a cut cell
therefore pulls back to a window on exactly the same physical arc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- A physical gate pulled back along a homeomorphism fixing the frontier of the disk. -/
def SweptPhysicalGate.pullback {H C φ : Plane ≃ₜ Plane} {physical : Set Plane}
    (gate : SweptPhysicalGate H C physical)
    (fixed : EqOn φ id (frontier (homeomorphicClosedDisk H))) :
    SweptPhysicalGate H (C.trans φ.symm) physical := by
  refine ⟨gate.point,φ ⁻¹' gate.window,gate.openWindow.preimage φ.continuous,?_,gate.onRim,?_,?_⟩
  · change φ gate.point ∈ gate.window
    rw [show φ gate.point = gate.point from fixed gate.onRim]
    exact gate.near
  · have disk : homeomorphicClosedDisk (C.trans φ.symm) = φ.symm '' homeomorphicClosedDisk C := by
      rw [homeomorphicClosedDisk,homeomorphicClosedDisk,image_image]
      rfl
    have external : φ ⁻¹' frontier (homeomorphicClosedDisk H) = frontier (homeomorphicClosedDisk H) := by
      conv_lhs => rw [← fixed.image_eq_self]
      exact φ.preimage_image _
    rw [disk,← φ.symm.image_frontier,φ.image_symm,← preimage_inter,gate.sameRim,preimage_inter,external]
  · intro x h
    have read : φ x = x := fixed h.1
    exact gate.physicalRim ⟨h.1,read ▸ h.2⟩

/-- The point of a physical gate lies on the cell frontier. -/
theorem SweptPhysicalGate.on_cell {H C : Plane ≃ₜ Plane} {physical : Set Plane}
    (gate : SweptPhysicalGate H C physical) :
    gate.point ∈ frontier (homeomorphicClosedDisk C) :=
  (show gate.point ∈ frontier (homeomorphicClosedDisk C) ∩ gate.window from
    gate.sameRim.symm ▸ ⟨gate.onRim,gate.near⟩).1

end PlanarHom.MultiGraph
