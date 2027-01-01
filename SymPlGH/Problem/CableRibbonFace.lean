module

public import SymPlGH.Problem.GateChord
public import SymPlGH.Problem.CableCompile
public import SymPlGH.Problem.HolantNetworkHost

/-!
# The ribbon face of a cabled edge

See Section 37.
In the compiled graph of a plane code over drawn signatures, two edges at
consecutive ports of one left row lie on one face: the template of the row
is drawn in its disc with its ports in order, and the measured host of the
spoke system places the disc, so a chord along the boundary arc between the
two ports keeps the compiled graph plane (`compiledGraph_cofacial_consecutive`).
In the cable of width two the strands `(e, 0)` and `(e, 1)` of an edge are
consecutive ports of the left row of `e` (`cableRibbonFace_holds`). No
connectivity of the drawings is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement SymPlGH.Bridge Fisher
open scoped Classical

variable {d b : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ C}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, BinaryDrawing ι M colour (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, BinaryDrawing ι M colour (pal.palette.right.get i))
variable (tie : Fin b)

end SymPlGH.HolantNetwork

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.HolantNetwork
open scoped Classical

/-- Every edge of a well-formed code is a port of some left row. -/
theorem exists_leftPort (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) (e : Fin code.edgeCount) :
    ∃ (r : ℕ) (hr : r < code.left.length) (p : ℕ) (hp : p < code.left[r].ports.length),
      code.left[r].ports[p] = e := by
  have hmem : e ∈ sidePorts code.left := List.count_pos_iff.mp (by rw [leftCount e]; omega)
  obtain ⟨row, hrow, he⟩ := List.mem_flatMap.mp hmem
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp he
  exact ⟨r, hr, p, hp, hpe⟩

variable {d b : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin 2 → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
variable (tie : Fin b)

end SymPlGH.Cable
