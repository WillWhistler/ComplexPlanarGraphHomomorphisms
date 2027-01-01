module

public import SymPlGH.Problem.Ordered.OrderedGateFamilyCompiler
public import SymPlGH.Problem.StoredRotationRowCuts

/-!
# Realize the ordered host of a gate family from its exact rotation

Plane rotation rows of the printed incidence graph whose gate rows list the
gate's spokes in their printed order give the measured host drawing. Gates
without ports impose no chart condition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry PlanarHom.FixedGadgetNetwork
open SymPlGH.Bridge.RotationWheel SymPlGH.Bridge.RotationContour
open scoped Classical

variable {b m : ℕ} (T : Fin m → Σ n, DrawnTemplate b n)
variable (w : Network) (valid : w.Valid (templates T) b 0)
variable (R : RotationRows (printedIncidence T w valid))

/-- The stored gate rows enumerate the gate's printed slot ends. -/
def ReadsPrintedGatePorts : Prop :=
  ∀ g, R.row (.inr g) = List.ofFn (fun i : Fin (arity T w valid g) =>
    ((.inr ⟨g,i⟩ : Incidence (Fin w.base.edges.length) (Fin w.gates.length) (arity T w valid)),false))

/-- **A plane rotation with the literal gate words supplies the measured host.** -/
theorem exists_hostDrawing_of_rotation (plane : (rotationSystem R).planarEulerMeasure = 0)
    (words : ReadsPrintedGatePorts T w valid R) : Nonempty (HostDrawing T w valid) := by
  obtain ⟨draw,r,cut,positive,room,measured⟩ := exists_storedRotationRowCuts R plane
  have chart (g : Fin w.gates.length) :
      ∃ pole : Plane, rayLength pole = 1 ∧
        (∀ i, cut.squarePortDirection (.inr g) (gatePortOrder cut g i) ≠ pole) ∧
        let read := fun i => height pole (cut.squarePortDirection (.inr g) (gatePortOrder cut g i))
        StrictMono read ∨ StrictAnti read := by
    have size : (R.row (.inr g)).length = arity T w valid g := by simp [words g]
    by_cases empty : arity T w valid g = 0
    · refine ⟨(1,0), by simp [rayLength], fun i => (Fin.cast empty i).elim0, Or.inl ?_⟩
      intro i
      exact (Fin.cast empty i).elim0
    have live : 0 < (R.row (.inr g)).length := by omega
    obtain ⟨pole,unit,gap,ordered⟩ := measured (.inr g) live
    let cast := Fin.cast size.symm
    have names (i : Fin (arity T w valid g)) :
        storedRotationRowCutOrder R cut (.inr g) (cast i) = gatePortOrder cut g i := by
      apply (cut.originalDart (.inr g)).injective
      apply Subtype.ext
      rw [originalDart_storedRotationRowCutOrder, List.get_eq_getElem, List.getElem_of_eq (words g),
        List.getElem_ofFn]
      rfl
    refine ⟨pole,unit,fun i => gap (gatePortOrder cut g i),?_⟩
    rcases ordered with forward | backward
    · left
      intro i j order
      simpa only [names] using forward (show cast i < cast j from order)
    · right
      intro i j order
      simpa only [names] using backward (show cast i < cast j from order)
  choose pole unit gap order using chart
  exact ⟨⟨draw,r,positive,room,cut,pole,unit,gap,order⟩⟩

end SymPlGH.OrderedGateFamily
