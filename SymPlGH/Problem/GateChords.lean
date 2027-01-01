module

public import SymPlGH.Problem.GateChord

/-!
# Chords between consecutive ports at several gates

See Section 37.
In the compiled code of a family of drawn templates with a measured host,
chords may be added at several gates at once: the chord `j` joins the
consecutive ports `pos j`, `pos j + 1` of the gate `gate j`, at most one chord
per gate. Each template is drawn in its disc with its ports in order, so the
chord runs along the boundary arc between its two ports
(`OrderedBoundaryDrawing.addAdjacentEdge`), and the attached graph with all
chords is plane (`attached_chords_planar`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork Fisher
open scoped Classical

variable {b m : ℕ} (T : Fin m → Σ n, DrawnTemplate b n)
variable (w : Network) (valid : w.Valid (templates T) b 0)
variable {c : ℕ} (gate : Fin c → Fin w.gates.length) (pos : ∀ j, Fin (arity T w valid (gate j) - 1))

/-- The inner graphs with the chords: the chord `j` sits at the gate `gate j`. -/
def chordsInner (g : Fin w.gates.length) :
    MultiGraph (Fin (arity T w valid g) ⊕ Fin (T (gateIndex T w valid g)).2.privateCount)
      (Fin (T (gateIndex T w valid g)).2.edgeCount ⊕ {j : Fin c // gate j = g}) where
  src := Sum.elim (innerGraph T w valid g).src
    (fun j => .inl (chordPort T w valid (gate j.1) (pathSource (pos j.1)) g j.2.symm))
  dst := Sum.elim (innerGraph T w valid g).dst
    (fun j => .inl (chordPort T w valid (gate j.1) (pathTarget (pos j.1)) g j.2.symm))

/-- Each chorded inner graph is drawn in its disc, the chord along the
boundary arc between its two ports. -/
def chordsDisk (hgate : Function.Injective gate) (g : Fin w.gates.length) :
    OrderedBoundaryDrawing (chordsInner T w valid gate pos g) := by
  by_cases h : ∃ j, gate j = g
  · have hj : gate (Classical.choose h) = g := Classical.choose_spec h
    generalize Classical.choose h = j at hj
    subst hj
    let base := (T (gateIndex T w valid (gate j))).2.drawing.addAdjacentEdge (pos j)
    refine orderedBoundaryTransportEdges base
      { vertex := Equiv.refl _
        edge := (Equiv.refl _).sumCongr
          { toFun := fun _ => ⟨j, rfl⟩, invFun := fun _ => (), left_inv := fun _ => rfl,
            right_inv := fun j' => Subtype.ext (hgate j'.2).symm }
        src_eq := ?_
        dst_eq := ?_ } (fun _ => rfl)
    · rintro (e | e) <;> rfl
    · rintro (e | e) <;> rfl
  · refine orderedBoundaryTransportEdges (T (gateIndex T w valid g)).2.drawing
      { vertex := Equiv.refl _
        edge :=
          { toFun := Sum.inl, invFun := Sum.elim id (fun j => (h ⟨j.1, j.2⟩).elim),
            left_inv := fun _ => rfl,
            right_inv := by rintro (e | j) <;> first | rfl | exact (h ⟨j.1, j.2⟩).elim }
        src_eq := fun _ => rfl
        dst_eq := fun _ => rfl } (fun _ => rfl)

/-- **The attached graph with chords at several gates is plane.** -/
theorem attached_chords_planar (hgate : Function.Injective gate) (D : HostDrawing T w valid) :
    (SymPlGH.OrderedGateFamily.attachedGraph (w.base.toMultiGraph valid.1).src
      (w.base.toMultiGraph valid.1).dst (printedPorts T w valid) (chordsInner T w valid gate pos)).Planar :=
  attachedGraph_planar_of_expansion D.cut (chordsInner T w valid gate pos)
    (expandedGraph_planar_either D.cut (chordsInner T w valid gate pos) (chordsDisk T w valid gate pos hgate)
      D.positive D.small D.pole D.unit D.avoids D.ordered)

end SymPlGH.OrderedGateFamily
