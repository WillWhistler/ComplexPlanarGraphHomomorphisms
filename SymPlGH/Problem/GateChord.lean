module

public import SymPlGH.Problem.Ordered.OrderedGateFamilyCompiler
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import PlanarHom.PlanarCofacialPolygonalization

/-!
# A chord between consecutive ports of one gate

Lemma 37.2 (the ribbon of a cabled edge).
In the compiled code of a family of drawn templates with a measured host,
two variables at consecutive ports of one gate lie on one face. The
template of that gate is drawn in its disc with its ports in order on the
boundary, so a chord between the two consecutive ports can be added along
the boundary arc between them (`OrderedBoundaryDrawing.addAdjacentEdge`).
The host is unchanged, so the compiled code with that chord is plane
(`attached_chord_planar`); deleting the chord leaves its two ends on one
face (`compile_cofacial_of_chord`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork Fisher
open scoped Classical

/-- An ordered boundary drawing carried along an edge relabelling that fixes
every vertex. -/
def orderedBoundaryTransportEdges {n : ℕ} {V E F : Type} {G : MultiGraph (Fin n ⊕ V) E}
    {H : MultiGraph (Fin n ⊕ V) F} (D : OrderedBoundaryDrawing G) (i : IncidenceEquiv G H)
    (fix : ∀ x, i.vertex x = x) : OrderedBoundaryDrawing H where
  drawing := D.drawing.transport i
  boundaryAxis p := by
    change (D.drawing.point (i.vertex.symm (.inl p))).2 = 0
    rw [show i.vertex.symm (.inl p) = .inl p from by rw [Equiv.symm_apply_eq, fix]]
    exact D.boundaryAxis p
  boundaryOrder := by
    have h : ∀ p : Fin n, i.vertex.symm (.inl p) = .inl p := fun p => by rw [Equiv.symm_apply_eq, fix]
    intro p q hpq
    change (D.drawing.point (i.vertex.symm (.inl p))).1 < (D.drawing.point (i.vertex.symm (.inl q))).1
    rw [h, h]
    exact D.boundaryOrder hpq
  privateVertices v := by
    change 0 < (D.drawing.point (i.vertex.symm (.inr v))).2
    rw [show i.vertex.symm (.inr v) = .inr v from by rw [Equiv.symm_apply_eq, fix]]
    exact D.privateVertices v
  privateCurves e t ht := D.privateCurves _ t ht

/-- An incidence equivalence carries an added edge. -/
def incidenceEquivWithEdge {V E W F : Type} {G : MultiGraph V E} {H : MultiGraph W F}
    (i : IncidenceEquiv G H) (u v : V) :
    IncidenceEquiv (G.withEdge u v) (H.withEdge (i.vertex u) (i.vertex v)) where
  vertex := i.vertex
  edge := i.edge.sumCongr (Equiv.refl Unit)
  src_eq e := by
    rcases e with e | e
    · exact i.src_eq e
    · rfl
  dst_eq e := by
    rcases e with e | e
    · exact i.dst_eq e
    · rfl

variable {b m : ℕ} (T : Fin m → Σ n, DrawnTemplate b n)
variable (w : Network) (valid : w.Valid (templates T) b 0)
variable (g₀ : Fin w.gates.length) (i : Fin (arity T w valid g₀ - 1))

/-- The port of gate `g` read through an equality `g = g₀`. -/
def chordPort (p : Fin (arity T w valid g₀)) (g : Fin w.gates.length) (h : g = g₀) :
    Fin (arity T w valid g) :=
  Fin.cast (congrArg (arity T w valid) h.symm) p

/-- The inner graphs with one chord added at gate `g₀`. -/
def chordInner (g : Fin w.gates.length) :
    MultiGraph (Fin (arity T w valid g) ⊕ Fin (T (gateIndex T w valid g)).2.privateCount)
      (Fin (T (gateIndex T w valid g)).2.edgeCount ⊕ {_u : Unit // g = g₀}) where
  src := Sum.elim (innerGraph T w valid g).src
    (fun u => .inl (chordPort T w valid g₀ (pathSource i) g u.2))
  dst := Sum.elim (innerGraph T w valid g).dst
    (fun u => .inl (chordPort T w valid g₀ (pathTarget i) g u.2))

/-- The chorded inner graph of a gate is drawn in its disc. -/
def chordDisk (g : Fin w.gates.length) : OrderedBoundaryDrawing (chordInner T w valid g₀ i g) := by
  by_cases h : g = g₀
  · subst h
    let base := (T (gateIndex T w valid g)).2.drawing.addAdjacentEdge i
    refine orderedBoundaryTransportEdges base
      { vertex := Equiv.refl _
        edge := (Equiv.refl _).sumCongr
          { toFun := fun _ => ⟨(), rfl⟩, invFun := fun _ => (), left_inv := fun _ => rfl,
            right_inv := fun _ => rfl }
        src_eq := ?_
        dst_eq := ?_ } (fun _ => rfl)
    · rintro (e | e) <;> rfl
    · rintro (e | e) <;> rfl
  · refine orderedBoundaryTransportEdges (T (gateIndex T w valid g)).2.drawing
      { vertex := Equiv.refl _
        edge :=
          { toFun := Sum.inl, invFun := Sum.elim id (fun u => (h u.2).elim),
            left_inv := fun _ => rfl,
            right_inv := by rintro (e | u) <;> first | rfl | exact (h u.2).elim }
        src_eq := fun _ => rfl
        dst_eq := fun _ => rfl } (fun _ => rfl)

/-- The attached graph with the chord is the attached graph with one added
edge between the two printed ports. -/
def chordEquiv :
    IncidenceEquiv
      (SymPlGH.OrderedGateFamily.attachedGraph (w.base.toMultiGraph valid.1).src
        (w.base.toMultiGraph valid.1).dst (printedPorts T w valid) (chordInner T w valid g₀ i))
      ((attached T w valid).withEdge (.inl (printedPorts T w valid g₀ (pathSource i)))
        (.inl (printedPorts T w valid g₀ (pathTarget i)))) where
  vertex := Equiv.refl _
  edge :=
    { toFun := fun e => match e with
        | .inl e => .inl (.inl e)
        | .inr ⟨g, .inl j⟩ => .inl (.inr ⟨g, j⟩)
        | .inr ⟨_, .inr _⟩ => .inr ()
      invFun := fun e => match e with
        | .inl (.inl e) => .inl e
        | .inl (.inr ⟨g, j⟩) => .inr ⟨g, .inl j⟩
        | .inr _ => .inr ⟨g₀, .inr ⟨(), rfl⟩⟩
      left_inv := by
        rintro (e | ⟨g, j | ⟨⟨⟩, h⟩⟩)
        · rfl
        · rfl
        · subst h; rfl
      right_inv := by
        rintro ((e | ⟨g, j⟩) | ⟨⟩) <;> rfl }
  src_eq := by
    rintro (e | ⟨g, j | ⟨⟨⟩, h⟩⟩)
    · rfl
    · rfl
    · subst h; rfl
  dst_eq := by
    rintro (e | ⟨g, j | ⟨⟨⟩, h⟩⟩)
    · rfl
    · rfl
    · subst h; rfl

end SymPlGH.OrderedGateFamily
