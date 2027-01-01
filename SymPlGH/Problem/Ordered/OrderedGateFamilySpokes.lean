module

public import SymPlGH.Problem.Ordered.OrderedDiskReverseTrimmedPlacement
public import PlanarHom.PlanarRadialStarPatch

/-!
# Substitute a family of ordered gate disks with their incidence spokes

The gates carry their own arities and their own ordered disks. Each gate is
replaced inside its own vertex ball. Variable-side spokes and all trimmed host
arcs stay present. The gate and its printed port index determine the exact
occurrence at each cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry unitInterval
open scoped Classical

variable {V E R : Type} {n : R → ℕ} {W F : R → Type}

/-- A port slot of a gate. -/
abbrev Slot (R : Type) (n : R → ℕ) := Σ g : R, Fin (n g)

/-- The incidences of the host: its edges and the gate slots. -/
abbrev Incidence (E R : Type) (n : R → ℕ) := E ⊕ Slot R n

/-- Original binary edges and one spoke from a variable to each gate port. -/
def incidenceGraph (src dst : E → V) (ports : (g : R) → Fin (n g) → V) :
    MultiGraph (V ⊕ R) (Incidence E R n) where
  src := Sum.elim (Sum.inl ∘ src) (fun s => .inl (ports s.1 s.2))
  dst := Sum.elim (Sum.inl ∘ dst) (fun s => .inr s.1)

/-- The variable carried by this half-edge. -/
def halfEdgeVariable (src dst : E → V) (ports : (g : R) → Fin (n g) → V) :
    Incidence E R n × Bool → V
  | (.inl e,b) => if b then dst e else src e
  | (.inr s,_) => ports s.1 s.2

variable {src dst : E → V} {ports : (g : R) → Fin (n g) → V}
variable {D : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
variable (cut : D.Trimming radius)

/-- A port at a variable vertex has that variable as its half edge variable. -/
theorem halfEdgeVariable_at_variable (v : V) (p : cut.PortAt (.inl v)) :
    halfEdgeVariable src dst ports p.val = v := by
  rcases p with ⟨⟨e | s, b⟩, own⟩ <;> cases b
  · exact Sum.inl_injective own
  · exact Sum.inl_injective own
  · exact Sum.inl_injective own
  · cases own

def gatePort (g : R) (i : Fin (n g)) : cut.PortAt (.inr g) :=
  ⟨(.inr ⟨g,i⟩,true),rfl⟩

/-- The cut ports inherit the gate's literal slot numbering. -/
def gatePortOrder (g : R) : Fin (n g) ≃ cut.PortAt (.inr g) :=
  Equiv.ofBijective (gatePort cut g) ⟨by
    intro i j same
    have h := congrArg (fun p => p.val.1) same
    simp only [gatePort, Sum.inr.injEq] at h
    exact eq_of_heq (Sigma.mk.inj h).2, by
    rintro ⟨⟨e | ⟨h,i⟩, b⟩, own⟩
    · cases b <;> cases own
    · cases b
      · cases own
      · have same : h = g := Sum.inr_injective own
        subst h
        exact ⟨i,rfl⟩⟩

/-- The port order of a gate reads its incidence darts. -/
@[simp] theorem gatePortOrder_val (g : R) (i : Fin (n g)) :
    (gatePortOrder cut g i).val = (.inr ⟨g,i⟩,true) := rfl

/-- The private vertices of a patch: the single centre of the radial star at a host vertex, and
    those of the gate disk at a gate. -/
def Private (W : R → Type) : V ⊕ R → Type
  | .inl _ => Unit
  | .inr g => W g

/-- The edges of a patch: the radial star at a host vertex, and the edges of the gate disk at a
    gate. -/
def PatchEdge (F : R → Type) : V ⊕ R → Type
  | .inl v => cut.PortAt (.inl v)
  | .inr g => F g

/-- The identification of the ports of a gate disk with the cut ports of its gate. -/
def insideNumber (g : R) : Fin (n g) ⊕ W g ≃ cut.PortAt (.inr g) ⊕ W g :=
  (gatePortOrder cut g).sumCongr (Equiv.refl (W g))

/-- The patch at a host vertex or gate: a radial star or the substituted gate disk. -/
def patchGraph (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) (v : V ⊕ R) :
    MultiGraph (cut.PortAt v ⊕ Private (V := V) W v) (PatchEdge cut F v) :=
  match v with
  | .inl v => cut.radialStarGraph (.inl v)
  | .inr g => (inner g).reindex (insideNumber cut g) (Equiv.refl _)

/-- The vertices of the substituted graph: the two ends of each incidence and the private patch
    vertices. -/
abbrev ExpandedVertex (V E R : Type) (n : R → ℕ) (W : R → Type) :=
  (Incidence E R n × Bool) ⊕ Σ v : V ⊕ R, Private (V := V) W v

/-- The edges of the substituted graph: the incidence spokes and the patch edges. -/
abbrev ExpandedEdge (F : R → Type) := Incidence E R n ⊕ Σ v : V ⊕ R, PatchEdge cut F v

/-- The graph obtained by substituting each gate by its ordered disk, connected by incidence
    spokes. -/
def expandedGraph (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) :
    MultiGraph (ExpandedVertex V E R n W) (ExpandedEdge cut F) :=
  cut.assembledGraph (Private W) (PatchEdge cut F) (patchGraph cut inner)

private theorem expandedGraph_planar_of_disks (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g))
    (positive : 0 < radius)
    (small : ∀ v p, p ∈ D.forbidden v → 4*radius < dist p (D.point v))
    (disks : ∀ g, ∃ P : PlaneDrawing (inner g),
      (∀ i, P.point (.inl i) = cut.port (gatePortOrder cut g i).val) ∧
      (∀ w, dist (P.point (.inr w)) (D.point (.inr g)) ≤ radius) ∧
      ∀ e t, Inside t → dist (P.curve e t) (D.point (.inr g)) < radius) :
    (expandedGraph cut inner).Planar := by
  choose localDisk reads privateBound curveBound using disks
  let patch (v : V ⊕ R) : PlaneDrawing (patchGraph cut inner v) :=
    match v with
    | .inl v => cut.radialStarDrawing (.inl v) positive
    | .inr g => (localDisk g).transport ((inner g).reindexEquiv (insideNumber cut g) (Equiv.refl (F g)))
  apply cut.assembledGraph_planar_inClosedBalls (Private W) (PatchEdge cut F)
    (patchGraph cut inner) positive small patch
  · intro v p
    rcases v with v | g
    · exact cut.radialStar_port (.inl v) positive p
    · obtain ⟨i,rfl⟩ := (gatePortOrder cut g).surjective p
      change (localDisk g).point ((insideNumber cut g).symm ((insideNumber cut g) (.inl i))) = _
      rw [Equiv.symm_apply_apply]
      exact reads g i
  · intro v w
    rcases v with v | g
    · exact (cut.radialStar_private_inside (.inl v) positive w).le
    · exact privateBound g w
  · intro v e t inside
    rcases v with v | g
    · exact (cut.radialStar_curve_inside (.inl v) positive e t inside).le
    · exact (curveBound g e t inside).le

/-- Insert the ordered graph of every gate into its ball, in either measured
direction. Changing the drawing direction retains every printed port number. -/
theorem expandedGraph_planar_either (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g))
    (disk : ∀ g, OrderedBoundaryDrawing (inner g)) (positive : 0 < radius)
    (small : ∀ v p, p ∈ D.forbidden v → 4*radius < dist p (D.point v))
    (pole : R → Plane) (unit : ∀ g, rayLength (pole g) = 1)
    (avoids : ∀ g i, cut.squarePortDirection (.inr g) (gatePortOrder cut g i) ≠ pole g)
    (order : ∀ g,
      let row (i : Fin (n g)) := height (pole g) (cut.squarePortDirection (.inr g) (gatePortOrder cut g i))
      StrictMono row ∨ StrictAnti row) : (expandedGraph cut inner).Planar := by
  apply expandedGraph_planar_of_disks cut inner positive small
  intro g
  rcases order g with forward | reverse
  · exact (disk g).exists_placed_at_trimmed_ports cut (.inr g) positive (gatePortOrder cut g)
      (pole g) (unit g) (avoids g) forward
  · exact (disk g).exists_placed_at_trimmed_ports_reverse cut (.inr g) positive (gatePortOrder cut g)
      (pole g) (unit g) (avoids g) reverse

instance [∀ g, Fintype (W g)] (v : V ⊕ R) : Fintype (Private (V := V) W v) := by
  rcases v with v | g
  · exact (inferInstance : Fintype Unit)
  · exact (inferInstance : Fintype (W g))

instance [∀ g, Fintype (F g)] [Fintype E] [Fintype R] (v : V ⊕ R) : Fintype (PatchEdge cut F v) := by
  rcases v with v | g
  · exact Fintype.ofInjective (fun p : cut.PortAt (.inl v) => p.val) Subtype.val_injective
  · exact (inferInstance : Fintype (F g))

end SymPlGH.OrderedGateFamily
