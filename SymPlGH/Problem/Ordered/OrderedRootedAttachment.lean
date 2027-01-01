module

public import SymPlGH.Problem.FreeRootCone
public import SymPlGH.Problem.Ordered.OrderedPolygonalization
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import PlanarHom.FisherRootedFamily

/-!
# Rooted attachment with a preserved ordered boundary

Place a strict one-port drawing in a cone disjoint from the polygonal
host. The root is the only identified vertex. The incidence
equivalences carry the construction to arbitrary names of the ports.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph

variable {V E W F : Type} {n : ℕ}

/-- A drawing with a given ordered embedding of its exposed vertices. -/
structure OrderedPortDrawing (G : MultiGraph V E) (ports : Fin n ↪ V) where
  drawing : PlaneDrawing G
  nonnegative : ∀ v, 0 ≤ (drawing.point v).2
  curves : ∀ e t, Inside t → 0 < (drawing.curve e t).2
  axis : ∀ i, (drawing.point (ports i)).2 = 0
  order : StrictMono (fun i => (drawing.point (ports i)).1)

namespace OrderedPortDrawing

/-- The ports of a graph renamed along an injective vertex map. -/
def renamedPorts {V' : Type} (ports : Fin n ↪ V) (e : V → V') (injective : Function.Injective e) :
    Fin n ↪ V' := ports.trans ⟨e,injective⟩

/-- The renamed ports are the images of the original ports under the injective renaming. -/
@[simp] theorem renamedPorts_apply {V' : Type} (ports : Fin n ↪ V) (e : V → V')
    (injective : Function.Injective e) (i : Fin n) :
    renamedPorts ports e injective i = e (ports i) := rfl

/-- An ordered port drawing transported along an incidence equivalence. -/
def transport {V' E' : Type} {G : MultiGraph V E} {G' : MultiGraph V' E'}
    {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) (eq : IncidenceEquiv G G') :
    OrderedPortDrawing G' (renamedPorts ports eq.vertex eq.vertex.injective) where
  drawing := D.drawing.transport eq
  nonnegative v := D.nonnegative (eq.vertex.symm v)
  curves e t ht := D.curves (eq.edge.symm e) t ht
  axis i := by
    change (D.drawing.point (eq.vertex.symm (eq.vertex (ports i)))).2 = 0
    rw [Equiv.symm_apply_apply]
    exact D.axis i
  order := by
    intro i j less
    change (D.drawing.point (eq.vertex.symm (eq.vertex (ports i)))).1 <
      (D.drawing.point (eq.vertex.symm (eq.vertex (ports j)))).1
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact D.order less

end OrderedPortDrawing

namespace PlaneDrawing

/-- Combine a host drawing with a rooted drawing whose private
support lies in the complement of the host. -/
def attachRootedDisjoint {G : MultiGraph V E} {H : RootedGraph W F}
    (D : PlaneDrawing G) (d : PlaneDrawing H) (root : V)
    (rootPoint : d.point (.inl PUnit.unit) = D.point root)
    (newPoints : ∀ w, d.point (.inr w) ∉ D.support)
    (newCurves : ∀ f t, Inside t → d.curve f t ∉ D.support) :
    PlaneDrawing (G.attachRooted H root) where
  point := Sum.elim D.point (d.point ∘ Sum.inr)
  point_injective := by
    rintro (v | w) (v' | w') eq
    · exact congrArg Sum.inl (D.point_injective eq)
    · exact False.elim (newPoints w' (Or.inl ⟨v,eq⟩))
    · exact False.elim (newPoints w (Or.inl ⟨v',eq.symm⟩))
    · exact congrArg Sum.inr (Sum.inr.inj (d.point_injective eq))
  curve := Sum.elim D.curve d.curve
  curve_zero := by
    rintro (e | f)
    · exact D.curve_zero e
    · change d.curve f 0 = Sum.elim D.point (d.point ∘ Sum.inr)
        (attachRootedVertex root (H.src f))
      rw [d.curve_zero]
      rcases H.src f with u | w
      · cases u
        exact rootPoint
      · rfl
  curve_one := by
    rintro (e | f)
    · exact D.curve_one e
    · change d.curve f 1 = Sum.elim D.point (d.point ∘ Sum.inr)
        (attachRootedVertex root (H.dst f))
      rw [d.curve_one]
      rcases H.dst f with u | w
      · cases u
        exact rootPoint
      · rfl
  interior_injective := by
    rintro (e | f) (e' | f') s t hs ht eq
    · obtain ⟨ee,st⟩ := D.interior_injective e e' s t hs ht eq
      exact ⟨congrArg Sum.inl ee,st⟩
    · exact False.elim (newCurves f' t ht
        (Or.inr (Set.mem_iUnion.mpr ⟨e,s,eq⟩)))
    · exact False.elim (newCurves f s hs
        (Or.inr (Set.mem_iUnion.mpr ⟨e',t,eq.symm⟩)))
    · obtain ⟨ee,st⟩ := d.interior_injective f f' s t hs ht eq
      exact ⟨congrArg Sum.inr ee,st⟩
  interior_avoids := by
    rintro (e | f) t ht (v | w) eq
    · exact D.interior_avoids e t ht v eq
    · exact newPoints w (Or.inr (Set.mem_iUnion.mpr ⟨e,t,eq⟩))
    · exact newCurves f t ht (Or.inl ⟨v,eq.symm⟩)
    · exact d.interior_avoids f t ht (.inr w) eq

end PlaneDrawing

def unitFin : PUnit ≃ Fin 1 :=
  Equiv.ofBijective (fun _ => 0)
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨PUnit.unit,Subsingleton.elim _ x⟩⟩

/-- Number the root of an actual rooted graph as the single port. -/
def rootedPortGraph (H : RootedGraph W F) : MultiGraph (Fin 1 ⊕ W) F :=
  H.reindex (unitFin.sumCongr (Equiv.refl W)) (Equiv.refl F)

/-- A rooted graph is equivalent to its rooted port graph, with the root as its single port. -/
def rootedPortEquiv (H : RootedGraph W F) : IncidenceEquiv H (rootedPortGraph H) :=
  H.reindexEquiv (unitFin.sumCongr (Equiv.refl W)) (Equiv.refl F)

/-- An actual attachment keeps each old port and its place in the
ordered word. The unary graph is supplied in its strict one-port form. -/
theorem OrderedPortDrawing.nonempty_attachRooted [Finite V] [Finite E]
    {G : MultiGraph V E} {H : RootedGraph W F}
    {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports)
    (root : V) (unary : OrderedBoundaryDrawing (rootedPortGraph H)) :
    Nonempty (OrderedPortDrawing (G.attachRooted H root)
      (OrderedPortDrawing.renamedPorts ports Sum.inl Sum.inl_injective)) := by
  let renumber := G.reindexEquiv (orderedPortVertexEquiv ports).symm (Equiv.refl E)
  let normalized := OrderedBoundaryDrawing.ofPorts D.drawing ports D.nonnegative D.curves D.axis D.order
  obtain ⟨poly,points,upper⟩ := normalized.exists_orderedPolygonalDrawing
  obtain ⟨slope,width,radius,widthPos,radiusPos,disjoint⟩ :=
    PolygonalDrawing.exists_freeRootCone poly (renumber.vertex root)
  obtain ⟨piece,apex,privatePoints,privateCurves⟩ :=
    unary.exists_rootConeDrawing width radius widthPos radiusPos
  let centre := poly.drawing.point (renumber.vertex root)
  let shift := rootConeShift centre slope
  let background := poly.drawing.transport renumber.symm
  let cone := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing piece shift
    (rootConeShift_injective centre slope)
  let pendant := cone.transport (rootedPortEquiv H).symm
  have movedRoot : pendant.point (.inl PUnit.unit) = background.point root := by
    change shift (piece.point (.inl 0)) = centre
    rw [apex]
    exact rootConeShift_zero centre slope
  have overlapsPoint (w : W) : pendant.point (.inr w) ∉ background.support := by
    intro hit
    apply disjoint (piece.point (.inr w)) (privatePoints w)
    exact (PlaneDrawing.support_transport poly.drawing renumber.symm).subset hit
  have overlapsCurve (f : F) (t : I) (ht : Inside t) :
      pendant.curve f t ∉ background.support := by
    intro hit
    apply disjoint (piece.curve f t) (privateCurves f t ht)
    exact (PlaneDrawing.support_transport poly.drawing renumber.symm).subset hit
  let out := PlaneDrawing.attachRootedDisjoint background pendant root movedRoot overlapsPoint overlapsCurve
  have oldNonnegative (v : V) : 0 ≤ (background.point v).2 := by
    change 0 ≤ (poly.drawing.point (renumber.vertex v)).2
    rw [points]
    rcases renumber.vertex v with i | w
    · rw [normalized.boundaryAxis]
    · exact (normalized.privateVertices w).le
  have oldAxis (i : Fin n) : (background.point (ports i)).2 = 0 := by
    change (poly.drawing.point ((orderedPortVertexEquiv ports).symm (ports i))).2 = 0
    have vertex := (orderedPortVertexEquiv ports).symm_apply_apply (.inl i)
    rw [show (orderedPortVertexEquiv ports).symm (ports i) = .inl i from vertex,points]
    exact normalized.boundaryAxis i
  have centreUpper : 0 ≤ centre.2 := oldNonnegative root
  refine ⟨⟨out,?_,?_,oldAxis,?_⟩⟩
  · rintro (v | w)
    · exact oldNonnegative v
    · exact (rootConeShift_height_pos centre slope centreUpper (privatePoints w).1).le
  · rintro (e | f) t ht
    · exact upper e t ht
    · exact rootConeShift_height_pos centre slope centreUpper (privateCurves f t ht).1
  · intro i j less
    change (poly.drawing.point ((orderedPortVertexEquiv ports).symm (ports i))).1 <
      (poly.drawing.point ((orderedPortVertexEquiv ports).symm (ports j))).1
    rw [show (orderedPortVertexEquiv ports).symm (ports i) = .inl i from
      (orderedPortVertexEquiv ports).symm_apply_apply (.inl i),
      show (orderedPortVertexEquiv ports).symm (ports j) = .inl j from
      (orderedPortVertexEquiv ports).symm_apply_apply (.inl j),points]
    exact normalized.boundaryOrder less

/-- Any finite family of rooted attachments retains the ordered
boundary, including repeated attachments at the same site. -/
theorem OrderedPortDrawing.nonempty_attachFamily [Finite V] [Finite E]
    {G : MultiGraph V E} {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports)
    {Sites : Type} [Fintype Sites] {W F : Sites → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    (root : Sites → V) (H : ∀ i, RootedGraph (W i) (F i))
    (localDrawings : ∀ i, Nonempty (OrderedBoundaryDrawing (rootedPortGraph (H i)))) :
    Nonempty (OrderedPortDrawing (G.attachFamily root H)
      (OrderedPortDrawing.renamedPorts ports Sum.inl Sum.inl_injective)) := by
  have placing : ∀ (J : Type) [Fintype J],
      ∀ (W' F' : J → Type) [∀ i, Fintype (W' i)] [∀ i, Fintype (F' i)]
        (r : J → V) (H' : ∀ i, RootedGraph (W' i) (F' i)),
        (∀ i, Nonempty (OrderedBoundaryDrawing (rootedPortGraph (H' i)))) →
        Nonempty (OrderedPortDrawing (G.attachFamily r H')
          (OrderedPortDrawing.renamedPorts ports Sum.inl Sum.inl_injective)) := by
    intro J _
    apply Fintype.induction_empty_option (P := fun J _ =>
      ∀ (W' F' : J → Type) [∀ i, Fintype (W' i)] [∀ i, Fintype (F' i)]
        (r : J → V) (H' : ∀ i, RootedGraph (W' i) (F' i)),
        (∀ i, Nonempty (OrderedBoundaryDrawing (rootedPortGraph (H' i)))) →
        Nonempty (OrderedPortDrawing (G.attachFamily r H')
          (OrderedPortDrawing.renamedPorts ports Sum.inl Sum.inl_injective)))
    · intro A B _ equi ih W' F' _ _ r H' local'
      obtain ⟨out⟩ := ih (fun a => W' (equi a)) (fun a => F' (equi a))
        (fun a => r (equi a)) (fun a => H' (equi a)) (fun a => local' (equi a))
      exact ⟨out.transport (attachFamilyReindex G equi r H')⟩
    · intro W' F' _ _ r H' _
      exact ⟨D.transport (attachFamilyEmptyEquiv G r H')⟩
    · intro A _ ih W' F' _ _ r H' local'
      obtain ⟨out⟩ := ih (fun a => W' (some a)) (fun a => F' (some a))
        (fun a => r (some a)) (fun a => H' (some a)) (fun a => local' (some a))
      obtain ⟨extra⟩ := out.nonempty_attachRooted (Sum.inl (r none)) (Classical.choice (local' none))
      exact ⟨extra.transport (attachFamilyOptionEquiv G r H')⟩
  exact placing Sites W F root H localDrawings

end SymPlGH
