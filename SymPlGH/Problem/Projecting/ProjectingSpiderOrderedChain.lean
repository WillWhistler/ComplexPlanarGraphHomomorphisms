module

public import SymPlGH.Problem.Projecting.ProjectingSpiderCollapsedGraph
public import SymPlGH.Problem.Projecting.ProjectingSpiderCollapseTreeEdges
public import SymPlGH.Problem.BoundaryPolygonalization
public import SymPlGH.Problem.AxisPreservingTreeQuotient
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import PlanarHom.PlanarTransport

/-!
# Ordered boundary of a projecting-spider replacement

The geometric chain is placed at the old right vertices. Contracting the
left trees preserves each exposed left vertex at its original coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom PlanarHom.MultiGraph unitInterval
open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart

variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E]

set_option maxHeartbeats 800000 in
/-- Use the geometric chain in a chosen half-plane drawing. Each
axis point is fixed, and every new right vertex lies strictly above it. -/
theorem Incidence.exists_chainDrawing_upperHalfPlane
    (incidence : Incidence L R E) (d : PlaneDrawing incidence.ordinaryHostGraph)
    (nonnegative : ∀ l : L, 0 ≤ (d.point (.inl l)).2)
    (centres : ∀ u : R, 0 < (d.point (.inr u)).2)
    (interior : ∀ e t, Inside t → 0 < (d.curve e t).2) :
    ∃ order : ChainLegOrder incidence,
      ∃ out : PlaneDrawing (toPlanarHomGraph (chainGraph incidence order.legs)),
        (∀ l : L, (d.point (.inl l)).2 = 0 → out.point (.inl l) = d.point (.inl l)) ∧
        (∀ l : L, 0 < (d.point (.inl l)).2 → 0 < (out.point (.inl l)).2) ∧
        (∀ v, 0 < (out.point (.inr v)).2) ∧
        (∀ e t, Inside t → 0 < (out.curve e t).2) := by
  classical
  obtain ⟨initial,initialPos,initialSmall⟩ := d.exists_vertex_radius
  let heights := insert initial (Finset.univ.image (fun u : R => (d.point (.inr u)).2))
  have nonempty : heights.Nonempty := Finset.insert_nonempty _ _
  let lowest := heights.min' nonempty
  have positiveHeight (a : ℝ) (member : a ∈ heights) : 0 < a := by
    rcases Finset.mem_insert.mp member with same | member
    · rwa [same]
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp member
      exact centres u
  have lowestPos : 0 < lowest := positiveHeight _ (Finset.min'_mem _ _)
  let radius := lowest / 2
  have positive : 0 < radius := half_pos lowestPos
  have radius_lt_min : radius < lowest := half_lt_self lowestPos
  have aboveBall (u : R) {p : Plane} (h : dist p (d.point (.inr u)) < radius) : 0 < p.2 := by
    have room := radius_lt_min.trans_le (heights.min'_le _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)))
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h
    linarith [(abs_lt.mp h.2).1]
  have bounds : radius ≤ initial :=
    radius_lt_min.le.trans (heights.min'_le _ (Finset.mem_insert_self _ _))
  have small (v : L ⊕ R) (p : Plane) (member : p ∈ d.forbidden v) :
      4 * radius < dist p (d.point v) :=
    (mul_le_mul_of_nonneg_left bounds (by norm_num)).trans_lt (initialSmall v p member)
  let T := d.trimming positive small
  choose k ports pole hpole hne horder using
    fun u : R => exists_ordered_square_ports T (.inr u) positive
  let order := geometricChainLegOrder incidence T k ports
  let V := (E × Bool) ⊕ Σ v : L ⊕ R, MixedPatchPrivate k v
  let F := E ⊕ Σ v : L ⊕ R, MixedPatchEdge T k v
  let A : PlaneDrawing (mixedAssemblyGraph incidence T k ports) :=
    T.assembledDrawing (MixedPatchPrivate k) (MixedPatchEdge T k) (mixedPatch T k ports)
      positive small (mixedPatchDrawing T k ports pole hpole horder positive)
      (mixedPatch_port T k ports pole hpole hne horder positive)
      (mixedPatch_private T k ports pole hpole horder positive)
      (mixedPatch_curve T k ports pole hpole horder positive)
  have portAbove (p : E × Bool) : 0 < (T.port p).2 := by
    rcases p with ⟨e,b⟩
    cases b
    · exact interior e (T.left e) (T.left_inside e)
    · exact interior e (T.right e) (T.right_inside e)
  have rightAbove (u : R) (w : FullSpiderPrivate (k u)) :
      0 < (A.point (.inr ⟨.inr u,w⟩)).2 :=
    aboveBall u (mixedPatch_private T k ports pole hpole horder positive (.inr u) w)
  have vertices (v : V) : 0 ≤ (A.point v).2 := by
    rcases v with p | ⟨l | u,w⟩
    · exact (portAbove p).le
    · exact nonnegative l
    · exact (rightAbove u w).le
  have curves (e : F) (t : I) (inside : Inside t) : 0 < (A.curve e t).2 := by
    rcases e with e | ⟨l | u,e⟩
    · exact interior e (T.trimParameter e t) (T.middle_inside e (T.trimParameter_mem e t))
    · change 0 < (1-(t : ℝ)) * (d.point (.inl l)).2 + (t : ℝ) * (T.port e.val).2
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr t.2.2) (nonnegative l)) (mul_pos inside.1 (portAbove e.val))
    · exact aboveBall u (mixedPatch_curve T k ports pole hpole horder positive (.inr u) e t inside)
  let (v : L ⊕ R) : Finite (T.PortAt v) := Finite.of_injective Subtype.val Subtype.val_injective
  let (m : ℕ) : Finite (ZeroExtra m) := by
    unfold ZeroExtra
    split_ifs <;> infer_instance
  let (v : L ⊕ R) : Finite (MixedPatchPrivate k v) := by
    cases v <;> dsimp [MixedPatchPrivate,FullSpiderPrivate] <;> infer_instance
  let (v : L ⊕ R) : Finite (MixedPatchEdge T k v) := by
    cases v <;> dsimp [MixedPatchEdge] <;> infer_instance
  let : Finite V := by dsimp [V]; infer_instance
  let : Finite F := by dsimp [F]; infer_instance
  obtain ⟨P,points,openCurves⟩ := A.exists_polygonalDrawing_upperHalfPlane vertices curves
  let root : ChainVertex L order.legs → V
    | .inl l => leftTreeRoot k l
    | .inr ⟨u,j⟩ => .inr ⟨.inr u,
        (fullSpiderPrivateChainEquiv (geometricLegs incidence T k ports) u (k u)
          (geometricLegs_length incidence T k ports u)).symm j⟩
  let edges : ChainVertex L order.legs → List F
    | .inl l => leftTreeEdges incidence T k l
    | .inr _ => []
  let owner : V → ChainVertex L order.legs := collapsedVertex incidence T k ports
  have atRoot (v) : owner (root v) = v := by
    rcases v with l | ⟨u,j⟩
    · rfl
    · exact congrArg (fun a => (.inr ⟨u,a⟩ : ChainVertex L order.legs))
        ((fullSpiderPrivateChainEquiv (geometricLegs incidence T k ports) u (k u)
          (geometricLegs_length incidence T k ports u)).apply_symm_apply j)
  have rooted (v) : (mixedAssemblyGraph incidence T k ports).RootedInsertionOrder (root v) (edges v) := by
    cases v with
    | inl l => exact leftTreeEdges_rootedOrder incidence T k ports l
    | inr v => simp [RootedInsertionOrder,edges]
  have owns (v) (x : V) : x ∈ (mixedAssemblyGraph incidence T k ports).rootedEdgeVertexSet
      (root v) (edges v) ↔ owner x = v := by
    rcases v with l | ⟨u,j⟩
    · rw [show root (.inl l) = leftTreeRoot k l from rfl,
        show edges (.inl l) = leftTreeEdges incidence T k l from rfl,
        mem_leftTreeVertexSet_iff incidence T k ports]
      have same (a : L) : some a = some l ↔ (.inl a : ChainVertex L order.legs) = .inl l :=
        ⟨fun h => congrArg Sum.inl (Option.some.inj h),
          fun h => congrArg some (Sum.inl_injective h)⟩
      rcases x with ⟨e,b⟩ | ⟨l' | u',w⟩
      · exact same (incidence.left e)
      · exact same l'
      · simp [owner,collapsedOwner,collapsedVertex]
    · have singleton : x ∈ (mixedAssemblyGraph incidence T k ports).rootedEdgeVertexSet
          (root (.inr ⟨u,j⟩)) (edges (.inr ⟨u,j⟩)) ↔ x = root (.inr ⟨u,j⟩) := by
        simp [rootedEdgeVertexSet,edges]
      rw [singleton]
      constructor
      · rintro rfl
        exact atRoot (.inr ⟨u,j⟩)
      · intro h
        rcases (collapsedVertex_eq_iff_leftTrees incidence T k ports x (root (.inr ⟨u,j⟩))).mp
          (h.trans (atRoot (.inr ⟨u,j⟩)).symm) with same | ⟨l,_,hr⟩
        · exact same
        · have impossible := (mem_leftTreeVertexSet_iff incidence T k ports l _).mp hr
          simp [root,collapsedOwner] at impossible
  have leftPoint (l : L) : P.drawing.point (root (.inl l)) = d.point (.inl l) :=
    congrFun points _
  have axisRoot (v : V) (h : (P.drawing.point v).2 = 0) : v = root (owner v) := by
    rw [points] at h
    rcases v with p | ⟨l | u,w⟩
    · exact ((portAbove p).ne' h).elim
    · cases w
      rfl
    · exact ((rightAbove u w).ne' h).elim
  let keep : (Σ u : R, LocalStripEdge (k u)) → F := fun a => .inr ⟨.inr a.1,a.2⟩
  have keepInj : Function.Injective keep := by
    rintro ⟨u,e⟩ ⟨v,f⟩ h
    cases h
    rfl
  have off (e : Σ u : R, LocalStripEdge (k u)) (v) : keep e ∉ edges v := by
    cases v with
    | inl l => exact rightPatch_not_mem_leftTreeEdges incidence T k l e.1 e.2
    | inr v => simp [edges]
  obtain ⟨Q,fixed,above,qCurves⟩ := P.exists_quotientDrawing_preserving_axis
    root edges rooted owner atRoot owns keep keepInj off
    (fun v => by rw [points]; exact vertices v) openCurves axisRoot
  change PlaneDrawing (collapsedSpiderGraph incidence T k ports) at Q
  let reindex := (collapsedSpiderGraph incidence T k ports).reindexEquiv (Equiv.refl _)
    (rightPatchEdgeEquiv incidence T k ports)
  have graphRead : (collapsedSpiderGraph incidence T k ports).reindex (Equiv.refl _)
      (rightPatchEdgeEquiv incidence T k ports) = toPlanarHomGraph (chainGraph incidence order.legs) :=
    collapsedSpiderGraph_reindex_eq_chainGraph incidence T k ports
  have h : ∃ out : PlaneDrawing ((collapsedSpiderGraph incidence T k ports).reindex (Equiv.refl _)
      (rightPatchEdgeEquiv incidence T k ports)),
      (∀ l : L, (d.point (.inl l)).2 = 0 → out.point (.inl l) = d.point (.inl l)) ∧
      (∀ l : L, 0 < (d.point (.inl l)).2 → 0 < (out.point (.inl l)).2) ∧
      (∀ v, 0 < (out.point (.inr v)).2) ∧
      (∀ e t, Inside t → 0 < (out.curve e t).2) := by
    refine ⟨Q.transport reindex,?_,?_,?_,?_⟩
    · intro l axis
      exact (fixed (.inl l) (by rwa [leftPoint])).trans (leftPoint l)
    · intro l inside
      exact above (.inl l) (by rwa [leftPoint])
    · rintro ⟨u,j⟩
      apply above (.inr ⟨u,j⟩)
      rw [points]
      exact rightAbove u _
    · exact fun e => qCurves (reindex.edge.symm e)
  exact ⟨order,graphRead ▸ h⟩

/-- The actual projecting-spider writer keeps every chosen row port in its
given order and at the very same point on the exterior boundary. -/
theorem Incidence.exists_ordered_chainDrawing
    (incidence : Incidence L R E) {n : ℕ} (ports : Fin n ↪ L)
    (D : OrderedPortDrawing incidence.ordinaryHostGraph
      (ports.trans ⟨Sum.inl,Sum.inl_injective⟩))
    (centres : ∀ u : R, 0 < (D.drawing.point (.inr u)).2) :
    ∃ order : ChainLegOrder incidence,
      ∃ out : OrderedPortDrawing (toPlanarHomGraph (chainGraph incidence order.legs))
        (ports.trans ⟨Sum.inl,Sum.inl_injective⟩),
        (∀ i, out.drawing.point (.inl (ports i)) = D.drawing.point (.inl (ports i))) ∧
        (∀ l : L, 0 < (D.drawing.point (.inl l)).2 → 0 < (out.drawing.point (.inl l)).2) ∧
        (∀ v, 0 < (out.drawing.point (.inr v)).2) := by
  obtain ⟨order,out,fixed,above,newAbove,curves⟩ := incidence.exists_chainDrawing_upperHalfPlane
    D.drawing (fun l => D.nonnegative (.inl l)) centres D.curves
  have same (i : Fin n) : out.point (.inl (ports i)) = D.drawing.point (.inl (ports i)) :=
    fixed (ports i) (D.axis i)
  refine ⟨order,⟨out,?_,curves,?_,?_⟩,same,above,newAbove⟩
  · intro v
    rcases v with l | v
    · rcases eq_or_lt_of_le (D.nonnegative (.inl l)) with axis | inside
      · rw [fixed l axis.symm,axis]
      · exact (above l inside).le
    · exact (newAbove v).le
  · exact fun i => (congrArg Prod.snd (same i)).trans (D.axis i)
  · intro i j h
    change (out.point (.inl (ports i))).1 < (out.point (.inl (ports j))).1
    rw [same i,same j]
    exact D.order h

end SymPlGH.ProjectingSpider
