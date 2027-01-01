module

public import SymPlGH.Geometry.PlaneRowsOfPerm
public import PlanarHom.Tensor
public import PlanarHom.PlaneDrawingFiniteDisjointUnion

/-!
# Three plane moves on multigraphs

* A graph that embeds into a plane graph (injectively on vertices and edges,
  keeping ends) is plane (`planar_of_embedding`).
* An edge between two vertices without edges keeps a graph plane
  (`withEdge_isolated_planar`): on rotation rows it is a new component of one
  edge.
* The disjoint union of two plane graphs is plane (`disjointUnion_planar_of`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.EdgeMoves

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Bridge.RotationContour SymPlGH.Join
open scoped Classical

/-- **A graph embedded into a plane graph is plane.** -/
theorem planar_of_embedding {V E W F : Type} (G : MultiGraph V E) (H : MultiGraph W F)
    (vertex : V → W) (hvertex : Function.Injective vertex) (edge : E → F) (hedge : Function.Injective edge)
    (hsrc : ∀ e, H.src (edge e) = vertex (G.src e)) (hdst : ∀ e, H.dst (edge e) = vertex (G.dst e))
    (plane : H.Planar) : G.Planar := by
  obtain ⟨D⟩ := plane
  exact ⟨{ point := fun v => D.point (vertex v)
           point_injective := fun a b h => hvertex (D.point_injective h)
           curve := fun e => D.curve (edge e)
           curve_zero := fun e => by rw [D.curve_zero, hsrc]
           curve_one := fun e => by rw [D.curve_one, hdst]
           interior_injective := fun e f s t hs ht h => by
             obtain ⟨hef, hst⟩ := D.interior_injective _ _ s t hs ht h
             exact ⟨hedge hef, hst⟩
           interior_avoids := fun e t ht v h => D.interior_avoids _ t ht _ h }⟩

private abbrev sideType (A B : Type) : Bool → Type
  | false => A
  | true => B

private def sidesEquiv (A B : Type) : (Σ b, sideType A B b) ≃ (A ⊕ B) where
  toFun
    | ⟨false, x⟩ => .inl x
    | ⟨true, y⟩ => .inr y
  invFun
    | .inl x => ⟨false, x⟩
    | .inr y => ⟨true, y⟩
  left_inv := by rintro ⟨(_ | _), x⟩ <;> rfl
  right_inv := by rintro (x | y) <;> rfl

/-- **The disjoint union of two plane graphs is plane.** -/
theorem disjointUnion_planar_of {V W E F : Type} [Finite V] [Finite W] [Finite E] [Finite F]
    {G : MultiGraph V E} {H : MultiGraph W F} (hG : G.Planar) (hH : H.Planar) :
    (G.disjointUnion H).Planar := by
  let family (b : Bool) : MultiGraph (sideType V W b) (sideType E F b) :=
    match b with
    | false => G
    | true => H
  have familyPlane (b : Bool) : (family b).Planar := by
    cases b
    · exact hG
    · exact hH
  let iso : IncidenceEquiv (finiteDisjointUnion family) (G.disjointUnion H) :=
    { vertex := sidesEquiv V W
      edge := sidesEquiv E F
      src_eq := by rintro ⟨(_ | _), _⟩ <;> rfl
      dst_eq := by rintro ⟨(_ | _), _⟩ <;> rfl }
  apply iso.planar_iff.mp
  exact finiteDisjointUnion_planar (fun b => by cases b <;> infer_instance)
    (fun b => by cases b <;> infer_instance) family familyPlane

/-- **An edge between two vertices without edges keeps a graph plane.** -/
theorem withEdge_isolated_planar {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E) (plane : G.Planar) (u v : V) (huv : u ≠ v)
    (hu : ∀ e, G.src e ≠ u ∧ G.dst e ≠ u) (hv : ∀ e, G.src e ≠ v ∧ G.dst e ≠ v) :
    (G.withEdge u v).Planar := by
  obtain ⟨R, hR⟩ := exists_planeRows G plane
  let S := (rotationSystem R).sum (isoEdges Unit)
  have hS : S.planarEulerMeasure = 0 :=
    sum_isoEdges_plane (rotationSystem R) Unit hR
      (fun a => by rcases a with ⟨e, s⟩; simp [rotationSystem, reversePerm])
      (fun a => by rcases a with ⟨e, s⟩; cases s <;> simp [rotationSystem, reversePerm])
  let darts : Dart (E ⊕ Unit) ≃ Dart E ⊕ (Unit × Bool) := Equiv.sumProdDistrib E Unit Bool
  let ρ : Equiv.Perm (Dart (E ⊕ Unit)) := darts.trans (S.left.trans darts.symm)
  have hρ : ∀ a, darts (ρ a) = S.left (darts a) := fun a => by simp [ρ]
  have hρold : ∀ e s, ρ (.inl e, s) = (.inl (R.rotation (e, s)).1, (R.rotation (e, s)).2) := by
    intro e s
    apply darts.injective
    rw [hρ]
    rfl
  have hρnew : ∀ s, ρ (.inr (), s) = (.inr (), s) := by
    intro s
    apply darts.injective
    rw [hρ]
    rfl
  have hostOld : ∀ e s, ((G.withEdge u v).dartPair (.inl e, s)).1 = (G.dartPair (e, s)).1 := by
    intro e s; cases s <;> rfl
  have host : ∀ a, ((G.withEdge u v).dartPair (ρ a)).1 = ((G.withEdge u v).dartPair a).1 := by
    rintro ⟨e | _, s⟩
    · rw [hρold, hostOld, hostOld]
      exact RotationRows.rotation_host R (e, s)
    · rw [hρnew]
  have oldHost : ∀ e s, (G.dartPair (e, s)).1 ≠ u ∧ (G.dartPair (e, s)).1 ≠ v := by
    intro e s
    cases s
    · exact ⟨(hu e).2, (hv e).2⟩
    · exact ⟨(hu e).1, (hv e).1⟩
  have cyc : ∀ a b, ((G.withEdge u v).dartPair a).1 = ((G.withEdge u v).dartPair b).1 → ρ.SameCycle a b := by
    rintro ⟨e | _, s⟩ ⟨f | _, t⟩ hab
    · rw [hostOld, hostOld] at hab
      obtain ⟨n, hn⟩ := ((PlanarHom.Fisher.rotation_sameCycle_iff_host R (e, s) (f, t)).mpr hab).exists_nat_pow_eq
      have pw : ∀ m : ℕ, (ρ ^ m) (.inl e, s) = (.inl ((R.rotation ^ m) (e, s)).1, ((R.rotation ^ m) (e, s)).2) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hρold, pow_succ', Equiv.Perm.mul_apply]
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast, pw, hn]
    · rw [hostOld] at hab
      exfalso
      cases t
      · exact (oldHost e s).2 hab
      · exact (oldHost e s).1 hab
    · rw [hostOld] at hab
      exfalso
      cases s
      · exact (oldHost f t).2 hab.symm
      · exact (oldHost f t).1 hab.symm
    · cases s <;> cases t
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact absurd hab.symm huv
      · exact absurd hab huv
      · exact Equiv.Perm.SameCycle.refl _ _
  refine RowsOfPerm.planar_of_rotationPerm (G.withEdge u v) ρ host cyc S hS darts hρ ?_
  rintro ⟨e | _, s⟩ <;> cases s <;> rfl

end SymPlGH.EdgeMoves
