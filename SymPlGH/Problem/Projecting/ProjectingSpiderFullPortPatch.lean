module

public import SymPlGH.Problem.Projecting.ProjectingSpiderPortPatch
public import Mathlib.Tactic

/-!
# Spider patch with an isolated zero-leg vertex

The triangle-chain graph retains one private vertex for a right vertex
with no incident edges. This patch adds that isolated vertex at the host
centre while keeping the same ordered spider for positive leg counts.
-/

@[expose] public section

noncomputable section
open Set unitInterval PlanarHom PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart

namespace SymPlGH.ProjectingSpider

variable {V E : Type} {G : MultiGraph V E}
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r) (v : V)
variable (k : ℕ) (order : Fin k ≃ T.PortAt v)

/-- The extra isolated vertex present only for a zero-leg spider. -/
def ZeroExtra : Type := if k = 0 then Unit else PEmpty
/-- The private vertices of the full spider patch: the inner chain vertices and the extra zero-leg
    vertex. -/
def FullSpiderPrivate : Type := Fin (k - 1) ⊕ ZeroExtra k

/-- The inclusion of the vertices of the spider port patch into the full spider patch. -/
def fullSpiderVertexMap :
    (T.PortAt v ⊕ Fin (k - 1)) → (T.PortAt v ⊕ FullSpiderPrivate k)
  | .inl p => .inl p
  | .inr i => .inr (.inl i)

/-- The spider port patch graph with the extra isolated vertex. -/
def fullSpiderPatchGraph :
    MultiGraph (T.PortAt v ⊕ FullSpiderPrivate k) (LocalStripEdge k) where
  src e := fullSpiderVertexMap T v k ((spiderPortPatchGraph T v k order).src e)
  dst e := fullSpiderVertexMap T v k ((spiderPortPatchGraph T v k order).dst e)

variable (pole : Plane) (hpole : rayLength pole = 1)
  (horder : StrictMono
    (hostPortHeight k pole (fun i => T.squarePortDirection v (order i))))
  (hr0 : 0 < r)

/-- The plane drawing of the full spider patch. -/
def fullSpiderPatchDrawing : PlaneDrawing (fullSpiderPatchGraph T v k order) := by
  let D := spiderPortPatchDrawing T v k order
    (fun i => T.squarePortDirection v (order i)) pole hpole horder hr0
  refine {
    point := fun
      | .inl p => D.point (.inl p)
      | .inr (.inl i) => D.point (.inr i)
      | .inr (.inr _) => d.point v
    point_injective := ?_
    curve := D.curve
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }
  · by_cases hk : k = 0
    · haveI : IsEmpty (T.PortAt v) := ⟨fun p => by
        have i := order.symm p
        rw [hk] at i
        exact i.elim0⟩
      haveI : IsEmpty (Fin (k - 1)) := by
        simpa [hk] using (inferInstance : IsEmpty (Fin 0))
      haveI : Subsingleton (ZeroExtra k) := by
        unfold ZeroExtra
        rw [ite_eq_left hk]
        infer_instance
      intro a b _
      cases a with
      | inl p => exact isEmptyElim p
      | inr a =>
        cases a with
        | inl i => exact isEmptyElim i
        | inr z =>
          cases b with
          | inl p => exact isEmptyElim p
          | inr b =>
            cases b with
            | inl i => exact isEmptyElim i
            | inr w =>
              exact congrArg Sum.inr (congrArg Sum.inr (Subsingleton.elim z w))
    · haveI : IsEmpty (ZeroExtra k) := by
        unfold ZeroExtra
        rw [ite_eq_right hk]
        infer_instance
      intro a b h
      cases a with
      | inl p =>
        cases b with
        | inl q =>
          exact congrArg Sum.inl (Sum.inl_injective (D.point_injective h))
        | inr b =>
          cases b with
          | inl i => cases D.point_injective h
          | inr z => exact isEmptyElim z
      | inr a =>
        cases a with
        | inl i =>
          cases b with
          | inl p => cases D.point_injective h
          | inr b =>
            cases b with
            | inl j =>
              exact congrArg Sum.inr (congrArg Sum.inl
                (Sum.inr_injective (D.point_injective h)))
            | inr z => exact isEmptyElim z
        | inr z => exact isEmptyElim z
  · intro e
    cases hs : (spiderPortPatchGraph T v k order).src e with
    | inl p => simpa [fullSpiderPatchGraph, fullSpiderVertexMap, hs] using D.curve_zero e
    | inr i => simpa [fullSpiderPatchGraph, fullSpiderVertexMap, hs] using D.curve_zero e
  · intro e
    cases hs : (spiderPortPatchGraph T v k order).dst e with
    | inl p => simpa [fullSpiderPatchGraph, fullSpiderVertexMap, hs] using D.curve_one e
    | inr i => simpa [fullSpiderPatchGraph, fullSpiderVertexMap, hs] using D.curve_one e
  · intro e f s t hs ht h
    exact D.interior_injective e f s t hs ht h
  · intro e t ht a h
    cases a with
    | inl p => exact D.interior_avoids e t ht (.inl p) h
    | inr a =>
      cases a with
      | inl i => exact D.interior_avoids e t ht (.inr i) h
      | inr z =>
        by_cases hk : k = 0
        · haveI : IsEmpty (LocalStripEdge k) := by
            haveI : IsEmpty (Fin (k - 1)) := by
              simpa [hk] using (inferInstance : IsEmpty (Fin 0))
            infer_instance
          exact isEmptyElim e
        · haveI : IsEmpty (ZeroExtra k) := by
            unfold ZeroExtra
            rw [ite_eq_right hk]
            infer_instance
          exact isEmptyElim z

/-- Each port of the full spider patch is drawn at its port point. -/
theorem fullSpiderPatch_port
    (hne : ∀ i : Fin k, T.squarePortDirection v (order i) ≠ pole)
    (p : T.PortAt v) :
    (fullSpiderPatchDrawing T v k order pole hpole horder hr0).point (.inl p) =
      T.port p.val := by
  change (spiderPortPatchDrawing T v k order
    (fun i => T.squarePortDirection v (order i)) pole hpole horder hr0).point
    (.inl p) = T.port p.val
  exact spiderPortPatch_actual_port T v k order pole hpole hne horder hr0 p

/-- Private vertices of the full spider patch lie within distance `r` of the vertex. -/
theorem fullSpiderPatch_private_inside (w : FullSpiderPrivate k) :
    dist ((fullSpiderPatchDrawing T v k order pole hpole horder hr0).point (.inr w))
      (d.point v) < r := by
  cases w with
  | inl i =>
      change dist ((spiderPortPatchDrawing T v k order
        (fun i => T.squarePortDirection v (order i)) pole hpole horder hr0).point
        (.inr i)) (d.point v) < r
      exact spiderPortPatch_private_inside T v k order _ pole hpole horder hr0 i
  | inr z =>
      change dist (d.point v) (d.point v) < r
      simpa using hr0

/-- Edge interiors of the full spider patch lie within distance `r` of the vertex. -/
theorem fullSpiderPatch_curve_inside (e : LocalStripEdge k) (t : I)
    (ht : Inside t) :
    dist ((fullSpiderPatchDrawing T v k order pole hpole horder hr0).curve e t)
      (d.point v) < r := by
  change dist ((spiderPortPatchDrawing T v k order
    (fun i => T.squarePortDirection v (order i)) pole hpole horder hr0).curve e t)
    (d.point v) < r
  exact spiderPortPatch_curve_inside T v k order _ pole hpole horder hr0 e t ht

end SymPlGH.ProjectingSpider
