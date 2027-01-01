module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFullPortPatch
public import PlanarHom.PlanarRadialStarPatch

/-!
# Simultaneous radial-star and spider patch assembly

For a bipartite host drawing, retain each trimmed edge middle. Replace every
left vertex by its radial star and every right vertex by an ordered spider
patch. The patches share only named boundary ports and each stays inside its
own disjoint host ball. The assembled occurrence multigraph is planar.
The pole and strict-height hypotheses state the required geometric cyclic
order of the right ports.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.ProjectingSpider
open Set unitInterval PlanarHom PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart

variable {L R E : Type} {G : MultiGraph (L ⊕ R) E}
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r)
variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- The private vertices of the mixed patches: the single centre of the radial star at a left
    vertex, and those of the full spider at a right vertex. -/
def MixedPatchPrivate : L ⊕ R → Type _
  | .inl _ => Unit
  | .inr u => FullSpiderPrivate (k u)

/-- The edges of the mixed patches: radial stars at left vertices and spider strips at right
    vertices. -/
def MixedPatchEdge : L ⊕ R → Type _
  | .inl l => T.PortAt (.inl l)
  | .inr u => LocalStripEdge (k u)

/-- The mixed patch: a radial star at a left vertex and a full spider patch at a right vertex. -/
def mixedPatch (v : L ⊕ R) :
    MultiGraph (T.PortAt v ⊕ MixedPatchPrivate k v)
      (MixedPatchEdge T k v) :=
  match v with
  | .inl l => T.radialStarGraph (.inl l)
  | .inr u => fullSpiderPatchGraph T (.inr u) (k u) (order u)

variable (pole : R → Plane)
  (hpole : ∀ u, rayLength (pole u) = 1)
  (hne : ∀ u i, T.squarePortDirection (.inr u) ((order u) i) ≠ pole u)
  (horder : ∀ u, StrictMono
    (hostPortHeight (k u) (pole u)
      (fun i => T.squarePortDirection (.inr u) ((order u) i))))
  (hr0 : 0 < r)

/-- The plane drawing of each mixed patch. -/
def mixedPatchDrawing (v : L ⊕ R) : PlaneDrawing (mixedPatch T k order v) :=
  match v with
  | .inl l => T.radialStarDrawing (.inl l) hr0
  | .inr u => fullSpiderPatchDrawing T (.inr u) (k u) (order u)
      (pole u) (hpole u) (horder u) hr0

include hne in
/-- Each port of a mixed patch is drawn at its port point. -/
theorem mixedPatch_port (v : L ⊕ R) (p : T.PortAt v) :
    (mixedPatchDrawing T k order pole hpole horder hr0 v).point (.inl p) =
      T.port p.val := by
  cases v with
  | inl l => exact T.radialStar_port (.inl l) hr0 p
  | inr u =>
      change (fullSpiderPatchDrawing T (.inr u) (k u) (order u)
        (pole u) (hpole u) (horder u) hr0).point (.inl p) = T.port p.val
      exact fullSpiderPatch_port T (.inr u) (k u) (order u)
        (pole u) (hpole u) (horder u) hr0 (hne u) p

/-- Private vertices of a mixed patch lie within distance `r` of the vertex. -/
theorem mixedPatch_private (v : L ⊕ R) (w : MixedPatchPrivate k v) :
    dist ((mixedPatchDrawing T k order pole hpole horder hr0 v).point (.inr w))
      (d.point v) < r := by
  cases v with
  | inl l => exact T.radialStar_private_inside (.inl l) hr0 w
  | inr u =>
      change dist ((fullSpiderPatchDrawing T (.inr u) (k u) (order u)
        (pole u) (hpole u) (horder u) hr0).point (.inr w))
        (d.point (.inr u)) < r
      exact fullSpiderPatch_private_inside T (.inr u) (k u) (order u)
        (pole u) (hpole u) (horder u) hr0 w

/-- Edge interiors of a mixed patch lie within distance `r` of the vertex. -/
theorem mixedPatch_curve (v : L ⊕ R) (e : MixedPatchEdge T k v) (t : I)
    (ht : Inside t) :
    dist ((mixedPatchDrawing T k order pole hpole horder hr0 v).curve e t)
      (d.point v) < r := by
  cases v with
  | inl l => exact T.radialStar_curve_inside (.inl l) hr0 e t ht
  | inr u =>
      change dist ((fullSpiderPatchDrawing T (.inr u) (k u) (order u)
        (pole u) (hpole u) (horder u) hr0).curve e t)
        (d.point (.inr u)) < r
      exact fullSpiderPatch_curve_inside T (.inr u) (k u) (order u)
        (pole u) (hpole u) (horder u) hr0 e t ht

end SymPlGH.ProjectingSpider
