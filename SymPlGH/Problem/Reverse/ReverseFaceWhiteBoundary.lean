module

public import SymPlGH.Problem.Reverse.ReverseBlackFaceWhiteAccess
public import SymPlGH.Problem.FaceRimOrderedExterior
public import SymPlGH.Problem.Reverse.ReverseFacePaidGraph

/-!
# Original ordered ports on the actual paid face graph

Pick distinct original vertices at increasing occurrences of the
nominated white contour. The same corner leads yield an ordered
wall for the graph already assembled from the black collars.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open SymPlGH SymPlGH.ProjectingSpider PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open Set unitInterval Function

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] {R : RotationRows G}

local notation "face" => R.rotation * reversePerm E

/-- The original vertex at the printed arrival corner in a rooted face walk. -/
def whiteFaceVisitVertex (root : Dart E) (i : Fin (minimalPeriod face root)) : V :=
  (G.dartPair (reversePerm E ((face^[i.val]) root))).1

/-- The selected boundary remembers the original numbered vertex names. -/
def whiteFaceSelectedPorts (root : Dart E) {n : ℕ} (pick : Fin n → Fin (minimalPeriod face root))
    (distinct : Injective (whiteFaceVisitVertex (R := R) root ∘ pick)) : Fin n ↪ V :=
  ⟨whiteFaceVisitVertex (R := R) root ∘ pick,distinct⟩

variable [Fintype V] [Fintype E]

set_option backward.isDefEq.respectTransparency false in
/-- The reversible face construction keeps exactly the old selected
vertex names and their measured white-face order. -/
theorem exists_reverseBlackFaceDrawing_atWhitePorts
    (M : MeasuredPlaneDrawing R) (black : Dart E → Bool)
    [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black (face a) = black a)
    (d : PolygonalDrawing G) (same : d.drawing = M.drawing) (forward : ∀ v, (M.row v).Forward)
    (connected : IsPreconnected M.drawing.support) (root : Dart E) (white : black root = false)
    {n : ℕ} (pick : Fin n → Fin (minimalPeriod face root)) (ordered : StrictMono pick)
    (distinct : Injective (whiteFaceVisitVertex (R := R) root ∘ pick)) :
    let k := displacedBlackVisitTail face black
    let arrive := reverseBlackFaceArrival (R := R) black stable
    let ports := whiteFaceSelectedPorts (R := R) root pick distinct
    Nonempty (OrderedPortDrawing (reverseFaceAssemblyGraph k arrive) (reverseBlackFacePorts k ports)) := by
  intro k arrive ports
  obtain ⟨out,H,f,time,diskOff,continuous,closed,simple,rim,order,within,lead,keepOld,keepDisk,
      leadSimple,apart⟩ := M.exists_reverseBlackFaceDrawing_withWhiteAccess black stable d same forward
    connected root white
  let boundary := reverseBlackFacePorts k ports
  let paths (i : Fin n) : Path (out.point (boundary i)) (f (time (pick i))) := lead (pick i)
  have separated : Pairwise (fun i j => Disjoint (paths i '' Ioc (0 : I) 1) (paths j '' Ioc (0 : I) 1)) :=
    fun _ _ diff => apart (fun same => diff (ordered.injective same))
  obtain ⟨old,J,g,contour,_,loop,wall,marks,exactWall⟩ :=
    out.exists_atFaceRim_ofOrderedAccess boundary H f (time ∘ pick) paths continuous closed simple rim
      (fun i => within (pick i)) diskOff (fun i => keepOld (pick i)) (fun i => keepDisk (pick i))
      (fun i => leadSimple (pick i)) separated
  exact old.exists_orderedExterior_ofFaceRim boundary J g contour loop wall (time ∘ pick)
    (order.comp ordered) (fun i => within (pick i)) marks exactWall

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
