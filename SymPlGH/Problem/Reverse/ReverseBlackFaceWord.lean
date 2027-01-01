module

public import SymPlGH.Problem.Black.BlackCollarVisitOrder
public import SymPlGH.Problem.Reverse.ReverseFaceFanAtOrderedPorts
public import SymPlGH.Problem.Checkerboard.CheckerboardDisplacedBands

/-!
# The signed word actually read on each black collar

The sign at one arrival mark is the label of the next dart. Reading
the edge through that dart identifies the exact old endpoints. The
full product counts each original edge once, including loops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open SymPlGH.ProjectingSpider
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
open Equiv.Perm Function
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [Fintype E] [DecidableEq (Dart E)]
    (R : RotationRows G)

local notation "face" => R.rotation * reversePerm E

variable (black : Dart E → Bool) [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)

/-- Advancing a displaced black visit applies the face permutation to its dart. -/
theorem displacedBlackVisitRead_advance (o : DisplacedBlackOrbit face black)
    (i : Fin (displacedBlackVisitTail face black o+1)) :
    (displacedBlackVisitRead face black stable ⟨o,reverseFaceAdvance i⟩).val =
      face (displacedBlackVisitRead face black stable ⟨o,i⟩).val := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [reverseFaceAdvance_last]
    change displacedBlackOrbitRep face black o =
      face ((face^[displacedBlackVisitTail face black o]) (displacedBlackOrbitRep face black o))
    have advance := iterate_succ_apply' (face : Dart E → Dart E) (displacedBlackVisitTail face black o)
      (displacedBlackOrbitRep face black o)
    have count : (displacedBlackVisitTail face black o).succ = minimalPeriod face
        (displacedBlackOrbitRep face black o) := displacedBlackVisitTail_succ face black o
    rw [count] at advance
    exact (isPeriodicPt_minimalPeriod face (displacedBlackOrbitRep face black o)).symm.trans advance
  · rw [reverseFaceAdvance_castSucc]
    change (face^[j.val+1]) (displacedBlackOrbitRep face black o) =
      face ((face^[j.val]) (displacedBlackOrbitRep face black o))
    exact iterate_succ_apply' ..

/-- The original signed edge read after each arrival slot. -/
def reverseBlackFaceSign (negative : E → Bool) (o : DisplacedBlackOrbit face black)
    (i : Fin (displacedBlackVisitTail face black o+1)) : Bool :=
  negative (displacedBlackVisitRead face black stable ⟨o,reverseFaceAdvance i⟩).val.1

/-- Each original edge contributes exactly one black dart. -/
def reverseBlackEdgeEquiv (contrasts : ∀ a : Dart E, black (reversePerm E a) = !black a) :
    {a : Dart E // black a = true} ≃ E where
  toFun a := a.val.1
  invFun e := ⟨blackBandDart black e,by
    have edge : (blackBandDart black e).1 = e := by unfold blackBandDart; split <;> rfl
    apply (blackBandDart_eq_iff black contrasts (blackBandDart black e)).mp
    rw [edge]⟩
  left_inv a := Subtype.ext ((blackBandDart_eq_iff black contrasts a.val).mpr a.prop)
  right_inv e := by
    change (blackBandDart black e).1 = e
    unfold blackBandDart
    split <;> rfl

private def reverseBlackFaceNextEquiv :
    DisplacedBlackVisit face black ≃ {a : Dart E // black a = true} :=
  (displacedBlackVisitEquiv face black stable).trans
    ((R.rotation * reversePerm E).subtypePerm fun a => by rw [stable])

/-- The original edge between each pair of consecutive black arrivals.
The ordered face scan counts every original edge once over any
symmetric edge tables. -/
theorem reverseBlackFaceWord_product_of {A K : Type} [CommMonoid K]
    (contrasts : ∀ a : Dart E, black (reversePerm E a) = !black a)
    (weight : E → A → A → K) (symm : ∀ e a b, weight e a b = weight e b a) (x : V → A) :
    let pin (o : DisplacedBlackOrbit face black) (i : Fin (displacedBlackVisitTail face black o+1)) :=
      x (G.dartPair (reversePerm E (displacedBlackVisitRead face black stable ⟨o,i⟩).val)).1
    (∏ o, ∏ i, weight (displacedBlackVisitRead face black stable ⟨o,reverseFaceAdvance i⟩).val.1
      (pin o i) (pin o (reverseFaceAdvance i))) =
        ∏ e, weight e (x (G.src e)) (x (G.dst e)) := by
  intro pin
  let factor (v : DisplacedBlackVisit face black) :=
    weight (displacedBlackVisitRead face black stable ⟨v.1,reverseFaceAdvance v.2⟩).val.1
      (pin v.1 v.2) (pin v.1 (reverseFaceAdvance v.2))
  trans (∏ v, factor v)
  · exact (Fintype.prod_sigma factor).symm
  let names := (reverseBlackFaceNextEquiv R black stable).trans (reverseBlackEdgeEquiv black contrasts)
  apply Fintype.prod_equiv names
  rintro ⟨o,i⟩
  let start := (displacedBlackVisitRead face black stable ⟨o,i⟩).val
  let next := (displacedBlackVisitRead face black stable ⟨o,reverseFaceAdvance i⟩).val
  have step : next = face start := displacedBlackVisitRead_advance R black stable o i
  have ends : (G.dartPair next).1 = (G.dartPair (reversePerm E start)).1 := by
    rw [step]
    exact R.rotation_host _
  have edge : names ⟨o,i⟩ = next.1 := congrArg Prod.fst step.symm
  change weight next.1 (x (G.dartPair (reversePerm E start)).1)
      (x (G.dartPair (reversePerm E next)).1) =
    weight (names ⟨o,i⟩) (x (G.src (names ⟨o,i⟩))) (x (G.dst (names ⟨o,i⟩)))
  rw [edge,← ends]
  rcases next with ⟨name,direction⟩
  cases direction
  · exact symm name _ _
  · rfl

/-- Every drawn rim factor is the actual source edge between the two
original corner arrivals, with its original signed weight. -/
theorem reverseBlackFaceWord_product {q : ℕ} (P : ProjectingHalf q)
    (contrasts : ∀ a : Dart E, black (reversePerm E a) = !black a)
    (negative : E → Bool) (x : V → Fin q) :
    let pin (o : DisplacedBlackOrbit face black) (i : Fin (displacedBlackVisitTail face black o+1)) :=
      x (G.dartPair (reversePerm E (displacedBlackVisitRead face black stable ⟨o,i⟩).val)).1
    (∏ o, ∏ i, faceEdgeSign (reverseBlackFaceSign R black stable negative o i)
      (P.H (pin o i) (pin o (reverseFaceAdvance i)))) =
        ∏ e, faceEdgeSign (negative e) (P.H (x (G.src e)) (x (G.dst e))) :=
  reverseBlackFaceWord_product_of R black stable contrasts (fun e a b => faceEdgeSign (negative e) (P.H a b))
    (fun e a b => congrArg (faceEdgeSign (negative e)) (P.symmetric a b)) x

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
