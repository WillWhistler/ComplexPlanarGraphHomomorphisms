module

public import SymPlGH.Problem.Body.BodyTreeWordAttach
public import SymPlGH.Problem.Measured.MeasuredForestContour

/-!
# Natural tensors on the actual old ribbon body

The root and child states refer to the installed coupon at the
measured original ports. The two sides of each contracted wire
are its original directed occurrences.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.PlaneDrawing

open CategoryTheory MonoidalCategory ExactPairing Set
open Kasteleyn BodyContour SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {R : E → Set Plane}
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart E → C} {pass : ∀ a, Passages host (kind a)}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U v)}
  {strip : ∀ e, ExactDrawingEdgeStrip plate e (R e)}

/-- The state of a natural ribbon body. -/
abbrev NaturalRibbonState (kind : Dart E → C) (pass : ∀ a, Passages host (kind a))
    (word : List (Dart E)) :=
  {f : 𝟙_ C ⟶ tensorWord kind word // Natural (unit host) (wordPassages kind pass word) f}

/-- The fixed local coupon, read at a measured root or at the
original incoming seam. The state on either row includes both
physical squares. -/
structure NaturalRibbonCoupons
    (plate : ∀ v, ExactDrawingVertexDisk D v (U v))
    (strip : ∀ e, ExactDrawingEdgeStrip plate e (R e))
    (sites : Set V) (kind : Dart E → C) (pass : ∀ a, Passages host (kind a)) where
  root : ∀ v ∈ sites, ∀ row : NumberedRimCapMeasure (plate v).chart
    (fun a : {a : Dart E // (G.dartPair a).1 = v} => (strip a.val.1).capArc a.val.2),
    NaturalRibbonState kind pass (List.ofFn (fun i => (row.label i).val))
  child : ∀ (a : Dart E), (G.dartPair a).2 ∈ sites → ∀ word : List (Dart E),
    OriginalRibbonBranch plate strip a word → NaturalRibbonState kind pass ((a.1,!a.2) :: word)

variable {sites : Set V} (coupons : NaturalRibbonCoupons plate strip sites kind pass)
  (pairings : ∀ (e : E) (s : Bool), ExactPairing (kind (e,!s)) (kind (e,s)))

/-- An expression for the measured tree. Only a literal root
state and the states at original grafted heads can occur in it. -/
inductive NaturalRibbonSewing :
    (part : SelectedSubgraph G) → (owners : List V) → (word : List (Dart E)) →
      (𝟙_ C ⟶ tensorWord kind word) → Prop
  | root (v : V) (live : v ∈ sites)
      (row : NumberedRimCapMeasure (plate v).chart
        (fun a : {a : Dart E // (G.dartPair a).1 = v} => (strip a.val.1).capArc a.val.2)) :
      NaturalRibbonSewing (SelectedSubgraph.singletonOwner v) [v]
        (List.ofFn (fun i => (row.label i).val)) (coupons.root v live row).val
  | graft (part : SelectedSubgraph G) (a : Dart E) (live : (G.dartPair a).2 ∈ sites)
      (tail : (G.dartPair a).1 ∈ part.vertices) (head : (G.dartPair a).2 ∉ part.vertices)
      (front child back : List (Dart E)) (branch : OriginalRibbonBranch plate strip a child)
      {owners : List V} {parent : 𝟙_ C ⟶ tensorWord kind (front ++ a :: back)}
      (previous : NaturalRibbonSewing part owners (front ++ a :: back) parent) :
      letI := pairings a.1 a.2
      NaturalRibbonSewing (part.attachOccurrence a.1) (owners ++ [(G.dartPair a).2])
        (front ++ (child ++ back))
        (parent ≫ attachRootedWord kind front child back a (a.1,!a.2) (coupons.child a live child branch).val)

namespace NaturalRibbonSewing

variable {coupons pairings} {part : SelectedSubgraph G} {owners : List V} {word : List (Dart E)}
  {f : 𝟙_ C ⟶ tensorWord kind word}

/-- The typed state satisfies both squares by applying the cap
law at the same oriented original connector as the measured graft. -/
theorem natural (D : NaturalRibbonSewing coupons pairings part owners word f)
    (evaluation : ∀ e s, letI := pairings e s
      Natural (pair (pass (e,s)) (pass (e,!s))) (unit host) (ε_ (kind (e,!s)) (kind (e,s)))) :
    Natural (unit host) (wordPassages kind pass word) f := by
  induction D with
  | root v live row => exact (coupons.root v live row).property
  | graft part a live tail head front child back branch previous prior =>
    rcases a with ⟨e,s⟩
    let orientedPairing := pairings e s
    exact natural_comp prior (attachRootedWord_natural kind pass front child back (e,s) (e,!s)
      _ (coupons.child (e,s) live child branch).property (evaluation e s))

end NaturalRibbonSewing
end PlanarHom.MultiGraph.PlaneDrawing
