module

public import SymPlGH.Problem.Swept.SweptAssembledNativeCaps
public import SymPlGH.Problem.White.WhiteBigonClearedBodyTrace

/-!
# Read the entire cleared white-bigon region at the selected clock

The open map uses the actual common boundary and the original
old cap states, including components without leads. Its trace
uses the two retained original host reads of the same move.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing
open SymPlGH.NativeOwner SymPlGH.PhysicalPassage

variable {T C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (kind : T → C) (pass : ∀ a, Passages host (kind a))
  {X : C} (incoming : Passages host X) {word right leftDual : List T}
  (sides : word = right ++ leftDual) [ExactPairing X (tensorWord kind leftDual)]

/-- The two consecutive blocks of the literal cleared boundary
give the output and the genuine input dual of the region. -/
def openClearedRim (closed : 𝟙_ C ⟶ tensorWord kind word) : X ⟶ tensorWord kind right :=
  (λ_ X).inv ≫ completeCoupon (closed ≫ eqToHom (congrArg (tensorWord kind) sides) ≫
    (tensorWordAppend kind right leftDual).hom)

/-- Opening a natural closed rim state with a natural evaluation gives a natural map on the right
    word. -/
theorem openClearedRim_natural
    (closed : 𝟙_ C ⟶ tensorWord kind word)
    (square : Natural (unit host) (wordPassages kind pass word) closed)
    (evaluation : Natural (pair (wordPassages kind pass leftDual) incoming) (unit host) (ε_ X (tensorWord kind leftDual))) :
    Natural incoming (wordPassages kind pass right) (openClearedRim kind sides closed) := by
  have separated := natural_comp square (natural_comp (tensorWord_eqToHom_natural kind pass sides)
    (tensorWordAppend_natural kind pass right leftDual))
  exact natural_comp (natural_inverse (λ_ X) (natural_leftUnitor incoming)) (completeCoupon_natural _ separated evaluation)

end PlanarHom.MultiGraph.BodyContour

namespace SymPlGH.TwoSorted

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn BodyContour
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.PhysicalPassage
open CopyPartition SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort H)] [DecidableEq (D.SweptRegionLabel H)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk H)}
  {rimOrder : D.SweptWindowRimRow H} (rim : D.SweptSharedComponentRim H clear rimOrder)
  {host : Bool → MarkedOwnerCut.Category R embed}
  {kind : Dart (E × Bool) → MarkedOwnerCut.Category R embed} {pass : ∀ a, Passages host (kind a)}
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))
  {X : MarkedOwnerCut.Category R embed} (incoming : Passages host X)
  {right leftDual : List (D.SweptCutPort H)} (sides : rim.word = right ++ leftDual)
  [ExactPairing X (tensorWord (fun p : D.SweptCutPort H => kind p.val) leftDual)]
  (J : Chart R embed X) (K : Chart R embed (tensorWord (fun p : D.SweptCutPort H => kind p.val) right))
  (L : Chart R embed (host false)) {colour : L.Index ↪ (Fin l ⊕ Fin r)}
  {u v : ℕ} {inSide : Fin u → Bool} {outSide : Fin v → Bool}

local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort H
local notation "rimKind" => fun p : D.SweptCutPort H => kind (Subtype.val p)
local notation "rimPass" => fun p : D.SweptCutPort H => pass (Subtype.val p)
local notation "component" => D.sweptCutComponent H
local notation "Cat" => MarkedOwnerCut.Category R embed
local notation "M" => Matrix L.Index L.Index ℂ

end SymPlGH.TwoSorted
