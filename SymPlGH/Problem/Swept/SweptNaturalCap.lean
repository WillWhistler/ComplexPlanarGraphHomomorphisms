module

public import SymPlGH.Problem.Swept.SweptRegionCapBody
public import SymPlGH.Problem.NaturalRibbonBody
public import SymPlGH.Problem.Body.BodyCapComposite

/-!
# Sew the measured old body and close the same cap word

Each socket in the contour is read as its original directed
occurrence. The body expression keeps the exact original sites,
and the residual caps leave only the measured exterior lead word.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

variable {A B C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- Read the same ordered tensor under the cap's change of addresses. -/
def tensorWordRelabel (kind : B → C) (address : A → B) :
    ∀ word : List A, tensorWord kind (word.map address) ≅ tensorWord (kind ∘ address) word
  | [] => Iso.refl _
  | a :: rest => Iso.refl (kind (address a)) ⊗ᵢ tensorWordRelabel kind address rest

/-- Relabelling the letters of a tensor word is natural for the passages. -/
theorem tensorWordRelabel_natural (kind : B → C) (pass : ∀ b, Passages host (kind b))
    (address : A → B) (word : List A) :
    Natural (wordPassages kind pass (word.map address))
      (wordPassages (kind ∘ address) (fun a => pass (address a)) word)
      (tensorWordRelabel kind address word).hom := by
  induction word with
  | nil => exact natural_id (unit host)
  | cons a rest prior => exact natural_tensor (natural_id (pass (address a))) prior

end PlanarHom.MultiGraph.BodyContour

namespace PlanarHom.MultiGraph.PlaneDrawing

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

local notation "Site" => V ⊕ E
local notation "Edge" => E × Bool
local notation "Port" => Dart Edge ⊕ D.SweptCutPort W
local notation "original" => D.sweptCapOriginalDart W

variable {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))

/-- The body placed at the measured cap is sewn from the selected
original sites and wires before the residual caps are closed. -/
structure NaturalSweptRegionBody {root : Site} (P : D.SweptRegionCapPlacement W root)
    (coupons : NaturalRibbonCoupons P.plates P.bands (D.sweptRegionComponent W root).vertices kind pass) where
  owners : List Site
  state : 𝟙_ C ⟶ tensorWord kind P.darts
  sewn : NaturalRibbonSewing coupons pairings P.tree owners P.darts state

variable {pairings} {root : V ⊕ E} {P : D.SweptRegionCapPlacement W root}
  {coupons : NaturalRibbonCoupons P.plates P.bands (D.sweptRegionComponent W root).vertices kind pass}

namespace NaturalSweptRegionBody

variable (body : NaturalSweptRegionBody pairings P coupons)

local notation "capKind" => kind ∘ original
local notation "capPass" => fun a => pass (original a)

/-- Rewrite the body on the genuine named cap row. The order and
the wire occurrences are inherited from the measured forest. -/
def uncapped : 𝟙_ C ⟶ tensorWord capKind P.contour.ports :=
  body.state ≫ eqToHom (congrArg (tensorWord kind) P.originalDarts_ports.symm) ≫
    (tensorWordRelabel kind original P.contour.ports).hom

/-- The uncapped contour map is natural for the passages. -/
theorem uncapped_natural
    (evaluation : ∀ e s, letI := pairings e s
      Natural (pair (pass (e,s)) (pass (e,!s))) (unit host) (ε_ (kind (e,!s)) (kind (e,s)))) :
    Natural (unit host) (wordPassages capKind capPass P.contour.ports) body.uncapped := by
  exact natural_comp (body.sewn.natural evaluation)
    (natural_comp (tensorWord_eqToHom_natural kind pass P.originalDarts_ports.symm)
      (tensorWordRelabel_natural kind pass original P.contour.ports))

end NaturalSweptRegionBody

variable [Finite V] [Finite E]

end PlanarHom.MultiGraph.PlaneDrawing
