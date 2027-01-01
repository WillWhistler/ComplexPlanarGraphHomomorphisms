module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalWireAssignments
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalColourChoices
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorPublicRead

/-!
# The assignment expansion of the written checkerboard exterior

The actual written wire coordinates index every negative arm and
each separate original face visit. Ordered local tables supply a
marked field moment, two class selectors at each signed edge, and
the primal and dual coefficients of each host leaf.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

section Positions

variable (input : PlaneInput)
abbrev BlackFacePhysicalValue.map := publicBlockFaceMap input
open BlackFacePhysicalValue
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

/-- The leaves of the public checkerboard exterior. -/
abbrev PublicCheckerboardLeaf :=
  CheckerboardExteriorLeaf (PublicCheckerboardBoundary input success seed) (PublicCheckerboardTrace input seed)
    (publicCheckerboardTraceWidth input seed)

/-- The primal and dual leaf tables read the old corner of the
actual physical occurrence. Each repeated visit is kept. -/
def publicCheckerboardLeafCorner : PublicCheckerboardLeaf input success seed → PublicBlackDart input
  | .inl b => publicCheckerboardContourAt input success seed (publicCheckerboardBoundaryIndex input success seed b)
  | .inr ⟨f,j⟩ => publicCheckerboardContourAt input success (publicCheckerboardUnopenedSeed input seed f) j

/-- Read the original site incident with this physical leaf. -/
def publicCheckerboardLeafSite (leaf : PublicCheckerboardLeaf input success seed) :
    PublicExteriorSite input :=
  publicBlockFaceHost input (publicCheckerboardLeafCorner input success seed leaf).val

end Positions

section PublicValue

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
abbrev BlackFacePhysicalValue.graph := source.graph
open BlackFacePhysicalValue
abbrev BlackFacePhysicalValue.blockMap := publicBlockFaceMap (graph source)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (blockMap source))).1 = true)
variable (seed : PublicBlackDart (graph source))

abbrev BlackFacePhysicalValue.Shape := publicCheckerboardShape (graph source) success seed
abbrev BlackFacePhysicalValue.V := Fin (Shape source success seed).vertexCount
private abbrev Boundary := PublicCheckerboardBoundary (graph source) success seed
abbrev BlackFacePhysicalValue.Edges := PublicNegativeEdge (graph source) success
abbrev BlackFacePhysicalValue.Faces := PublicCheckerboardTrace (graph source) seed
abbrev BlackFacePhysicalValue.width := publicCheckerboardTraceWidth (graph source) seed
abbrev BlackFacePhysicalValue.colouring := PublicBlockAssignment (graph source) l r

variable (basis : Domain d ≃ Fin l × Fin l)
variable (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (negativeCoefficient : Fin l → Fin r → P.field.K)
variable (trace : ∀ f : Faces source seed, (Fin (width source seed f) → Domain d) → P.field.K)

local notation "Neg" => computedPublicNegativeEdge (graph source) success
local notation "Leaf" => PublicCheckerboardLeaf (graph source) success seed
local notation "colourPlace" => publicCheckerboardColourChoices (graph source) success seed l r
local notation "LocalChoice" => PublicCheckerboardChoice (graph source) success seed l r
local notation "finiteChoice" => publicCheckerboardChoiceFintype (graph source) success seed l r

/-- The ordered matrix coordinate at one original corner, in
the fixed field of the marked input presentation. -/
def checkerboardPlacedLeaf (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
    (sigma : colouring source) (p : Leaf) (pin : Domain d) : P.field.K :=
  let origin := (publicCheckerboardLeafCorner (graph source) success seed p).val
  let host := publicBlockFaceHost (graph source) origin
  let read (column : Fin l → Fin r → P.field.K) (value : Fin l) :=
    host.elim (fun v => if value = sigma.1 v then 1 else 0) (fun v => column value (sigma.2 v))
  read primal (basis pin).1 * read dual (basis pin).2

variable (table : ∀ v : V source success seed, Signature P.field.K d ((Shape source success seed).arity v))
private abbrev diagram
    (tables : ∀ v : V source success seed, Signature P.field.K d ((Shape source success seed).arity v)) :
    HalfEdge P.field.K d (Boundary source success seed) :=
  publicCheckerboardDiagram (graph source) success seed tables
variable (coupon : ∀ v : V source success seed,
  PublicCheckerboardChoice (graph source) success seed l r v →
  Signature P.field.K d ((Shape source success seed).arity v))
variable (leftCode rightCode : colouring source → Edges source success → Domain d)
variable (signedTable : Edges source success → Domain d → Domain d → P.field.K)

end PublicValue
end SymPlGH.Record
