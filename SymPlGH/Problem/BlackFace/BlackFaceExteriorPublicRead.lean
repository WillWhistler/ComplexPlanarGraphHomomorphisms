module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorDiagram
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorCouponTables
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorPublicFactors

/-!
# The public assignment expansion of the literal excised host

The exact port-numbering certificate names each signed arm and
face occurrence. Local coupon reads then give the open public
value after contracting every unexposed wire. The exposed word
is preserved in the order of the actual hub.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget SymPlGH.TwoSorted
open scoped BigOperators
open Classical

/-- The boundary of the actual excised shape. -/
abbrev SelectedFaceExteriorBoundary (input : NumberedFaceGraftInput) :=
  let request := selectedFaceGraftRequest input
  Fin (request.host.shape.boundaryCount + request.host.shape.arity request.removed)

section

variable {l r d n : ℕ} {P : Presentation l r}
variable (source : FieldedInput P) (basis : Domain d ≃ Fin l × Fin l)
variable (column dualColumn : Fin l → Fin r → P.field.K)
variable {Face : Type} [Fintype Face] (size : Face → ℕ)
variable (rows : Face → List (ℕ × FaceHostWord)) (width : ∀ f, size f+1 = (rows f).length)
variable (row : List (ℕ × FaceHostWord)) (count : n+1 = row.length)
variable (input : NumberedFaceGraftInput)
variable (cut : n+1 = (selectedFaceGraftRequest input).host.shape.arity (selectedFaceGraftRequest input).removed)

variable (negative : Fin source.graph.val.edges.length → Bool)

/-- The endpoints give the literal source vertex at each signed arm. -/
def publicNegativeEdgeLeft (e : NegativePublicEdge source negative) : PublicBlockVertex source.graph :=
  (source.graph.val.toGraph (Classical.choose source.graph.property)).src e.val

/-- The right endpoint of a negative public edge. -/
def publicNegativeEdgeRight (e : NegativePublicEdge source negative) : PublicBlockVertex source.graph :=
  (source.graph.val.toGraph (Classical.choose source.graph.property)).dst e.val

end

section

variable {l r d n : ℕ} {P : Presentation l r}
variable (source : FieldedInput P) (basis : Domain d ≃ Fin l × Fin l)
variable (column dualColumn : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (negative : Fin source.graph.val.edges.length → Bool) (negativeCoupon : Fin l → Fin r → P.field.K)
variable {Face : Type} [Fintype Face] (size : Face → ℕ)
variable (rows : Face → List (ℕ × FaceHostWord)) (width : ∀ f, size f+1 = (rows f).length)
variable (row : List (ℕ × FaceHostWord)) (count : n+1 = row.length)
variable (input : NumberedFaceGraftInput)
variable (decode : (arity : ℕ) → FaceHostWord → Signature P.field.K d arity)
variable (cut : n+1 = (selectedFaceGraftRequest input).host.shape.arity (selectedFaceGraftRequest input).removed)

variable (number : (selectedFaceExteriorDiagram input decode).PairedWireNumbering
  (CheckerboardExteriorWires (NegativePublicEdge source negative) Face (fun f => size f+1)))
variable (Choice : (selectedFaceExteriorDiagram input decode).Vertex → Type) [∀ v, Fintype (Choice v)]
variable (place : (∀ v, Choice v) ≃ PublicBlockAssignment source.graph l r)
variable (coupon : ∀ v, Choice v → Signature P.field.K d ((selectedFaceExteriorDiagram input decode).arity v))
variable (siteOfLeaf : CheckerboardExteriorLeaf (SelectedFaceExteriorBoundary input) Face (fun f => size f+1) →
  PublicBlockVertex source.graph)
variable (leftCode rightCode : PublicBlockAssignment source.graph l r → NegativePublicEdge source negative → Domain d)
variable (signedTable : NegativePublicEdge source negative → Domain d → Domain d → P.field.K)

end
end SymPlGH.Record
