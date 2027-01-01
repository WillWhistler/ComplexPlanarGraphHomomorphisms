module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalValue

/-!
# Close the selected checkerboard face

Contracting the selected boundary table commutes with the one
colour choice per original site. The resulting closed value
contains one contracted host word per black face, one signed
factor per negative edge, and the exact marked weight per site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
variable (seed : PublicBlackDart source.graph)

abbrev BlackFacePhysicalClosedScalar.colours := PublicBlockAssignment source.graph l r
open BlackFacePhysicalClosedScalar
abbrev signs := PublicNegativeEdge source.graph success
abbrev BlackFacePhysicalClosedScalar.faces := PublicCheckerboardTrace source.graph seed
abbrev BlackFacePhysicalClosedScalar.ports := PublicCheckerboardBoundary source.graph success seed
abbrev BlackFacePhysicalClosedScalar.width := publicCheckerboardTraceWidth source.graph seed
local notation "Neg" => computedPublicNegativeEdge source.graph success

variable (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K) (signed : Fin l → Fin r → P.field.K)
variable (trace : ∀ f : faces source seed, (Fin (width source seed f) → Domain d) → P.field.K)
variable (close : (ports source success seed → Domain d) → P.field.K)

abbrev BlackFacePhysicalClosedScalar.leaf := checkerboardPlacedLeaf source success seed basis primal dual

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

/-- The original marked colour sum after closing every face,
including the selected face in its literal boundary order. -/
def checkerboardPlacedClosedScalar : P.field.K :=
  ∑ sigma : colours source,
    (∏ v, checkerboardPublicMoment source leftPhase rightPhase sigma v) *
    (∏ e : signs source success, checkerboardNegativeEdgeValue source Neg signed sigma e) *
    (∏ f : faces source seed, ∑ word : Fin (width source seed f) → Domain d,
      trace f word * ∏ i, leaf source success seed basis primal dual sigma (.inr ⟨f,i⟩) (word i)) *
    (∑ word : ports source success seed → Domain d,
      close word * ∏ b, leaf source success seed basis primal dual sigma (.inl b) (word b))

end SymPlGH.Record
