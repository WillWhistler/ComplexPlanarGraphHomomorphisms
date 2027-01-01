module

public import SymPlGH.Problem.Fielded.FieldedComponentParts
public import SymPlGH.Problem.ShoreRestrictionValue
public import SymPlGH.Problem.BlackFace.BlackFaceEvenPublicSeed
public import SymPlGH.Problem.ConnectedSourceBridge
public import SymPlGH.Statement.PlaneGraphConnectivityTransport

/-!
# Fielded component restrictions keep every local input

The graph selection keeps all incidences at every retained vertex.
Its typed fielded input inherits the complete ordered mark rows,
the degree law, the original shores and a plane drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH
open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open scoped Classical

variable {l r : ℕ} {P : SymPlGH.TwoSorted.Presentation l r}

/-- Local residue and degree parity survive restriction to any
closed selection, so no mark word is reconstructed from a value. -/
theorem fieldedEvenLaw_restrictToComponents (R : ResiduePalette P)
    (input : FieldedInput P) (law : FieldedEvenLaw R input)
    (S : input.graph.val.ClosedSelection (Classical.choose input.graph.property)) :
    FieldedEvenLaw R (input.restrictToComponents S) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v
    change ((input.leftMarks (S.leftNumbering v).val).map R.left_grade).sum % R.leftOrder =
      S.code.leftDegree v % R.leftOrder
    exact (law.1.1 (S.leftNumbering v).val).trans
      (congrArg (fun a => a % R.leftOrder) (S.leftDegree v).symm)
  · intro v
    change ((input.rightMarks (S.rightNumbering v).val).map R.right_grade).sum % R.rightOrder =
      S.code.rightDegree v % R.rightOrder
    exact (law.1.2 (S.rightNumbering v).val).trans
      (congrArg (fun a => a % R.rightOrder) (S.rightDegree v).symm)
  · rintro (v | v)
    · change Even (S.code.leftDegree v)
      exact (S.leftDegree v).symm ▸ law.2 (.inl (S.leftNumbering v).val)
    · change Even (S.code.rightDegree v)
      exact (S.rightDegree v).symm ▸ law.2 (.inr (S.rightNumbering v).val)

/-- The semantic fielded component at its original printed index. -/
def fieldedEvenComponent (R : ResiduePalette P) (input : FieldedEvenInput R)
    (i : Fin input.val.graph.completionComponentParts.length) : FieldedEvenInput R :=
  let S := input.val.graph.completionComponentSelection i
  ⟨input.val.restrictToComponents S,
    fieldedEvenLaw_restrictToComponents R input.val input.property S⟩

/-- Every declared vertex has an actual dart incident to it in the public map. -/
abbrev HasOriginalIncidences (input : PlaneInput) : Prop :=
  ∀ v : PublicExteriorSite input, ∃ d : Fin (publicBlockFaceMap input).dartCount,
    publicBlockFaceHost input d = v

/-- A connected plane map together with its coverage of the declared vertices. -/
abbrev FieldedEvenConnectedLaw (R : ResiduePalette P) (input : FieldedEvenEdgefulInput R) : Prop :=
  (publicBlockFaceMap input.val.val.graph).IsPlane ∧ HasOriginalIncidences input.val.val.graph

/-- A connected edgeful component, with every original site present in its plane map. -/
abbrev FieldedEvenConnectedInput (R : ResiduePalette P) :=
  Subtype (FieldedEvenConnectedLaw R)

/-- The bit encoding of `FieldedEvenConnectedInput R`. -/
abbrev fieldedEvenConnectedInputBits (R : ResiduePalette P) : BitEncoding (FieldedEvenConnectedInput R) :=
  BitEncoding.restrict (fieldedEvenEdgefulInputBits R) (FieldedEvenConnectedLaw R)

/-- A connected input is encoded as the underlying edgeful input. -/
@[simp] theorem fieldedEvenConnectedInputBits_encode (R : ResiduePalette P)
    (input : FieldedEvenConnectedInput R) :
    (fieldedEvenConnectedInputBits R).encode input = (fieldedEvenEdgefulInputBits R).encode input.val :=
  rfl

end SymPlGH.Record
