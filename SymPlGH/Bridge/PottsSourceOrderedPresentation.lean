module

public import SymPlGH.Bridge.PottsSourceOrderedPortRowsProgram
public import SymPlGH.Bridge.PottsNumericOrderedPortRowSemantics
public import SymPlGH.Source.Map.MapCanonicalOrbitRows

/-!
# The source-paid ordered-port rows present the official map

The TM2 row writer computes the numeric image of a complete ordered
map presentation. Its proof certificate preserves the original public
dart numbering, rotation, and pairing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Diagram

/-- The vertex representatives program returns certified representatives. -/
theorem pottsSourceVertexRepresentativesProgram_certificate
    (input : PlanarPottsInput) :
    pottsSourceVertexRepresentativesProgram.run input =
      (canonicalOrbitSeeds
        (input.val.rotationPermutation input.property.1)).map Fin.val := by
  rw [pottsSourceVertexRepresentativesProgram_correct]
  have hrotation : input.val.rotation =
      (input.val.rotationPermutation input.property.1 :
        Fin input.val.dartCount → Fin input.val.dartCount) :=
    funext (input.val.rotationPermutation_apply input.property.1)
  simp only [canonicalOrbitSeeds]
  congr 1

/-- A deterministic, proof-carrying ordered incidence presentation of
an official planar three-colouring input. -/
noncomputable def pottsSourceOrderedPresentation
    (input : PlanarPottsInput) : MapOrderedShapePresentation input.val :=
  (input.val.canonicalOrderedRowsCertificate input.property.1).toPresentation

/-- The map of the ordered presentation is the input map. -/
@[simp] theorem pottsSourceOrderedPresentation_toMapCode
    (input : PlanarPottsInput) :
    (pottsSourceOrderedPresentation input).toEmbeddedShapeCode.toMapCode =
      input.val := by
  exact MapOrderedShapePresentation.toEmbeddedShapeCode_toMapCode _

end SymPlGH.Bridge
