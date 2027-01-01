module

public import SymPlGH.Problem.Marked.MarkedSubstitutionSample
public import SymPlGH.Problem.Binary.BinaryLeftOpenResidue
public import PlanarHom.GraphDegreeSemantics

/-!
# Read the residue law in the original occurrence numbering

The raw degree counts both ends of each occurrence. Reorientation and
shore numbering retain that incidence count at each original vertex.
The mark sum is read from the literal list at the same vertex.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.GraphDegreeMachines (degree degree_sum)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

abbrev MarkedBodyResidueRead.fields (P : Presentation l r) := P.leftFields.length + P.rightFields.length
open MarkedBodyResidueRead

/-- The residue order of a vertex. -/
def markedBodyOrder (R : ResiduePalette P) (g : MixedCode) (v : ℕ) : ℕ :=
  if MarkedBodyCode.numericSide (fields P) g v then R.rightOrder else R.leftOrder

/-- The residue grade of a vertex. -/
def markedBodyGrade (R : ResiduePalette P) (g : MixedCode) (v : ℕ) : ℕ :=
  let marks := MarkedBodyCode.labelsAt (fields P) g v
  if MarkedBodyCode.numericSide (fields P) g v then
    ((marks.map (· - P.leftFields.length)).map
      (fun n => if h : n < P.rightFields.length then R.right_grade ⟨n,h⟩ else 0)).sum
  else
    (marks.map (fun n => if h : n < P.leftFields.length then R.left_grade ⟨n,h⟩ else 0)).sum

namespace MarkedBodyCode

private abbrev side (input : MarkedBodyCode P) : Fin input.val.vertices → Bool :=
  fun v => numericSide (fields P) input.val v.val

end MarkedBodyCode

end SymPlGH.TwoSorted
