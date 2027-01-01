module

public import SymPlGH.Problem.BlackFace.BlackFacePreservedDarts
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedRecovery
public import SymPlGH.Diagram.CodeOrientedSubstitutionPortOrigins
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk
/-!
# Copying the payload at a surviving graft dart

Shape substitution leaves the labels of all internal surviving host
vertices unchanged. The original low dart prefix has those vertices
as its flag origins, so the same equality holds at numbered darts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram

/-- Oriented insertion inputs with word labels. -/
abbrev WordInsertion := LabelledCode.ValidOrientedInsertionInputDependent (fun _ => FaceHostWord)

private abbrev printed (request : WordInsertion) := LabelledCode.insertOrientedDependent request

end SymPlGH.Record
