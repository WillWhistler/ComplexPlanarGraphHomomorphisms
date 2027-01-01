module

public import SymPlGH.Problem.BlackFace.BlackFaceHostPatch
public import SymPlGH.Source.ShapeSplitBoundaryMap
public import SymPlGH.Source.Substitution.RotationSplice
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Diagram.CodeGlueFoldFarPairing
public import SymPlGH.Diagram.CodeDisjoint
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.Permutation.PermutationWalk
public import SymPlGH.Diagram.OrderedGadgetCircleFreeBoundary
public import SymPlGH.Source.CanonicalMapPermutations
/-!
# Physical connectivity of the trace comb

Split the outer boundary into individual leaves before testing
connectivity. The comb is made by joining distinct components along
one wire at a time, including the zero-product case.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge

variable {K : Type} {d : ℕ}

private theorem codePort_val {width : ℕ} (patch : OrderedGadget K d width) (p : Fin width) :
    (patch.codePort p).val = p.val := by
  rw [← patch.boundaryEquiv_val (patch.codePort p)]
  exact congrArg Fin.val (patch.boundaryEquiv.apply_symm_apply p)

end SymPlGH.Record
