module

public import SymPlGH.Problem.Marked.MarkedSubstitutionSample

/-!
# Query the original residue value from a legal marked graph

After template substitution, the normalized graph is the complete
input to the original residue writer. Its certificate carries
planarity, shore typing and the residue equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork
open PlanarHom.TypedBipartiteContext (crossPolicy)
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {l r : ℕ} {P : Presentation l r}

private abbrev fields (P : Presentation l r) := P.leftFields.length+P.rightFields.length
private abbrev M (P : Presentation l r) : Fin 1 → Matrix (Fin (l+r)) (Fin (l+r)) P.field.K :=
  fun _ => Matrix.of (symmetricBlock P.block)
private abbrev U (P : Presentation l r) :=
  extendedUnaries P.fieldUnary (domains colourSide)
private abbrev fieldBits (P : Presentation l r) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
