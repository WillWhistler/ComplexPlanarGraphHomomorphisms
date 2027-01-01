module

public import SymPlGH.Bridge.Map.MapPrimalRootChargeProduct
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeTriangular
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWord
public import SymPlGH.Core.Finite.FiniteGroupSignedChargeWord

/-!
# Symbolic words for physical primal charges

Each recovered parent-edge label is the evaluation of one ordered
formal word in the nonroot vertex charges. The word is independent
of the chosen finite group and its charge values; the theorem uses
the same physical child order as the tree-charge equivalence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- Formal charge letters for the parent edge of a physical vertex. -/
noncomputable def MapTreeCotreeCertificate.primalChargeWord
    (vertex : NumericMapVertex code) :
    List (NumericMapVertex code) :=
  certificate.primal.inverseChargeWordAt
    certificate.primalChildren
    (fun parent child hchild =>
      certificate.primalChildren_higherRank
        parent child hchild)
    (Finset.univ.sup certificate.primal.rank)
    (fun v => Finset.le_sup (Finset.mem_univ v))
    vertex

/-- The root product as signed charge letters, with one inverse
block for each selected child in the physical root rotation order. -/
noncomputable def MapTreeCotreeCertificate.primalRootChargeWord :
    List (NumericMapVertex code × Bool) :=
  certificate.primalRootChildren.flatMap fun child =>
    inversePositiveChargeWord
      (certificate.primalChargeWord child)

/-- The residual label at a physical dart as a signed word in
nonroot charges. Dual-tree darts contribute the empty word. -/
noncomputable def MapTreeCotreeCertificate.primalResidualChargeWord
    (dart : Fin code.dartCount) :
    List (NumericMapVertex code × Bool) :=
  if hselected : certificate.IsPrimalDart dart then
    let child := Classical.choose hselected
    if dart = certificate.primalDart child then
      inversePositiveChargeWord
        (certificate.primalChargeWord child)
    else positiveChargeWord
        (certificate.primalChargeWord child)
  else []

/-- Concatenate the physical residual words of a slot prefix. -/
noncomputable def MapTreeCotreeCertificate.primalResidualPrefixWord
    (slots : List (Fin code.dartCount)) :
    List (NumericMapVertex code × Bool) :=
  slots.flatMap certificate.primalResidualChargeWord

end SymPlGH.Bridge
