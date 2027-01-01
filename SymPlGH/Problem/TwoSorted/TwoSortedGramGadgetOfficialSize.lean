module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficialWord
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetPlane
public import SymPlGH.Problem.TwoSorted.TwoSortedEncodingProperties
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Statement.EncodingSize

/-!
# Size of the official two-centre binary-CSP query word

The query has four two-slot constraints per source edge. Its vertex
header and every endpoint index are paid for by the checked source
encoding. This bounds the actual challenge word, not only the labelled
two-sorted graph word.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open BinaryPlanarCSP.Statement
open SymPlGH.Problem.GraphMatrix

private theorem encodeList_length {α : Type}
    (encode : α → List Alphabet) (items : List α) :
    (PlanarCounting.Statement.encodeList encode items).length =
      2 + items.length + (items.map fun item => (encode item).length).sum := by
  induction items with
  | nil => simp [PlanarCounting.Statement.encodeList]
  | cons item items ih =>
      simp [PlanarCounting.Statement.encodeList, List.flatMap_cons,
        List.length_append] at ih ⊢
      omega

end SymPlGH.TwoSorted
