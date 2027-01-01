module

public import SymPlGH.Paper.SharpCertificate.Covered
public import SymPlGH.Paper.SharpCertificate.ClosingPads

/-!
# Theorem 42.2 with wire types of dimension at most `n'^ℓ`

With the junctions of grade one at `h = ℓ/2` grades and the strings without their closing pads
(`closingPadsDrop`), the even certificate of Theorem 42.2 has `ℓ/2` grades and every wire type of dimension at most
`n'^ℓ`, `ℓ` the period and `n' = n^4`: its parts are bounded by `evenBoundSharp`
(`sortedEven_cert_le_evenBoundSharp'`), and the list of the parts within this bound covers the sorted even branch
(`sortedEvenCoveredSharp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound SymPlGH.Assembly

/-- **Theorem 42.2, with wire types of dimension at most `n'^ℓ`**: at a code of the sorted even branch denoting a
sheet of finite raw type, a candidate of Lemma 45.1 passing the full check has a cyclic datum and parts of code at
most `evenBoundSharp c` (the bound of a frame with `ℓ/2` grades whose wire types have dimension at most `n'^ℓ`) that
pass the even checks with a true augmented sentence. -/
theorem sortedEven_cert_le_evenBoundSharp' :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = Compile.Bal.Branch.sortedEven →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ (D : EvenParts) (w : PrimCert) (d : CycCode), Encodable.encode D ≤ evenBoundSharp c ∧ w ∈ primCands c ∧
          primaryCertFull c w = true ∧ cycOf c w = some d ∧
          evenValid moreQ c (some d) (D.shape moreQ c (some d)) = true ∧
          ((evenAug (D.shape moreQ c (some d)) (layOf (D.shape moreQ c (some d)))).compileV []).Holds
            (SymPlGH.Decision.RealTest.envOf L) :=
  sortedEven_cert_le_evenBoundSharp_of_drop closingPadsDrop

/-- **Theorem 42.2: the sorted even branch is covered by the parts within the bound `n'^ℓ`** on the dimension of the
wire types, with `ℓ/2` grades. -/
theorem sortedEvenCoveredSharp : SymPlGH.Assembly.OuterJoin.SortedEvenCovered :=
  sortedEvenCoveredSharp_of_drop closingPadsDrop

end SymPlGH.Decision.Even.Exist
