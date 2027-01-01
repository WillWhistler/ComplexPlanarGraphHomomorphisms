module

public import SymPlGH.Paper.SharpCertificate.Theorem
public import SymPlGH.Paper.SharpCertificate.GradeOneJunctions

/-!
# Theorem 42.2 with wire types of dimension at most `n'^ℓ`, from strings without the closing pad

The junctions of grade one at `h` grades hold (`grade_one_junctions`), so the sharper bound of Theorem 42.2 and the
coverage of the sorted even branch by the parts within it rest only on strings without the closing pad
(`ClosingPadsDrop`): `sortedEven_cert_le_evenBoundSharp_of_drop`, `sortedEvenCoveredSharp_of_drop`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound SymPlGH.Assembly

/-- **Theorem 42.2 with wire types of dimension at most `n'^ℓ`**, given strings without the closing pad: at a
code of the sorted even branch denoting a sheet of finite raw type, a candidate of Lemma 45.1 passing the full
check has a cyclic datum and parts of code at most `evenBoundSharp c` that pass the even checks with a true
augmented sentence. -/
theorem sortedEven_cert_le_evenBoundSharp_of_drop (hD : ClosingPadsDrop) :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = Compile.Bal.Branch.sortedEven →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ (D : EvenParts) (w : PrimCert) (d : CycCode), Encodable.encode D ≤ evenBoundSharp c ∧ w ∈ primCands c ∧
          primaryCertFull c w = true ∧ cycOf c w = some d ∧
          evenValid moreQ c (some d) (D.shape moreQ c (some d)) = true ∧
          ((evenAug (D.shape moreQ c (some d)) (layOf (D.shape moreQ c (some d)))).compileV []).Holds
            (SymPlGH.Decision.RealTest.envOf L) :=
  sortedEven_cert_le_evenBoundSharp grade_one_junctions hD

/-- **The sorted even branch is covered by the parts within the sharper bound** (Theorem 42.2), given strings without
the closing pad. -/
theorem sortedEvenCoveredSharp_of_drop (hD : ClosingPadsDrop) : SymPlGH.Assembly.OuterJoin.SortedEvenCovered :=
  sortedEvenCoveredSharp_of grade_one_junctions hD

end SymPlGH.Decision.Even.Exist
