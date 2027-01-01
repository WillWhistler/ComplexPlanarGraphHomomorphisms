module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The cable of the realized passages of a word through the letters of the wire (Lemma 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.17 (`r_(J,C)`, the passage of the pair through the third letter).

For a word `V` over the alphabet of the cell with an actual projection `e_V` and actual passages `P_b` through the
letters `W`, `Wᵛ`:

* `wordCable`: the cable of the passages through the letters of a list, with the projection on the empty list, an
  actual map (`wordCable_actual`);
* `letterCable_wordCable`: **the cable of the realized passages through the record letters is the realization of the
  cable**, when the realized passage through each letter is the realization of `P_b`. For the pair `V = U ⊗ U` with the
  passages of the pair through a letter this is the cable of `r_(J,C)` through the letters of the third factor.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {V : Detectors.Alpha.AWords (LObjY)} (eV : V ⟶ V)
  (P : ∀ b : Bool, V ⊗ wireLetterWord Y b ⟶ wireLetterWord Y b ⊗ V)

set_option maxHeartbeats 430000 in
/-- **The cable of passages of a word through the letters of a list**: through each letter in turn, with the
projection on the empty list. -/
def wordCable (l : List Bool) : V ⊗ wireListWord Y l ⟶ wireListWord Y l ⊗ V :=
  List.rec (motive := fun l => V ⊗ wireListWord Y l ⟶ wireListWord Y l ⊗ V)
    ((ρ_ V).hom ≫ eV ≫ (λ_ V).inv)
    (fun b l c => (α_ V (wireLetterWord Y b) (wireListWord Y l)).inv ≫ (P b ▷ wireListWord Y l) ≫
      (α_ (wireLetterWord Y b) V (wireListWord Y l)).hom ≫ (wireLetterWord Y b ◁ c) ≫
        (α_ (wireLetterWord Y b) (wireListWord Y l) V).inv) l

without_info_trees
variable {eV P} (heV : eV.hom ∈ (EActY).actual) (hP : ∀ b, (P b).hom ∈ (EActY).actual)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
