module

public import SymPlGH.Assembly.FrontierAssembly
public import SymPlGH.Assembly.OrdinaryCovered
public import SymPlGH.Evaluation.Ordinary.Record.RecordsFromCutGauge
public import SymPlGH.Even.Direct.LabelledRouteDataAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameFactsRefined
public import SymPlGH.Decision.Compile.Bal.Graded.OddComplete
public import SymPlGH.Decision.Compile.Bal.OddCol.OddInts

/-!
# The dichotomy and the decidability statement at the inputs of the three evaluators

Theorems A and 45.2, Sections 14, 15 and 17.

The frontier of the two statements (`statements_of_frontier`) has five inputs. One of them, completeness of the
ordinary rows, holds (`ordinaryRows_completeB`). The other four follow from the inputs of their evaluators:

* the records input from the record tags with the inputs at the cut at every presentation of the normal form
  (`CutInputsEveryP`), with the records assembly at the cut on blocks of type Q (`Ribbon.CutAssemblyQExists`) and on
  balanced blocks of type M with odd matrix units (`Ribbon.CutAssemblyOddExists`), through `recordsFromCut`;
* the labelled input from the statements of the record route at every entrance of every even datum
  (`RouteInputsEveryEntrance`, through `labelled_of_routeOpenInputs`);
* the odd compiled choice from the codes at every cell, the parts of the complete entries and the programs of the cap
  tests (`CompiledChoiceOpenInputs`, through `atCompiledChoicePos_of_openInputs`);
* the sorted odd branch from soundness and completeness of the graded odd specification at the integers `oddInts`
  with the bound `oddGB` (`SortedOddSoundComplete`).

So both statements hold at these inputs (`statements_of_openInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.Decision.Bounded SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.OddCol (oddInts oddGB)
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Parity

/-- **The record tags with the inputs at the cut at every presentation of the normal form** (Lemma 17.27): the
premise of `RecordsFromCut`. -/
def CutInputsEveryP : Prop :=
  ∀ {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
    2 ≤ Lf.rowSize → 2 ≤ Lf.order →
    ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, Nonempty (Ribbon.CutRecordInputs T)

/-- **The statements of the record route at every entrance of every even datum** (Lemma 14.38): at every even datum with
a framed cyclic presentation of finite raw type and a conjugation with roots, every entrance of the route has its
untwisted word nodes, its witness and its entry at the respelled final states. -/
def RouteInputsEveryEntrance : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
      ∀ raw : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ E : SymPlGH.Record.Direct.EvenRouteEntrance D C, E.OpenInputs raw

/-- **Soundness and completeness of the graded odd specification** (Theorems 44.2 and 44.4) at the integers
`oddInts` and the bound `oddGB`: the inputs `hsoS` and `hsoC` of the sorted odd branch. -/
def SortedOddSoundComplete : Prop :=
  BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSize oddInts
      (fun c => OddCol.reqLenLib (oddInts c)) fun c => oddGB (oddInts c))
      (oddCSize_computable OddCol.oddInts_computable (OddCol.reqLenLib_computable.comp OddCol.oddInts_computable)
        OddCol.oddGB_oddInts_computable)) .sortedOdd ∧
    BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSize oddInts
      (fun c => OddCol.reqLenLib (oddInts c)) fun c => oddGB (oddInts c))
      (oddCSize_computable OddCol.oddInts_computable (OddCol.reqLenLib_computable.comp OddCol.oddInts_computable)
        OddCol.oddGB_oddInts_computable)) .sortedOdd

/-- **The dichotomy and the decidability statement at the inputs of the three evaluators**
(Theorems A and 45.2): from the inputs at the cut at every presentation of the normal form with the
records assembly at the
cut on blocks of type Q and on balanced blocks of type M with odd matrix units, the statements of the record route at
every entrance of every even datum, the inputs of the odd record evaluation at the support pairs, and soundness and
completeness of the graded odd specification. The ordinary rows are complete (`ordinaryRows_completeB`). -/
theorem statements_of_openInputs (cut : CutInputsEveryP) (hQ : Ribbon.CutAssemblyQExists)
    (hO : Ribbon.CutAssemblyOddExists) (route : RouteInputsEveryEntrance)
    (choice : SymPlGH.Evaluation.Odd.Record.CompiledChoiceOpenInputs) (sorted : SortedOddSoundComplete) :
    DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement :=
  statements_of_frontier (recordsFromCut hQ hO cut) (SymPlGH.Record.Direct.labelled_of_routeOpenInputs route)
    (SymPlGH.Evaluation.Odd.Record.atCompiledChoicePos_of_openInputs choice) ordinaryRows_completeB
    sorted.1 sorted.2

end SymPlGH.Assembly.OuterJoin
