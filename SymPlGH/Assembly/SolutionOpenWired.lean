module

public import SymPlGH.Assembly.SolutionOpenOf
public import SymPlGH.Assembly.CutInputsEvery
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSectorVac
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperPins
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitDataExistOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTSlotTablesOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPinRuleSorted
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyCutsOwn
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLiftCore
public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2CopyCutsHL
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf
public import SymPlGH.Assembly.CellsJBinderOf
public import SymPlGH.Evaluation.Odd.Record.CellsJBaseInputs
public import SymPlGH.Assembly.CellsJScaledPlaceDiagEvery
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagOfWhole
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiveUnitColumn
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRw
public import SymPlGH.Assembly.CellsJCutPlaceActions
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsZ
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Assembly.Notation

/-!
# The dichotomy and the decidability statement from the open parts of the data of the routes

At the opening datum of every presentation the vacuum pin reads as the range of the neutral sector at the cut
(`cutSectorVacPinAt`), which gives the pin data of the super points (`cutFermionSuperPinsAt_of`) and hence the shared
data of the records assembly at the fermionic cut (`cutFermionSharedAt_of`, `cutFermionSharedAt`); so the record tags
carry inputs at the cut at every presentation (`cutInputsEvery_fermion`). The data of type Q exist from the tables of
type Q over every split (`cutQDataExists_split`). At every cell the double crossing of the uncut host
(`rnatHostLiftCore`) and the copy cuts of the copies of the centre (`rnatBentCopyCuts`) hold, and the projection rule
of the single-lift cables follows from the rule of the partial merges of their copies at the bundle pairs
(`rnatBentPinRule_of_sortedCopies`). With the open data of the route at every entrance, the laws of the comparison
code on the cut range `J = (D ⊗ D) J′` at every cell, with the commutation of the lifts with their structure maps on
the cut range, readers by the legs of the chart at the comparison codes on pin-summed sub-codes, the cut of the lists
of codes at every cell, which gives the presentation identity at the single-lift cables (`rnatBentC2_of_copyCutsHL`),
the position laws of the pieces and the laws of the turned pair actions, these give the data of the routes
(`SolutionOpen.ofOpen`) and, through the outer join with the key sums at the cut and the soundness and completeness of
the sorted odd evaluator (`SolutionOpen.statements`), the dichotomy and the decidability statement
(`statements_of_open`). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity

/-- **The shared data of the records assembly at the fermionic cut at the opening datum**: the vacuum pin reads as the range of the neutral sector (`cutSectorVacPinAt`), which gives the
pin data of the super points (`cutFermionSuperPinsAt_of`). -/
theorem cutFermionSharedAt {q : ℕ} {P : Presentation q}
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period] :
    CutFermionSharedAt Lf hdiag scale frt hr₀ hrh₀ hW₀ :=
  cutFermionSharedAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀))

/-- **The data of type Q exist** (Section 17): from the tables of type Q over every split
(`cutQTablesOverSplit_cut`). -/
theorem cutQDataExists_split : CutQDataExists :=
  cutQDataExists_of_tables cutQTablesOverSplit_cut

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd.Record (RNatBentCopyCutsHL rnatBentC2_of_copyCutsHL RNatBentPiecePosLaws
  RNatBentTurnedLawsZ rnatBentFrameRest_of_producersZ cellCodesPartsOf rnatBentRuleInputs_of_parts
  CellsJCutCompData jCutCompEvery
  RNatCell.JCutCompData cellsJCutCompData_of cellsJCutLawInputs_of rnatHostLiftCore
  rnatBentCopyCuts cellsJBinderOf cellsJBaseCrossLaws cells_j_legs_words_base cells_j_legs_words_diag cellsJLegsLam
  cellsJScaledPlaceDiag cellsJCutPlaceActions cells_j_legs_words_old)

/-- **The record tags with the inputs at the cut at every presentation, of every class size**: outside the plain case from the shared data of the records assembly at the fermionic cut
(`Ribbon.cutFermionSharedAt`). -/
theorem cutInputsEveryAll_fermion : CutInputsEveryAll :=
  cutInputsEveryAll_of_fermion (by
    intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ _
    exact Ribbon.cutFermionSharedAt Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The record tags with the inputs at the cut at every presentation** (`cutInputsEveryAll_fermion`). -/
theorem cutInputsEvery_fermion : CutInputsEveryP :=
  CutInputsEveryAll.toP cutInputsEveryAll_fermion

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record in
/-- **The laws of the comparison code on the cut range at every cell**: from the inputs at
every cell, the end cut through the passage of the vacuum read from a component of the fine opening
(`cellsJCutLawInputs_of`). -/
def jCutDataEvery :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData :=
  cellsJCutCompData_of cellsJCutLawInputs_of

section SortedRule

open scoped SymPlGH.Evaluation.Odd.Record.BentInputs
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record.RNatCell
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker

set_option hygiene false in
local notation "scR" => Y.cellSorts Hg Hz comp

open scoped Evaluation.Odd.Record.RNatCell.Notation.LcR_NR_etc Evaluation.Odd.Record.RNatCell.Notation.EbR
  Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc Evaluation.Odd.Record.RNatCell.Notation.YB
  Evaluation.Odd.Record.RNatCell.Notation.PcY Evaluation.Odd.Record.RNatCell.Notation.LObjY
  Evaluation.Odd.Record.RNatCell.Notation.CBaseY

set_option hygiene false in
local notation "TAY" => SymPlGH.Evaluation.Odd.Fine.wordTy (YB) (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd
  (fun t => (CBaseY) (scR t).U))

set_option hygiene false in
local notation "Xc" x:max => SymPlGH.Evaluation.Odd.Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

set_option hygiene false in
local notation "Wv" V:max => SymPlGH.Evaluation.Odd.Fine.wordTy (YB) ((CBaseY) V)

set_option hygiene false in
local notation "Sw" => fun t => (scR t).U

open scoped Evaluation.Odd.Record.Notation.eI Evaluation.Odd.Record.RNatCell.Notation.emb

/-- **The data of the routes from the open data of the route, the laws of the comparison code on the cut range with the
commutation of the lifts, readers by the legs on pin-summed sub-codes, the cut of the lists of codes at every cell, the
position laws of the pieces and the laws of the turned pair actions**: the readers act by the legs of an actual chart at the comparison codes on pin-summed sub-codes, with
the counts of their head pieces; the inputs at the cut, the data of type Q, the double crossing of the uncut host, the
rule of the copies of the pins and the copy cuts hold at every presentation and every cell, and the cut of the lists
of codes gives the presentation identity at the single-lift cables (`rnatBentC2_of_copyCutsHL`). -/
def SolutionOpen.ofOpen (route : RouteOpenEvery)
    (J : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Σ' (kc : Fin 2 → ℕ)
            (Dd : ∀ j, RNatCell.CellDiagData cell (jCutCompEvery jCutDataEvery C hs finite roots pair S cell j).K
              (jCutCompEvery jCutDataEvery C hs finite roots pair S cell j).Pw (kc j))
            (_ : cell.DiagNatQ (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
              (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)) kc Dd),
            ∀ L : CrossLaws (cell.oldCodesD (two_lt_two_pow hs)
              (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) kc Dd),
              RNatCell.CellReadersActP cell
                (cell.oldCodesD (two_lt_two_pow hs)
                  (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) kc Dd) L)
    (hcut : RNatBentCopyCutsHL)
    (hrule : SymPlGH.Record.Direct.PiDom @rnatBentPinRule_of_sortedCopies)
    (hpl : RNatBentPiecePosLaws) (hturn : RNatBentTurnedLawsZ) : SolutionOpen where
  cut := @cutInputsEvery_fermion
  cutQ := @Ribbon.cutQDataExists_split
  route := @route
  codes := cellCodesPartsOf jCutDataEvery J
  hostCore := by kernel_exact @rnatHostLiftCore
  rule := @rnatBentRuleInputs_of_parts (@rnatBentC2_of_copyCutsHL @hcut) (@rnatBentPinRule_of_sortedCopies @hrule)
  bent := @rnatBentFrameRest_of_producersZ @rnatBentCopyCuts @hpl @hturn

/-- An embedding composed with `1 * 1ᴴ` and its adjoint is the embedding composed with its adjoint. -/
theorem emb_one_mul_conj {A B : Type} [Fintype B] [DecidableEq B] (E : Matrix A B ℂ) :
    E * ((1 : Matrix B B ℂ) * (1 : Matrix B B ℂ)ᴴ) * Eᴴ = E * Eᴴ := by
  rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]

set_option quotPrecheck false
set_option linter.unusedVariables false
open scoped Notation.SCc Notation.BaseC_VJc

set_option hygiene false in
local notation "kcW" => (fun j : Fin 2 => (SCc (.comp j)).K.code.P.rank)

set_option hygiene false in
local notation "DdW" => (fun j : Fin 2 => RNatCell.CellDiagData.ofWhole (SCc (.comp j)).Hd)

/-- **The passages of the codes keep the ranges of the sub-codes of the whole bundle**: the isometry
of the sub-code on the whole range is `1` in the coordinates of the range, so the range is the opened range of the code
on its range, which the passages keep (the cross laws of the codes of the cell at the sorts). -/
theorem cellsJWholeKeep :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ s' j (b b' : (BaseC s').code.H),
            passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' *
              ((BaseC (.comp j)).emb * ((VJc kcW DdW) * ((VJc kcW DdW))ᴴ) *
                ((BaseC (.comp j)).emb)ᴴ) =
            ((BaseC (.comp j)).emb * ((VJc kcW DdW) * ((VJc kcW DdW))ᴴ) *
                ((BaseC (.comp j)).emb)ᴴ) *
              passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' := by
  intro q P Rp D s C hs finite roots pair _ _ S cell s' j b b'
  have hv : VJc kcW DdW = kterm% (RNatCell.CellDiagData.ofWhole (SCc (.comp j)).Hd).v := by kernel_refl
  have h1 := RNatCell.ofWhole_v (Y := cell) (sc := SCc) j
  rw [hv]
  rw_kernel h1
  have hn := (cellsJBaseCrossLaws jCutDataEvery C hs finite roots pair S cell).natE s' (.comp j) b b'
  rw [← emb_one_mul_conj (BaseC (.comp j)).emb] at hn
  kernel_exact hn

/-- **The ranks of the sub-codes of the whole bundle**: at each comparison sort the rank of the projection of the
code. -/
def cellsJWholeKc :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Fin 2 → ℕ :=
  fun C hs finite roots pair _ _ S cell => kcW

/-- **The sub-codes of the whole bundle**: `CellDiagData.ofWhole` at both comparison sorts. -/
def cellsJWholeDd :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ j, RNatCell.CellDiagData cell (SCc (.comp j)).K (SCc (.comp j)).Pw (SCc (.comp j)).K.code.P.rank :=
  fun C hs finite roots pair _ _ S cell => DdW

/-- The scale of the sub-codes of the whole bundle is `1`. -/
theorem cellsJWholeDd_κ :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ j, (cellsJWholeDd C hs finite roots pair S cell j).κ = 1 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- **The sub-code data of the whole bundle at every cell**: at both comparison sorts the
sub-code on the whole range of the code (`CellDiagData.ofWhole`: `Dm` the isometry onto the range, scale `1`), whose
range the passages of the codes keep (`cellsJWholeKeep`); the common real scale is `1`. -/
def cellsJWholeDiag :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (SCc (.comp j)).K (SCc (.comp j)).Pw (kc j))
            (_ : ∀ s' j (b b' : (BaseC s').code.H),
              passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' *
                ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                  ((BaseC (.comp j)).emb)ᴴ) =
              ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                  ((BaseC (.comp j)).emb)ᴴ) *
                passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b'),
            Σ' (κ : ℂ) (_ : star κ = κ), ∀ j, (Dd j).κ = κ :=
  fun C hs finite roots pair _ _ S cell =>
    ⟨kcW, kterm% (cellsJWholeDd C hs finite roots pair S cell),
      kterm% (cellsJWholeKeep C hs finite roots pair S cell), 1, star_one ℂ,
      kterm% (cellsJWholeDd_κ C hs finite roots pair S cell)⟩

/-- The ranks of the sub-codes of the whole bundle are those of `cellsJWholeDiag` (by definition). -/
theorem cellsJWholeDiag_kc :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          (cellsJWholeDiag C hs finite roots pair S cell).1 = cellsJWholeKc C hs finite roots pair S cell := by
  intro q P Rp D s C hs finite roots pair _ _ S cell
  kernel_refl

set_option hygiene false in
local notation "hDW" => cellsJWholeDiag

set_option hygiene false in
local notation "DtD" => (cellCodes cell (RNatCell.sortsLeftD cell (two_lt_two_pow hs) SCc
  (hDW C hs finite roots pair S cell).1 (hDW C hs finite roots pair S cell).2.1))

set_option hygiene false in
local notation "HWc" => (cells_j_legs_words_diag jCutDataEvery hDW C hs finite roots pair S cell)

open scoped Notation.cSc

set_option hygiene false in
local notation "LbC" => (cellsJBaseCrossLaws jCutDataEvery C hs finite roots pair S cell)

end SortedRule

end SymPlGH.Assembly.OuterJoin
