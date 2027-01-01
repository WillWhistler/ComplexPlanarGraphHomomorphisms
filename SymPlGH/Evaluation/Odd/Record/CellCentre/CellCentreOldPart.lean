module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNatural
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBimod
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Codes.WordCentral
public import SymPlGH.Evaluation.Odd.Codes.WordAppendLeft
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePass
public import SymPlGH.Evaluation.Odd.Codes.WordCentralOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# Centrality at the old word: the old codes cross the bundle columns of the centre (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

The word vector of the copy of the centre at the slot `i` is the sum of the placements of the images `γ_i e_h` of the
coordinates of the centre beside the bundle columns `(ι ⊗ 1) col_{h'}(u ⊗ 1)` on the old word, with the coefficients
`c (m^* η)(h,h')` (`centreWordVec_eq_place`). It is central at the unit of the new word beside every column of the old
word (`CentreCentralOld`) as soon as the left multiplication by a point of the old word on a bundle column is the
crossing of the point with the centre code followed by the right action of the crossed point through the cable of the
host carrier (`CentreOldPass`, `centreCentralOld_of_pass`): the two legs of `m^* η` pass every old code
(`centreCoeff_oldWord_pass`). With the centrality at the new word, the word vector is central
(`centreCentral_of_regroup_of_oldPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord)
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw Notation.NW Notation.OW
  Notation.ZH_Z0

/-- The slot embedding of the centre at the slot `i` into the new word. -/
abbrev centreSlotDiag (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (⟨[Sum.inr zs]⟩ : (N.family).Diag) ⟶ ⟨NW⟩ :=
  (N.family).insertAt (NW)
    (FrameChain.newPos S.outer N.G N.mixed Cd ⟨zs, (Fintype.equivFin (Cd.X (Sum.inr zs))).symm i⟩) (Sum.inr zs)
    (FrameChain.newWord_get S.outer N.G N.mixed Cd ⟨zs, (Fintype.equivFin (Cd.X (Sum.inr zs))).symm i⟩)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
