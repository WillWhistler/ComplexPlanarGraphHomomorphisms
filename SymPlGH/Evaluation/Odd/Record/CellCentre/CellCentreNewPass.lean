module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNatural
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBimod
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Codes.WordCentral
public import SymPlGH.Evaluation.Odd.Codes.WordAppendLeft
public import SymPlGH.Evaluation.Odd.Codes.WordCentralSlot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# Centrality at the new word from the passage of the new codes through the bundle columns (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre and the
naturality of the inclusion of the centre code into the vacuum, by the checking rule), Section 15.

Regrouped, the word vector of the copy of the centre is `(1 ⊗ J)` applied to the copy of the coproduct of the unit of
the centre at its slot (`regroup_centreWordVec_eq`), `J` the bundle columns of the coordinates of the centre on the
old word and the host (`centreBundleMat`). The copy at the slot is central for the centre code as a carrier
(`wordCentral_slotCopy`). So the regrouped vector is central at every column of the new word as soon as every new
code passes the bundle columns as it crosses the centre code (`CentreBundlePass`, `centreCentralNewRegroup_of_pass`).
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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw Notation.NW Notation.WireNil
  Notation.HostW_2 Notation.OW

/-- The slot embedding of the centre code at the place of the slot `i` in the new word. -/
abbrev centreSlotIns (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    Matrix ((N.family).word (NW)) ((N.family).word [Sum.inr zs]) ℂ :=
  mat ((N.family).insertAt (NW)
    (FrameChain.newPos S.outer N.G N.mixed Cd ⟨zs, (Fintype.equivFin (Cd.X (Sum.inr zs))).symm i⟩) (Sum.inr zs)
    (FrameChain.newWord_get S.outer N.G N.mixed Cd ⟨zs, (Fintype.equivFin _).symm i⟩))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
