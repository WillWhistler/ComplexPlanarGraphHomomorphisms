module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNorm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copies and supports of the centre at the slots of the bent datum (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The copy of the unit by the centre (`centreCopy`) and its scaled support (`centreSupp`), indexed by the slots of the
bent wire datum at the centre sort and read as maps of the bent datum into the word of the code (`bentCentreCopy0`,
`bentCentreSupp0`): the families of copies and supports of the wire cell of the bent datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Rb_3 Notation.Rn Notation.Cfc Notation.HostY Notation.LObjY

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι) {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U}
  {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u} {zs : N.τ}
  {hZ : N.G.code zs = K.codeR} (hF : CentreCopyField Y N R' K zs hZ X)

/-- **The copies of the unit by the centre at the slots of the bent datum** (Lemma 15.17): the copy of the unit
by the centre at the block root of the cell, for a code with its centre copy field, as a map of the bent datum into the
word of the code. -/
def bentCentreCopy0 : Fin ((Rb).slots (Sum.inr zs)) → (Rb).OMap [] (cellHostWord Y N R' X E U) :=
  fun j : Fin ((Rb).slots (Sum.inr zs)) => centreCopy E hK hO hF (cellBlockRoot Y X) j

/-- **The supports of the copies of the unit by the centre at the slots of the bent datum** (Lemmas 15.16 and 15.17):
the support of the copy at the block dimension of the host, scaled by `r`. -/
def bentCentreSupp0 (r : X.L.K) : Fin ((Rb).slots (Sum.inr zs)) → (Rb).Reg → X.L.K :=
  fun j : Fin ((Rb).slots (Sum.inr zs)) => r • centreSupp E hK hO hF (cellBlockRoot Y X) j (hostDB Y)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
