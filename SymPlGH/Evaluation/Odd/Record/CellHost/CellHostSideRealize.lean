module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCapsRealize
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The contraction of the host of four pairs on a letter, realized at the cell (Section 15)

Lemma 15.17 (the action of the host on the pair word through its caps), Lemma 15.17 (the caps of
the wire), Lemma 15.17.

On the words of the wire of the cell, the contraction `sideContractL` of the host of four pairs `[Wᵛ, W]` on the
letter `W` (the caps `(W, h₁)`, `(h₃, h₄)` inside `(h₂, h₅)` and `(h₇, h₈)`) is the composite of products of the caps
`W Wᵛ → 𝟙` and `Wᵛ W → 𝟙` of the wire with identities, through the comparisons of juxtaposed words (`sideWireL`). When
the bends of the datum with the wire are pivotal it is realized as the record contraction (`realWire_sideWireL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Equal factors give equal casts of opened tensor products. -/
theorem ocast_otensor_congr {u v x y u' v' : List (Fin R.letters)} (hu : u ++ x = u') (hv : v ++ y = v')
    {a a' : R.OMap u v} {b b' : R.OMap x y} (ha : a = a') (hb : b = b') :
    ocast R hu hv (otensor laws a b) = ocast R hu hv (otensor laws a' b') := by
  subst ha hb
  rfl

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY

/-- **The product of two maps of the words of the wire**, through the comparisons of juxtaposed words. -/
abbrev wireTensor {l m l' m' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l')
    (B : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m') : (ExtCY).wordObj (l ++ m) ⟶ (ExtCY).wordObj (l' ++ m') :=
  ((ExtCY).appendIso l m).hom ≫ (A ⊗ₘ B) ≫ ((ExtCY).appendIso l' m').inv

/-- The product of two actual maps of the words of the wire is actual. -/
theorem wireTensor_actual {l m l' m' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {B : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m'} (hA : A ∈ (EActY).actual) (hB : B ∈ (EActY).actual) :
    wireTensor Y A B ∈ (EActY).actual := by
  refine (EActY).comp_mem ((ExtCY).appendIso_hom_actual l m) ((EActY).comp_mem ?_ ((ExtCY).appendIso_inv_actual l' m'))
  rw [MonoidalCategory.tensorHom_def]
  exact (EActY).comp_mem ((EActY).whiskerRight_mem _ hA) ((EActY).whiskerLeft_mem _ hB)

variable (hcup : cupWire Y ∈ (EActY).actual) (hcap : capAdjWire Y ∈ (EActY).actual)

variable (hpiv : (Rn).PivotalBends')
include hpiv

set_option maxHeartbeats 2000000

set_option maxHeartbeats 400000

set_option maxHeartbeats 2000000

set_option maxHeartbeats 400000

end RNatCell

set_option maxHeartbeats 200000

end SymPlGH.Evaluation.Odd.Record
