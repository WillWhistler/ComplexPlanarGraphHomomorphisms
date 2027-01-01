module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossedHostBent
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbePassNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacMulConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The inputs of the crossed product of the host of the cell from naturality (Lemmas 15.17 and 15.16)

Lemmas 15.17 and 15.16.

The native twist of the two vacua is the passage of the strand `false` through the vacuum `true`, and the self-passage
of a vacuum followed by its unscaled product is the passage of its strand through it followed by `(ι ⊗ ι) m ι^*`. The
passages of the strands through words and the unscaled products are actual, and composites of natural actual maps are
natural, so the inputs of the crossed product of the host (`RNatCell.CellHostCrossInputs`) follow from the naturality
of the passages of the strands through the vacua, of the unscaled products and of the identities of the vacua
(`RNatCell.cellHostCrossInputs_of`).
-/

@[expose] public section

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
open SymPlGH.Evaluation.Odd.Detectors.Alpha


open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.EDagY Notation.RngY Notation.WAY Notation.HostY Notation.VacY Notation.ExtY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.Mul₀Y_3 Notation.Unit₀Y_3
  Notation.HtY_HfY_etc Notation.BraidedY Notation.PassY Notation.HRY Notation.WH_UH_etc Notation.Ut_Uf Notation.κY
  Notation.mulY Notation.StrandY_5

section Generic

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

/-- **The passages of the strands through words are actual.** -/
theorem cellStrandVac_pass_actual (x : Bool) (T : Detectors.Alpha.AWords (LObjY)) :
    ((PassY).pass x T).hom ∈ (EActY).actual :=
  Detectors.Alpha.liftVacPassages_actual (D := ExtY) (S := (ExtY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) x T

/-- **The inputs of the crossed product of the host from the naturality of the passages of the strands through the
vacua, of the unscaled products and of the identities of the vacua** (Lemmas 15.17 and 15.16). -/
theorem cellHostCrossInputs_of (hNX : ∀ x b, CellNatural Y N R' X E ((PassY).pass x ((VacY) b).alg.obj))
    (hNM : ∀ b, CellNatural Y N R' X E (mulY b)) (hNI : ∀ b, CellNatural Y N R' X E (𝟙 ((VacY) b).alg.obj)) :
    CellHostCrossInputs Y N R' X E where
  actual_twist := cellStrandVac_pass_actual Y false ((VacY) true).alg.obj
  actual_mul b := (EActY).comp_mem (cellStrandVac_pass_actual Y b ((VacY) b).alg.obj) (vacMul_actual Y b)
  natural_twist := hNX false true
  natural_mul b := cellNatural_comp Y N R' X E (cellStrandVac_pass_actual Y b ((VacY) b).alg.obj)
    (vacMul_actual Y b) (hNX b b) (hNM b)
  natural_id := hNI

end Generic


end RNatCell

end SymPlGH.Evaluation.Odd.Record
