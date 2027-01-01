module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRank
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostStandard
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPairTrace
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The trace law of the uncut host of the cell (Section 15)

Lemma 15.17
(the contractions are ordinary positive traces).

* `wholeHostCode_unitNorm`: **the scaled unit of the uncut host of the cell has squared norm the rank of the reading
  of its projection**, from the standard flat unit of the host (`cellHost_flatStandard`) and the Gram of its unit
  (`cellHost_unit_gram₀`), through `cellWordCode_unitNorm`;
* `wholeHostCode_pairTraceLaw`, `wholeHostCode_hostTraceLaw`: hence the trace law of the readings at the last two
  slots (`cellHost_pairTraceLaw`) and **the trace law of the realized host** (`cellHost_traceLaw`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace Fine

open CategoryTheory SymPlGH.Evaluation.Odd.Chains

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The dimension of a bimodule with a standard flat unit of scalar Gram** (Lemma 15.17): the trace of its
identity is the Gram times the dimension of the reference. -/
theorem trace_id_of_flatStandard {V : BimCat F} (u : 𝟙_ (BimCat F) ⟶ V) {g : ℂ}
    (hg : u ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint u = g • 𝟙 _) (hflat : FlatStandard u) :
    (BimCat.mat (𝟙 V)).trace = g * F.k := by
  unfold FlatStandard at hflat
  rw [BimCat.mat_id, Matrix.trace_one, ← hflat, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (BimCat.mat u)ᴴ, ← BimCat.mat_adj, ← BimCat.mat_comp]
  change ((refOne F)ᴴ * (BimCat.mat (u ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint u) * refOne F)) () () = _
  rw [hg, BimCat.mat_smul, BimCat.mat_id, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply,
    refOne_normSq, tau_one_eq_card, smul_eq_mul]

end Fine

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
open scoped Notation.CRY

without_info_trees
open scoped Notation.ExtY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.HostLY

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



/-- **The Gram of the unit read** of the uncut host of the cell: `|S| |T|` times the identity. -/
theorem wholeHostCode_U_gram : (wholeHostCode Y).reads.Uᴴ * (wholeHostCode Y).reads.U =
    ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) • 1 :=
  cellRead_gram_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (CellWordCode.hu (wholeHostCode Y)))
    ((AlphY).runit_gram (cellHostUnit₀_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm))

set_option maxHeartbeats 4500000 in
/-- **The scaled unit of the uncut host of the cell has squared norm the rank of the reading of its projection**
(Lemma 15.17). -/
theorem wholeHostCode_unitNorm :
    (((wholeHostCode Y).b • (wholeHostCode Y).reads.η₀)ᴴ * ((wholeHostCode Y).b • (wholeHostCode Y).reads.η₀)) () () =
      (wholeHostCode Y).reads.E.trace := by
  have hflat := cellHost_flatStandard Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have hg := congrArg (fun f => f.hom.hom)
    (cellHost_unit_gram₀ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
  have hd := Fine.trace_id_of_flatStandard _ hg hflat
  have hk : (cornerRefFrobenius (corner_one Y.O.res)).k = Y.O.k :=
    cornerRefFrobenius_k (laws := Y.O.res.specialDaggerFrobenius) (hp := one_mem_refAlg' Y.O.res)
  refine cellWordCode_unitNorm Y (wholeHostCode Y) (wholeHostCode_e Y) (wholeHostCode_U_gram Y) (hd.trans ?_)
  rw [hk]
  change _ = star (hostScaleB Y) * hostScaleB Y * _ * _
  simp only [hostScaleB, Complex.star_def]
  ring

/-- **The trace law of the realized uncut host of the cell** (Section 15): the hypothesis of
`trD_of_traceLaw` at the cell. -/
theorem wholeHostCode_hostTraceLaw :
    RecordDatum.HostTraceLaw (X.adjoinWireDatum_laws E false) (cellHostMul Y N R' X E hK hO (wholeHostCode Y))
      (cellHostUnit Y N R' X E hK hO (wholeHostCode Y)) :=
  cellHost_traceLaw Y N R' X E hK hO (wholeHostCode Y)
    (cellHost_pairTraceLaw Y N R' X E (wholeHostCode Y) (wholeHostCode_unitNorm Y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
