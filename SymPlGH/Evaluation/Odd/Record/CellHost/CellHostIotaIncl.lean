module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPhiHostChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseCharts
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHostMul
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The two blocks through the passage into the probes are `c_S` times the inclusion of the vacuum letters
(Lemma 15.17)

Lemma 15.17 (the product of the host restricted to the vacuum letters is the product of the
vacuum), Lemma 15.17 (the chart of the two blocks; `κ(j_i ⊗ x) = x p_i`).

The block `b` enters the word of the two probes beside the unscaled unit of the other vacuum (`cellBlockProbe`), and
`cellHostIota` multiplies the two blocks, after the passage of the strand `true` through the block `false`, by the
scaled product `jHostMulL = c_S μ` of the host. On the vacuum letters the product of the host is the unscaled product
`μ₀` of the vacuum (`cellHostIncl_mul`), for which the unscaled units are units; the two legs then multiply to the
native twist `κ`, and the passage is a left inverse of `κ`. So:

* `RNatCell.cellHostIota_eq_incl`: **`cellHostIota = c_S • ι`**, `ι` the inclusion of the vacuum letters;
* `RNatCell.realNat_cellHostIota`: its realization, `t • ι` for `t` in the field of the record of value `c_S`;
* `RNatCell.realNat_cellPhi_eq_incl`: **`Φ₀ = t • (Φ ∘ ι)`** for the realized chart `Φ₀` of the two blocks through the
  passage and the realized chart `Φ` of the host letters;
* `RNatCell.exists_field_hostScale`: such a `t` exists.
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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.BWL_MPL

open scoped Notation.cSY Notation.CrossEY Notation.MuCY Notation.RN Notation.BraidedY Notation.κY Notation.mulY
  Notation.Mul₀Y_3 Notation.ιP Notation.MP

/-- **Two legs through the inclusion multiplied after a left inverse of the twist give the inclusion**: if the
product `μ` restricts along `ι` to `c` times `m₀`, the legs `x_B`, `x_A` multiply under `m₀` to the twist `κ`, and
`pass ≫ κ = 1`, then `pass ≫ ((x_B ≫ ι) ⊗ (x_A ≫ ι)) ≫ μ = c ι`. -/
theorem passLegs_mul_eq_smul {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    {A B Pw : 𝒞} (pass : A ⊗ B ⟶ B ⊗ A) (κ : B ⊗ A ⟶ A ⊗ B) (hκ : pass ≫ κ = 𝟙 (A ⊗ B))
    (xB : B ⟶ A ⊗ B) (xA : A ⟶ A ⊗ B) (ι : A ⊗ B ⟶ Pw) (bB : B ⟶ Pw) (bA : A ⟶ Pw) (hbB : bB = xB ≫ ι)
    (hbA : bA = xA ≫ ι) (μ : Pw ⊗ Pw ⟶ Pw) (m₀ : (A ⊗ B) ⊗ (A ⊗ B) ⟶ A ⊗ B) (c : ℂ)
    (hμ : (ι ⊗ₘ ι) ≫ μ = c • (m₀ ≫ ι)) (hleg : (xB ⊗ₘ xA) ≫ m₀ = κ) :
    pass ≫ (bB ⊗ₘ bA) ≫ μ = c • ι := by
  subst hbB hbA
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hμ, Linear.comp_smul, Linear.comp_smul,
    ← Category.assoc (xB ⊗ₘ xA), hleg, ← Category.assoc, hκ, Category.id_comp]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The two blocks through the passage into the probes are `c_S` times the inclusion of the vacuum letters**
(Lemma 15.17): `cellHostIota = c_S • ι`. -/
theorem cellHostIota_eq_incl : cellHostIota Y = (cSY) • (ιP) := by
  have hκ : (StrandY true).pass (blockWord Y false) ≫ (κY) = 𝟙 _ :=
    (congrArg (· ≫ (κY)) (cellStrand_true_false_adjoint Y)).trans (BraidedY).twist.unitary
  have hleg := twist_legRL_mul (κY) (cellUnitWord Y true) (cellUnitWord Y false) (mulY true) (mulY false)
    (cellUnitWord_mulY_left Y true) (cellUnitWord_mulY_right Y false)
  have hi : ((ιP) ⊗ₘ (ιP)) ≫ (MP) = (Mul₀Y) ≫ (ιP) := cellHostIncl_mul Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have e4 : ((ιP) ⊗ₘ (ιP)) ≫ Y.jHostMulL = (cSY) • ((Mul₀Y) ≫ (ιP)) :=
    (congrArg (fun F => ((ιP) ⊗ₘ (ιP)) ≫ F) (jHostMulL_eq Y)).trans
      ((Linear.comp_smul _ _ _ ((ιP) ⊗ₘ (ιP)) (cSY) (MP)).trans (congrArg (fun F => (cSY) • F) hi))
  have hbf : cellBlockProbe Y false =
      ((λ_ (blockWord Y false)).inv ≫ (cellUnitWord Y true ▷ blockWord Y false)) ≫ (ιP) :=
    (Category.assoc _ _ _).symm
  have hbt : cellBlockProbe Y true =
      ((ρ_ (blockWord Y true)).inv ≫ (blockWord Y true ◁ cellUnitWord Y false)) ≫ (ιP) :=
    (Category.assoc _ _ _).symm
  exact passLegs_mul_eq_smul ((StrandY true).pass (blockWord Y false)) (κY) hκ
    ((λ_ (blockWord Y false)).inv ≫ (cellUnitWord Y true ▷ blockWord Y false))
    ((ρ_ (blockWord Y true)).inv ≫ (blockWord Y true ◁ cellUnitWord Y false)) (ιP) (cellBlockProbe Y false)
    (cellBlockProbe Y true) hbf hbt Y.jHostMulL (Mul₀Y) (cSY) e4 hleg

include Y in
/-- **The value `c_S` is the value of an element of the field of the record.** -/
theorem exists_field_hostScale : ∃ t : X.L.K, X.L.complexEmbedding t = cSY := by
  obtain ⟨s, -, hs⟩ := chartScale_inv_field Y
  exact ⟨X.ι s⁻¹, (X.hι _).trans (by rw [map_inv₀, hs, inv_inv])⟩

/-- **The realized two blocks through the passage into the probes are `t` times the realized inclusion of the vacuum
letters**, for `t` in the field of the record of value `c_S`. -/
theorem realNat_cellHostIota (t : X.L.K) (ht : X.L.complexEmbedding t = cSY) :
    RN (cellHostIota Y) (cellHostIota_actual Y) = t • RN (ιP) (cellHostIncl_actual_Y Y) := by
  have hact : ((cSY) • (ιP)).hom ∈ (EActY).actual :=
    (congrArg (fun F => F.hom ∈ (EActY).actual) (cellHostIota_eq_incl Y)).mp (cellHostIota_actual Y)
  have e1 := realNat_of_eq Y N R' X E hK hO (cellHostIota_eq_incl Y) (cellHostIota_actual Y) hact
  have hT : (CTY) ((cSY) • (ιP)) = X.L.complexEmbedding t • (CTY) (ιP) :=
    (cellTransport_smul Y (cSY) (ιP)).trans (congrArg (fun z : ℂ => z • (CTY) (ιP)) ht.symm)
  have e2 := realNatAt_smul_of Y N R' X E hK hO (cellHostIncl_actual_Y Y) hact t hT
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false)) (cellWordEquiv Y N R' X E Y.probeWord)
  exact e1.trans e2

/-- **The realized chart of the two blocks through the passage is `t` times the realized chart of the host letters
after the realized inclusion of the vacuum letters** (Lemma 15.17): `Φ₀ = t • (Φ ∘ ι)`, `t` of value `c_S`. -/
theorem realNat_cellPhi_eq_incl (t : X.L.K) (ht : X.L.complexEmbedding t = cSY) :
    realNat Y N R' X E hK hO (cellPhi Y) (cellPhi_actual Y (cupWire_actual Y)) =
      t • RecordDatum.ocomp (RLaws) (RN (hostChartPad Y) (hostChartPad_actual Y))
        (RN (ιP) (cellHostIncl_actual_Y Y)) := by
  have a := realNat_cellPhi_eq_hostChartPad Y N R' X E hK hO (cupWire_actual Y)
  have b := realNat_cellHostIota Y N R' X E hK hO t ht
  exact a.trans ((congrArg (RecordDatum.ocomp (RLaws) (RN (hostChartPad Y) (hostChartPad_actual Y))) b).trans
    (ocomp_smul_right (laws := RLaws) t _ _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
