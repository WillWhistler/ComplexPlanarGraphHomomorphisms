module

public import SymPlGH.Evaluation.Odd.Structure.OuterHostDual
public import SymPlGH.Evaluation.Odd.Structure.OuterChartNatural
public import SymPlGH.Evaluation.Odd.Structure.OuterFine
public import SymPlGH.Evaluation.Odd.Structure.OuterNeutral
public import SymPlGH.Evaluation.Odd.Structure.OuterWireAct
public import SymPlGH.Evaluation.Odd.Structure.OuterWire
public import SymPlGH.Evaluation.Odd.Structure.FineSelfNatural
public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Evaluation.Odd.Structure.SHostBraid
public import SymPlGH.Evaluation.Odd.Fine.SHostExchange
public import SymPlGH.Evaluation.Odd.Structure.CornerCarrier
public import SymPlGH.Evaluation.Odd.Structure.OuterMirrorHost

/-!
# The carriers and matrices of the shores at a support pair (Lemma 15.16)

Lemma 15.16 (the setting: the carriers `V = V_(L,1)`, `Vᵛ`, `A_L`, `A_R`, `D_L`, the masked carrier, the
self-passage `R_L`, the four-cycle `S`, the seed `U w / |U w|`), and Section 15.

`OddSupportPair.ShoreMatrices` fixes, at a support pair of a cyclic datum with finite raw type and its two
charts, one choice of the data of the left shore at the level of matrices: the outer code family, its
carriers `D_L`, `A_R`, `V = L1`, `Vᵛ = Lv`, `A_L` with their passages, the fine palette with the source
vector `w₀` of the seed and the fine family (whose `R_L` is the library formula at the flat field and whose mixed
exchange `τ` is the conjugate of the double fine compression of the four-cycle of the core, Lemma 15.16), the
normalized seed state `w = U w₀ / |U w₀|`, and the natural maps (the COPY laws, the fine
incidence `J_L`, the pointwise products, the chart `G_L` with the product of the host, the four-cycle `S`,
the transit `T`, the cap and cup of `V`, `R_L`), and the right carriers of the mirror shore (Lemma 15.16:
`V_(R,-1)`, `V_(R,1)` with the sources to `V`, `Vᵛ`, the coproducts of `A_R`, the actions of `A_R` on `V_(R,-1)`
and its cap and cup; the right fine carrier `D_R`, the mirror host `D_R ⊗ A_L` with its product twisted by the
T-form four-cycle, the conjugate T-form chart `G'`, the T-form transit and four-cycle). A carrier is determined by its
passages (`Carrier.ext_pass`), so the existence statements, each with its own carriers, combine into one datum over a
given fine palette and fine family (`OddSupportPair.exists_shoreMatrices_of_family`), and so at every support pair
(`OddSupportPair.nonempty_shoreMatrices`).

* `ShoreMatrices.shostLaws`: the matrix laws of the S-host (`SHostMatrixLaws`) for `R_L`, `S`, `T^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The matrices of the shores at a support pair** (for Lemma 15.17): one choice of the carriers of
the outer code family, the fine palette with the seed source and the fine family, the normalized seed state
and the natural maps of Steps 1–3, and the right carriers of the mirror shore (Step 9). -/
structure OddSupportPair.ShoreMatrices (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) where
  [nonemptyS : Nonempty pair.rightSupport]
  [nonemptyT : Nonempty pair.leftSupport]
  hadamard : (core D.presentation).IsHadamard
  hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
    charts.left.classInclusion charts.left.neutralPassage)
  hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
    charts.right.classInclusion charts.right.neutralPassage)
  /-- The fine palette with the source vector of the seed and its flat field (for Lemma 15.17). -/
  X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport
  w₀ : Fin q → ℂ
  w₀_ne : w₀ ≠ 0
  w₀_support : ∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport
  w₀_image : ∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport
  κ : ℂ
  κ_ne : κ ≠ 0
  field : ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j)
  /-- The fine family of Lemma 15.16 with `R_L` at the flat field. -/
  family : NativeNeutralProbeFamily X.palette (FineProbeLabel pair.rightSupport pair.leftSupport)
  family_shore : family.shore = id
  family_chart : family.chart false = physicalPinChart (leftColourEmbedding q q) *
    (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) ×
      pair.rightSupport) pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _)
  /-- The chart of the right fine strand `D_R` (Lemma 15.16). -/
  family_chartR : family.chart true = physicalPinChart (controlEmbedding q q) *
    (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / pair.leftSupport.card) ×
      pair.leftSupport) pair.leftSupport ℂ).submatrix charts.left.row (Equiv.refl _)
  family_RL : (family.exchange false false).exchange =
    restrictProbePassage charts.rightForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing
        fun s : pair.rightSupport => X.presentation.field.complexEmbedding
          (X.fieldR (charts.right.column.symm (charts.right.referenceClass, s))))))
  /-- The carriers `D_L`, `A_R`, `V = L1`, `Vᵛ = Lv`, `A_L` of the outer code family. -/
  DL : (outerCodeFamily _ _ hL hR).Carrier pair.rightSupport
  AR : (outerCodeFamily _ _ hL hR).Carrier (Fin q)
  L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q)
  Lv : (outerCodeFamily _ _ hL hR).Carrier (Fin q)
  AL : (outerCodeFamily _ _ hL hR).Carrier (Fin q)
  DL_true : DL.pass true = coordinateCodeExchange
    (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (X := pair.rightSupport)
  DL_false : DL.pass false = Carrier.restrictPass
    (carrierPowerPassage charts.left.chargedPassage ((period - 1) * 0)) (fineIncidence charts.right)
  AR_true : AR.pass true = carrierPowerPassage charts.right.chargedPassage 0
  AR_false : AR.pass false = carrierPowerPassage (transportCodePassage
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) charts.left.chargedPassage)
      ((period - 1) * 0)
  L1_true : L1.pass true = carrierPowerPassage (transportCodePassage
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1
  L1_false : L1.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1)
  Lv_true : Lv.pass true = carrierPowerPassage (transportCodePassage
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) (period - 1)
  Lv_false : Lv.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * (period - 1))
  AL_true : AL.pass true = carrierPowerPassage (transportCodePassage
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 0
  AL_false : AL.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 0)
  /-- The normalized seed state `U w₀ / |U w₀|`, passed literally by every block (for Lemma 15.17). -/
  w : Matrix (Fin q) Unit ℂ
  w_norm : (wᴴ * w) () () = 1
  w_literal : ∀ s (x x' : (outerCodeFamily _ _ hL hR).X s),
    passageBlock (L1.pass s) x x' * w = if x = x' then w else 0
  w_eq : w = normalizedColumn (Matrix.of fun b _ =>
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w₀) b)
  /-- The COPY laws of `D_L`, `A_R`, `A_L`. -/
  DL_magic : ∀ t, CarrierMagic (DL.pass t)
  DL_rowUnit : ∀ t, CarrierRowUnit (DL.pass t)
  AR_magic : ∀ t, CarrierMagic (AR.pass t)
  AR_rowUnit : ∀ t, CarrierRowUnit (AR.pass t)
  AL_magic : ∀ t, CarrierMagic (AL.pass t)
  AL_rowUnit : ∀ t, CarrierRowUnit (AL.pass t)
  /-- The fine incidence `J_L : D_L → A_L` (Theorem 15.11). -/
  fine_hom : Carrier.Hom DL AL (fineIncidence charts.right)
  /-- The pointwise products of `V` with `A_L` on both sides (Theorem 15.11). -/
  rightAct_hom : Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ
  leftAct_hom : Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ
  /-- The host `Z_R = D_L ⊗ A_R` with the product of the chart and the chart `G_L` (Step 2). -/
  host_rowUnit : ∀ t, CarrierRowUnit ((DL.tensor AR).pass t)
  hostMul_hom : Carrier.Hom ((DL.tensor AR).tensor (DL.tensor AR)) (DL.tensor AR)
    (hostMul charts.right charts.rightForm hadamard)
  chart_hom : Carrier.Hom (DL.tensor AR) (L1.tensor Lv)
    (outerChartL (core D.presentation) (fineIncidence charts.right))
  chart_iso : (outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ *
    outerChartL (core D.presentation) (fineIncidence charts.right) = 1
  host_point : ∀ x', passageBlock ((DL.tensor AR).pass true) x' charts.right.referenceClass =
    if x' = charts.right.referenceClass then 1 else 0
  fourCycle_hom : Carrier.Hom (DL.tensor AR) (AR.tensor DL) (fourCycleS charts.right charts.rightForm hadamard)
  transit_hom : Carrier.Hom (DL.tensor AR) (AR.tensor DL) (transitS charts.right charts.rightForm hadamard)
  /-- The cap and the cup of `V` (for Lemma 15.17). -/
  cap_hom : Carrier.Hom (Lv.tensor L1) (Carrier.unitC _)
    (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)
  cup_hom : Carrier.Hom (Carrier.unitC _) (L1.tensor Lv)
    (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  /-- `R_L` is natural for both outer codes (Lemma 15.16). -/
  RL_hom : Carrier.Hom (DL.tensor DL) (DL.tensor DL) (family.exchange false false).exchange
  /-- The copied points of both outer codes carry the point flips (Lemma 13.19, Theorem 15.11). -/
  flipsR : (outerCodeFamily _ _ hL hR).PointFlips true charts.right.referenceClass
  flipsL : (outerCodeFamily _ _ hL hR).PointFlips false charts.left.referenceClass
  /-- The right carriers `V_(R,-1)` (grade `1` for `O_R`) and `V_(R,1)` of the mirror shore (Lemma 15.16). -/
  R1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q)
  Rv : (outerCodeFamily _ _ hL hR).Carrier (Fin q)
  R1_true : R1.pass true = carrierPowerPassage charts.right.chargedPassage 1
  R1_false : R1.pass false = carrierPowerPassage (transportCodePassage
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) charts.left.chargedPassage) ((period - 1) * 1)
  Rv_true : Rv.pass true = carrierPowerPassage charts.right.chargedPassage (period - 1)
  Rv_false : Rv.pass false = carrierPowerPassage (transportCodePassage
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) charts.left.chargedPassage)
      ((period - 1) * (period - 1))
  /-- The sources `H : V_(R,-1) → V` and `conj H : V_(R,1) → Vᵛ` (the source identification of Step 9). -/
  srcR1_hom : Carrier.Hom R1 L1 (core D.presentation)
  srcRv_hom : Carrier.Hom Rv Lv ((core D.presentation).map star)
  /-- The coproducts of `A_R` into the right carriers. -/
  copyR1Rv_hom : Carrier.Hom AR (R1.tensor Rv) (coordinateCopy (C := Fin q))
  copyRvR1_hom : Carrier.Hom AR (Rv.tensor R1) (coordinateCopy (C := Fin q))
  /-- The pointwise products of `V_(R,-1)` with `A_R` on both sides: the actions of `N' = F(A_R)`. -/
  rightActR_hom : Carrier.Hom (R1.tensor AR) R1 (coordinateCopy (C := Fin q))ᴴ
  leftActR_hom : Carrier.Hom (AR.tensor R1) R1 (coordinateCopy (C := Fin q))ᴴ
  /-- The cap and the cup of `V_(R,-1)`. -/
  capR_hom : Carrier.Hom (Rv.tensor R1) (Carrier.unitC _)
    (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)
  cupR_hom : Carrier.Hom (Carrier.unitC _) (R1.tensor Rv)
    (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  /-- The left flat field of the fine palette is a multiple of `H w₀` (Lemma 15.8: the field `U w` on `T`). -/
  κL : ℂ
  κL_ne : κL ≠ 0
  fieldL_seed : ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) = κL * (core D.presentation *ᵥ w₀) j
  /-- `R_R` of the fine family is the library formula of the T-form at the left flat field (Lemma 15.16). -/
  family_RR : (family.exchange true true).exchange =
    restrictProbePassage charts.leftForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing
        fun t : pair.leftSupport => X.presentation.field.complexEmbedding
          (X.fieldL (charts.left.column.symm (charts.left.referenceClass, t))))))
  /-- The right fine carrier `D_R` in `A_R`, passed by `O_L` by the literal exchange (Theorem 15.11, Lemma 15.16),
  with its
  COPY laws and the fine incidence `J_R : D_R → A_R`. -/
  DR : (outerCodeFamily _ _ hL hR).Carrier pair.leftSupport
  DR_true : DR.pass true = Carrier.restrictPass (carrierPowerPassage charts.right.chargedPassage 0)
    (fineIncidence charts.left)
  DR_false : DR.pass false = coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
    (X := pair.leftSupport)
  DR_magic : ∀ t, CarrierMagic (DR.pass t)
  DR_rowUnit : ∀ t, CarrierRowUnit (DR.pass t)
  fineR_hom : Carrier.Hom DR AR (fineIncidence charts.left)
  /-- The mirror host `D_R ⊗ A_L` with the product twisted by the T-form four-cycle, the conjugate T-form chart
  `G' : D_R ⊗ A_L → V_(R,-1) ⊗ V_(R,1)`, the point of `O_L` passed literally, the transit `S'` of the S-host (the
  four-cycle of `H^*`) and the twist `T'` of the product (Lemma 15.16). -/
  hostR_rowUnit : ∀ t, CarrierRowUnit ((DR.tensor AL).pass t)
  hostMulR_hom : Carrier.Hom ((DR.tensor AL).tensor (DR.tensor AL)) (DR.tensor AL)
    (openedMul (coordinateCopy (C := pair.leftSupport))ᴴ
      (fourCycleS charts.left charts.leftForm hadamard.transpose)ᴴ (coordinateCopy (C := Fin q))ᴴ)
  chartR_hom : Carrier.Hom (DR.tensor AL) (R1.tensor Rv)
    (outerChartL (core D.presentation)ᴴ (fineIncidence charts.left))
  chartR_iso : (outerChartL (core D.presentation)ᴴ (fineIncidence charts.left))ᴴ *
    outerChartL (core D.presentation)ᴴ (fineIncidence charts.left) = 1
  hostR_point : ∀ x', passageBlock ((DR.tensor AL).pass false) x' charts.left.referenceClass =
    if x' = charts.left.referenceClass then 1 else 0
  fourCycleR_hom : Carrier.Hom (DR.tensor AL) (AL.tensor DR) (transitS charts.left charts.leftForm hadamard.transpose)
  transitR_hom : Carrier.Hom (DR.tensor AL) (AL.tensor DR) (fourCycleS charts.left charts.leftForm hadamard.transpose)
  /-- The T-form chart `D_R ⊗ A_L → V_(R,1) ⊗ V_(R,-1)`, the conjugate of `G'`. -/
  chartTR_hom : Carrier.Hom (DR.tensor AL) (Rv.tensor R1)
    (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))
  /-- The mixed exchange `τ` of the fine family is the conjugate of the double fine compression of the four-cycle of
  the core (Lemma 15.16). -/
  family_twist : (family.exchange false true).exchange =
    (doubleFineFourCycle charts.right charts.left).map (starRingEnd ℂ)

/-- **The matrices of the shores exist over a given fine palette and fine family** of a support pair of a cyclic
datum with finite raw type (Corollary 15.10, Theorem 15.11, Lemma 15.16): for a fine palette with a source vector `w₀`
of the seed whose flat field is a multiple of `w̄₀`, and a fine family with the two fine charts, `R_L` at that field
and the mixed exchange of Lemma 15.16, there are matrices of the shores with this palette. -/
theorem OddSupportPair.exists_shoreMatrices_of_family (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport)
    (w₀ : Fin q → ℂ) (hw₀ : w₀ ≠ 0) (hS₀ : ∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport)
    (hT₀ : ∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport)
    (κ : ℂ) (hκ : κ ≠ 0) (field : ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j))
    (Ff : NativeNeutralProbeFamily X.palette (FineProbeLabel pair.rightSupport pair.leftSupport))
    (fsh : Ff.shore = id)
    (fchL : Ff.chart false = physicalPinChart (leftColourEmbedding q q) *
      (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) ×
        pair.rightSupport) pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _))
    (fchR : Ff.chart true = physicalPinChart (controlEmbedding q q) *
      (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / pair.leftSupport.card) ×
        pair.leftSupport) pair.leftSupport ℂ).submatrix charts.left.row (Equiv.refl _))
    (frl : (Ff.exchange false false).exchange =
      restrictProbePassage charts.rightForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing
          fun s : pair.rightSupport => X.presentation.field.complexEmbedding
            (X.fieldR (charts.right.column.symm (charts.right.referenceClass, s)))))))
    (κL : ℂ) (hκL : κL ≠ 0)
    (fieldL : ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) = κL * (core D.presentation *ᵥ w₀) j)
    (frr : (Ff.exchange true true).exchange =
      restrictProbePassage charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing
          fun t : pair.leftSupport => X.presentation.field.complexEmbedding
            (X.fieldL (charts.left.column.symm (charts.left.referenceClass, t)))))))
    (frt : (Ff.exchange false true).exchange = (doubleFineFourCycle charts.right charts.left).map (starRingEnd ℂ)) :
    ∃ M : pair.ShoreMatrices C finite charts, M.X = X := by
  obtain ⟨a₀, ha₀⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  have : Nonempty pair.rightSupport := ⟨⟨a₀, ha₀⟩⟩
  -- the host, the chart, the four-cycle and the transit
  obtain ⟨hL, hR, DL, AR, L1, Lv, dlt, art, arf, l1t, l1f, lvt, lvf, hostRU, hostMulH, chartH, chartI,
    hostPt, fourH, transH, dlf⟩ := pair.hostFourCycle_of_cyclic C finite charts conj keep roots hadamard
  -- the cap and the cup of `V`
  obtain ⟨hL₁, hR₁, L1', Lv', l1t', l1f', lvt', lvf', -, -, capH, cupH⟩ :=
    pair.endLetterDual_of_cyclic C finite charts conj keep roots hadamard
  have e1 : L1 = L1' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact l1f.trans l1f'.symm
    · exact l1t.trans l1t'.symm)
  have e2 : Lv = Lv' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact lvf.trans lvf'.symm
    · exact lvt.trans lvt'.symm)
  subst e1 e2
  -- the COPY laws of `D_L`
  obtain ⟨hL₂, hR₂, DL₂, -, -, -, -, -, dl₂t, dl₂f, dlM, dlU, -⟩ :=
    pair.outerConjCharts_of_cyclic C finite charts conj keep roots
  have e3 : DL = DL₂ := Carrier.ext_pass (funext fun s => by
    cases s
    · exact dlf.trans dl₂f.symm
    · exact dlt.trans dl₂t.symm)
  subst e3
  -- `A_L` with its COPY laws and the fine incidence
  obtain ⟨hL₃, hR₃, AL, alt, alf, alM, alU, -, -⟩ :=
    pair.neutralCarrier_of_cyclic C finite charts conj keep roots hadamard
  obtain ⟨hL₄, hR₄, AL₂, iso, inv, al₂t, al₂f, litR⟩ := pair.fineCarrier_of_cyclic C finite charts conj keep roots
  have e4 : AL = AL₂ := Carrier.ext_pass (funext fun s => by
    cases s
    · exact alf.trans al₂f.symm
    · exact alt.trans al₂t.symm)
  subst e4
  have e5 : AL.restrict (fineIncidence charts.right) iso inv = DL := Carrier.ext_pass (funext fun s => by
    cases s
    · rw [Carrier.restrict_pass, alf, dlf]
      rfl
    · exact litR.trans dlt.symm)
  have fineH : Carrier.Hom DL AL (fineIncidence charts.right) := by
    rw [← e5]
    exact Carrier.Hom.restrict AL _ iso inv
  -- the COPY laws of `A_R`
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨-, gramQR⟩ := charts.leftForm.chargedSourceTransport_support hadamard.transpose
  have arM : ∀ t, CarrierMagic (AR.pass t) := by
    intro t
    cases t
    · rw [arf, mul_zero]; exact carrierMagic_powerZero _ gramQR
    · rw [art]; exact carrierMagic_powerZero _ entR.magic
  have arU : ∀ t, CarrierRowUnit (AR.pass t) := by
    intro t
    cases t
    · rw [arf, mul_zero]; exact carrierRowUnit_powerZero _ gramQR
    · rw [art]; exact carrierRowUnit_powerZero _ entR.magic
  -- the pointwise products
  obtain ⟨rightH, leftH⟩ := pair.pointwiseActs_of_cyclic C finite charts L1 AL l1t l1f alt alf
  -- `R_L` is natural
  have rlH := pair.fineSelfPassage_natural_of_cyclic C finite charts conj keep roots X w₀ hS₀ hT₀ κ field
    hL hR DL dlt dlf
  rw [← frl] at rlH
  -- the seed of the wire at `w₀`
  obtain ⟨hL₅, hR₅, L1'', w, l1t'', l1f'', wn, wlit, weq⟩ :=
    pair.wireSeed_of_cyclic_at C finite charts conj keep roots w₀ hw₀ hS₀ hT₀
  have e6 : L1 = L1'' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact l1f.trans l1f''.symm
    · exact l1t.trans l1t''.symm)
  subst e6
  obtain ⟨flR, flL⟩ := pair.outerPointFlips_of_cyclic C finite charts conj keep roots hL hR
  -- the right carriers of the mirror shore
  obtain ⟨R1, Rv, r1t, r1f, rvt, rvf, srcR1, srcRv, cR1Rv, cRvR1, actR, actL, capR, cupR⟩ :=
    pair.mirrorCarriers_of_cyclic C finite charts conj keep roots hL hR AR L1 Lv art arf l1t l1f lvt lvf
  -- the right fine carrier `D_R` and the mirror host
  obtain ⟨DR, drt, drf, drM, drU, fineRH⟩ :=
    pair.mirrorFineCarrier_of_cyclic C finite charts conj keep roots hL hR AR art arf
  obtain ⟨b₀, hb₀⟩ := pair.left.swapShores.rightSupport_nonempty
  have : Nonempty pair.leftSupport := ⟨⟨b₀, hb₀⟩⟩
  obtain ⟨hostRRU, hostMulRH, chartRH, chartRI, hostRPt, fourRH, transRH, chartTRH⟩ :=
    pair.mirrorHost_of_cyclic C finite charts hadamard hL hR DR AR AL L1 Lv R1 Rv drf drM drU fineRH art arf alt
      alf l1t l1f lvt lvf r1t r1f rvt rvf srcR1 srcRv actL actR
  exact ⟨⟨hadamard, hL, hR, X, w₀, hw₀, hS₀, hT₀, κ, hκ, field, Ff, fsh, fchL, fchR, frl, DL, AR, L1, Lv, AL,
    dlt, dlf, art, arf, l1t, l1f, lvt, lvf, alt, alf, w, wn, wlit, weq, dlM, dlU, arM, arU, alM, alU, fineH,
    rightH, leftH, hostRU, hostMulH, chartH, chartI, hostPt, fourH, transH, capH, cupH, rlH, flR, flL,
    R1, Rv, r1t, r1f, rvt, rvf, srcR1, srcRv, cR1Rv, cRvR1, actR, actL, capR, cupR, κL, hκL, fieldL, frr,
    DR, drt, drf, drM, drU, fineRH, hostRRU, hostMulRH, chartRH, chartRI, hostRPt, fourRH, transRH, chartTRH,
    frt⟩, rfl⟩

/-- **The matrices of the shores exist at every support pair** of a cyclic datum with finite raw type
(Lemma 15.16, Section 15). -/
theorem OddSupportPair.nonempty_shoreMatrices (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    Nonempty (pair.ShoreMatrices C finite charts) := by
  obtain ⟨X, ⟨w₀, hw₀, hS₀, hT₀, ⟨κ, hκ, field⟩, κL, hκL, fieldL⟩, Ff, fsh, fchL, fchR, -, -, frt, -, -, frl,
    frr⟩ := pair.exists_fineFamilyRL_of_cyclic C finite charts conj keep roots
  obtain ⟨M, -⟩ := pair.exists_shoreMatrices_of_family C finite charts conj keep roots X w₀ hw₀ hS₀ hT₀ κ hκ
    field Ff fsh fchL fchR frl κL hκL fieldL frr frt
  exact ⟨M⟩

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The matrix laws of the S-host** (Lemma 15.16): `R_L` of the fine family with its
unitarity, COPY
and unit laws, the four-cycle `S`, `T^*`, and the braid (Lemma 13.9). -/
theorem shostLaws :
    SHostMatrixLaws (coordinateCopy (C := pair.rightSupport))ᴴ (coordinateCopy (C := Fin q))ᴴ
      (onesCol pair.rightSupport) (onesCol (Fin q)) (M.family.exchange false false).exchange
      (fourCycleS charts.right charts.rightForm M.hadamard) (transitS charts.right charts.rightForm M.hadamard)ᴴ :=
  shostMatrixLaws_of charts.right charts.rightForm M.hadamard (M.family.exchange false false).exchange
    (M.family.exchange false false).iso (M.family.exchange false false).coiso
    (M.family.exchange false false).copyLeft (M.family.exchange false false).copyRight
    (M.family.exchange false false).units
    (SupportFinePalette.braid M.X charts.right charts.rightForm M.hadamard M.family M.family_shore
      M.family_chart)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
