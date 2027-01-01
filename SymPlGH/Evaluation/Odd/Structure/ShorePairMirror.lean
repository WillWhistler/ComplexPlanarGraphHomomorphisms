module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairCodeLaws
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightSide
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers
public import SymPlGH.Evaluation.Odd.Fine.SHostLawsStar
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total-zero pair of the mirror shore (Lemma 15.16)

Lemma 15.16 (`P_B` passes the S-host and the seed cables (it fixes the tensor of the units, which the host and
the old passages pass literally, and Lemma 13.3 applies); the mirror shore is the construction for the core `H^*` with
the shores exchanged, and its self-passage `R_R` is the conjugate of the right fine self-passage of the family).

The S-host of the mirror shore is the conjugate of the S-host of the T-form: its self-passage is the conjugate of the
right fine self-passage of the family, its host passage the transit `S'`, the conjugate of the four-cycle of the
T-form. Its total-zero pair is the conjugate `P̄_DD` of the total-zero pair `P_DD` of the right fine strand `D_R`, for
a `FineCodeData` at the fine palette of the shore matrices and both of their charts.

* `pairCableMat_map_star`, `pairCable_comm_map_star`, `copySandwich_map_star`: the conjugates of the cable over a
  pair, of a map passing it, and of the COPY sandwich;
* `FineCodeData.totalZeroPair_map_star_actual`: `P̄_DD` is actual at the same charts, which are real
  (`ResiduePalette.currentCodeMapBank_conjugate`); it is an orthogonal projection fixing the tensor of the units;
* `ShoreMatrices.rightTotalZeroPair_hom`: **`P̄_DD` is a carrier map of `D_R ⊗ D_R` for the outer code family**: `O_L`
  passes `D_R` literally, and `P̄_DD` commutes with the cable over the pair of `O_R` through `D_R` by Lemma 13.3 for
  `P̄_DD`
  itself (`SupportFinePalette.jointCable_comm`); the blocks of that cable are not real;
* `ShoreMatrices.rightTotalZeroPair_cableR`, `rightTotalZeroPair_cableS`: `P̄_DD` passes the cables of the
  self-passage and of the transit of the mirror S-host: the conjugates of Lemma 13.3 for `P_DD`, with the right fine
  self-passage and with the four-cycle of the T-form at the transposed fine palette
  (`SupportFinePalette.pairCable_fourCycle_comm`);
* `ShoreMatrices.rightPDD`: **the total-zero pair of the mirror shore**; `ShoreMatrices.shorePairCodeR`: the
  coordinates of the two letters of the probe of the mirror shore on the span of `1` and `P̄_DD`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Kronecker

section Conj

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The conjugate of the cable over a pair is the cable of the conjugate. -/
theorem pairCableMat_map_star (g : Matrix (Y × X) (X × Y) ℂ) :
    (pairCableMat g).map star = pairCableMat (g.map star) := by
  simp only [pairCableMat, starMap_mul, kron_map_star, one_map_star, starMap_conjTranspose, assocMat_map_star]

/-- **A map passing the cable over a pair of `g` has its conjugate passing the cable of the conjugate of `g`.** -/
theorem pairCable_comm_map_star (g : Matrix (Y × X) (X × Y) ℂ) (A : Matrix (X × X) (X × X) ℂ)
    (h : pairCableMat g * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * pairCableMat g) :
    pairCableMat (g.map star) * (A.map star ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ A.map star) * pairCableMat (g.map star) := by
  have e := congrArg (fun N => N.map star) h
  simp only [starMap_mul, kron_map_star, one_map_star, pairCableMat_map_star] at e
  exact e

/-- The conjugate of the COPY sandwich is the COPY sandwich of the conjugate. -/
theorem copySandwich_map_star (A : Matrix (X × X) (X × X) ℂ) :
    (copySandwich A).map star = copySandwich (A.map star) := by
  simp only [copySandwich, starMap_mul, kron_map_star, one_map_star, starMap_conjTranspose, coordinateCopy_map_star,
    ← Matrix.submatrix_map]

end Conj

namespace Fine.FineCodeData

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- **The conjugate of `P_DD` is actual** on the two sites of the strand, at the same charts: the charts of the fine
strands are real. -/
theorem totalZeroPair_map_star_actual (i : Bool) :
    (d.totalZeroPair i).map star ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i))
      (neutralChannelWord (d.F.shore i)) 0 0 (orderedProductChart (d.F.chart i) (d.F.chart i))
      (orderedProductChart (d.F.chart i) (d.F.chart i)) := by
  have h := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right
    (d.totalZeroPair_actual i)
  have hc : (d.F.chart i).map (starRingEnd ℂ) = d.F.chart i := by
    ext x j
    exact d.real i x j
  rw [orderedProductChart_map_star, hc, neg_zero] at h
  exact h

/-- The conjugate total-zero projections are Hermitian. -/
theorem totalZeroPair_map_star_hermitian (i : Bool) : ((d.totalZeroPair i).map star).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← starMap_conjTranspose, (d.totalZeroPair_hermitian i).eq]

/-- The conjugate total-zero projections are idempotent. -/
theorem totalZeroPair_map_star_idem (i : Bool) : IsIdempotentElem ((d.totalZeroPair i).map star) := by
  unfold IsIdempotentElem
  rw [← starMap_mul, (d.totalZeroPair_idem i).eq]

/-- The conjugate of the total-zero pair matrix fixes the all-ones vector. -/
theorem totalZeroPair_map_star_fix (i : Bool) :
    (d.totalZeroPair i).map star *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext x
  have e := congrArg star (congrFun (d.totalZeroPair_fix i) x)
  simp only [Matrix.mulVec, dotProduct, star_sum, star_one, mul_one] at e
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one] using e

end Fine.FineCodeData

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- **The conjugate total-zero pair of `D_R` is a carrier map of `D_R ⊗ D_R` for the outer code family** (Lemma 15.16,
by Lemma 13.3): `O_L` passes `D_R`
literally, and the conjugate of `P_DD`, itself actual, commutes with the cable over the pair of `O_R` through `D_R`
by Lemma 13.3 (Lemma 15.16). -/
theorem rightTotalZeroPair_hom :
    Carrier.Hom (M.DR.tensor M.DR) (M.DR.tensor M.DR) ((d.totalZeroPair true).map star) := by
  have hpass : M.DR.pass true = restrictProbePassage (fineIncidence charts.left) charts.right.neutralPassage := by
    rw [M.DR_true, MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral']
    rfl
  have hostFix : ∀ c c', passageBlock (restrictProbePassage (fineIncidence charts.left)
      charts.right.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) =
      (if c = c' then (fun _ => (1 : ℂ)) else 0 : pair.leftSupport → ℂ) := by
    intro c c'
    rw [← hpass]
    exact block_fix_of_rowUnit (M.DR.pass true) (M.DR.unitary true).2 (M.DR_rowUnit true) c c'
  have hshore : d.F.shore true = true := congrFun d.shore true
  have act := d.totalZeroPair_map_star_actual true
  rw [hshore, d.chartR] at act
  have wire := d.F.wire true
  rw [hshore, d.chartR] at wire
  have h := M.X.jointCable_comm charts.right charts.rightForm charts.left charts.leftForm
    ((d.totalZeroPair true).map star) (d.totalZeroPair_map_star_hermitian true) (d.totalZeroPair_map_star_idem true)
    (d.totalZeroPair_map_star_fix true) act wire hostFix
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  intro s a b
  cases s
  · have e : passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b =
        if a = b then 1 else 0 := by
      rw [M.DR_false]
      exact literalCable_block a b
    change passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b
    rw [e]
    split_ifs <;> simp
  · have hb := cable_blocks_of_joint _ _ h a b
    change passageBlock (successiveCarrierPassage (M.DR.pass true) (M.DR.pass true)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DR.pass true) (M.DR.pass true)) a b
    rw [hpass]
    exact hb

/-- **The conjugate total-zero pair of `D_R` passes the cable of the self-passage of the mirror S-host** (Lemma 13.3):
`P_DD` passes the cable over the pair of the right fine self-passage, and the self-passage of the mirror shore is its
conjugate. -/
theorem rightTotalZeroPair_cableR :
    pairCableMat ((M.family.exchange true true).exchange.map star) *
        ((d.totalZeroPair true).map star ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (d.totalZeroPair true).map star) *
        pairCableMat ((M.family.exchange true true).exchange.map star) := by
  have act := d.totalZeroPair_actual true
  have hshore : d.F.shore true = M.family.shore true := by
    rw [d.shore, M.family_shore]
  have hchart : d.F.chart true = M.family.chart true := by
    rw [d.chartR, M.family_chartR]
  rw [hshore, hchart] at act
  exact pairCable_comm_map_star _ _ (pairCableMat_comm_of_projection (M.family.exchange true true)
    (M.family.isometry true) (M.family.isometry true) (M.family.wire true) (M.family.wire true)
    (d.totalZeroPair true) (d.totalZeroPair_hermitian true) (d.totalZeroPair_idem true) (d.totalZeroPair_fix true)
    act M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right (M.X.finite _))

/-- **The conjugate total-zero pair of `D_R` passes the cable of the transit of the mirror S-host** (Lemma 13.3): `P_DD`
passes the cable over the pair of the four-cycle of the T-form, at the transposed fine palette where `D_R` is the
strand of the left chart, and the transit is its conjugate. -/
theorem rightTotalZeroPair_cableS :
    pairCableMat (transitS charts.left charts.leftForm M.hadamard.transpose) *
        ((d.totalZeroPair true).map star ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (d.totalZeroPair true).map star) *
        pairCableMat (transitS charts.left charts.leftForm M.hadamard.transpose) := by
  have hshore : d.F.shore true = true := congrFun d.shore true
  have act := d.totalZeroPair_actual true
  rw [hshore, d.chartR] at act
  have wire := d.F.wire true
  rw [hshore, d.chartR] at wire
  have actT := M.X.palette.currentCodeMapBank_swapShores act
  have wireT := M.X.palette.currentCodeMapBank_swapShores wire
  have hC : swapPacketChart (physicalPinChart (controlEmbedding q q)) =
      physicalPinChart (leftColourEmbedding q q) := by
    rw [← swapPacketChart_leftPin (q := q), swapPacketChart_involutive]
  have chartT : (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left).submatrix
      (fun x => Sum.swap ∘ x) id = physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left := by
    change swapPacketChart _ = _
    rw [swapPacketChart_mul, hC]
  have pairChartT : (orderedProductChart (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left)
      (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left)).submatrix (fun x => Sum.swap ∘ x) id =
      orderedProductChart (physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left)
        (physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_product, swapPacketChart_mul, hC]
  have wordT : (Bool.not ∘ neutralChannelWord true : Fin 2 → Bool) = neutralChannelWord false := by
    funext i; fin_cases i <;> rfl
  have siteT : (Bool.not ∘ (fun _ : Fin 1 => true)) = (fun _ : Fin 1 => false) := by
    funext i; rfl
  change d.totalZeroPair true ∈ M.X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 2 → M.X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 2 → M.X.palette.PortCurrent)) _ _
    at actT
  change (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈ M.X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 1 → M.X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 1 → M.X.palette.PortCurrent)) _ _
    at wireT
  rw [wordT] at actT
  rw [siteT] at wireT
  change d.totalZeroPair true ∈ M.X.transpose.palette.currentCodeMapBank (neutralChannelWord false)
    (neutralChannelWord false) 0 0 _ _ at actT
  change (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈ M.X.transpose.palette.currentCodeMapBank
    (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0 _ _ at wireT
  rw [pairChartT] at actT
  rw [chartT] at wireT
  have h := M.X.transpose.pairCable_fourCycle_comm charts.left charts.leftForm M.hadamard.transpose
    (d.totalZeroPair true) (d.totalZeroPair_hermitian true) (d.totalZeroPair_idem true) (d.totalZeroPair_fix true)
    actT wireT
  have hc := pairCable_comm_map_star _ _ h
  rwa [fourCycleS_map_star] at hc

/-- **The total-zero pair of the mirror shore** (Lemmas 15.16 and 43.6): the conjugate of the total-zero
pair `P_DD` of the right fine strand of a `FineCodeData` at the fine palette of the shore matrices and both of their
charts. -/
def rightPDD : M.rightSide.PDD where
  P := (d.totalZeroPair true).map star
  s := d.s true
  s_pos := by
    obtain ⟨-, pos, -⟩ := d.flatAtoms true
    exact pos
  hom := M.rightTotalZeroPair_hom d
  idem := (d.totalZeroPair_map_star_idem true).eq
  conjTranspose := (d.totalZeroPair_map_star_hermitian true).eq
  reversedTranspose := by
    have h := congrArg (fun A => A.map star) (d.totalZeroPair_reversedTranspose true)
    simp only [← Matrix.submatrix_map, Matrix.transpose_map] at h
    exact h
  fix := d.totalZeroPair_map_star_fix true
  copy := by
    have h := congrArg (fun A => A.map star) (d.copySandwich_totalZeroPair true)
    simp only [copySandwich_map_star, smul_map_star, one_map_star, star_inv₀, star_natCast] at h
    exact h
  cableR := M.rightTotalZeroPair_cableR d
  cableS := M.rightTotalZeroPair_cableS d

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)
  (hi : O.sort i = false)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
