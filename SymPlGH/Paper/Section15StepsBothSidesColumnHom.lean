module

public import SymPlGH.Paper.Section15StepsStringPassagesProofCoarseHom
public import SymPlGH.Paper.Section15StepsColumnsListBanksPass
public import SymPlGH.Paper.Section15StepsColumnsTransferIota

/-!
# Section 15.11, Lemma 15.39 (7h): the passage of the fine classes of columns through a string commutes with the
# passages of the coarse classes

The two sides exchanged in the five-wire argument of 7g: a passage `u` of the fine classes of columns `D_R` through a
string `T` of legs, supported on the diagonal block `B_L` of the passage of the coarse classes of rows at their
reference class, realisable at the wires of the shores and with the seed `w̃_T` transparent, is a map of carriers
`D_R T → T D_R` for both coarse label wires.

* `refBlockL`: the cut `B_L`, with `refBlockL_herm`, `refBlockL_idem`, `refBlockL_comm`, `refBlockL_seed`,
  `refBlockL_mem`;
* `colStringPass_mem`, `rightFine_copy`: the passage and COPY of the fine classes of columns as members;
* `colStringPass_hom`: the passage is a map of carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

section Block

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (T : List Bool)

/-- **The cut `B_L` of a string at the reference class of rows**: the diagonal block of the passage of the coarse
classes of rows at their reference class. -/
abbrev refBlockL : Matrix (strType q T) (strType q T) ℂ :=
  (passageBlock (((shoreKindCharts M).strCarrier T).pass false) (refCC M) (refCC M))ᴴ

theorem refBlockL_eq :
    refBlockL M T = passageBlock (((shoreKindCharts M).strCarrier T).pass false) (refCC M) (refCC M) :=
  ((((shoreKindCharts M).strCarrier T).magic false).hermitian _ _).eq

theorem refBlockL_herm : (refBlockL M T)ᴴ = refBlockL M T := by
  rw [refBlockL_eq]
  exact ((((shoreKindCharts M).strCarrier T).magic false).hermitian _ _).eq

theorem refBlockL_idem : refBlockL M T * refBlockL M T = refBlockL M T := by
  rw [refBlockL_eq, (((shoreKindCharts M).strCarrier T).magic false).rowProduct]
  simp

/-- **`B_L` commutes with every block of the passages of both coarse label wires** through the string. -/
theorem refBlockL_comm (s : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b * refBlockL M T =
      refBlockL M T * passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b := by
  rw [refBlockL_eq, block_mul_pointBlock _ M.flipsL, Fintype.sum_eq_single (refCC M, b)]
  · rw [cross_column_flips _ M.flipsL]
    simp
  · intro j hj
    have hn : ¬ (j.1 = refCC M ∧ j.2 = b) := fun h => hj (Prod.ext h.1 h.2)
    rw [cross_column_flips _ M.flipsL]
    simp [hn]

theorem refBlockL_seed : refBlockL M T *ᵥ strSeed M T = strSeed M T := by
  rw [refBlockL_eq, strSeed_transparent M T false]
  simp

end Block

section Bank

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Record.Direct (emptyChart)
open SymPlGH.Decision.Spaces.Pair (isoMat isoMat_spec)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer roots conj keep in
/-- **The cut `B_L` of a string is a member** at the chart of the string. -/
theorem refBlockL_mem (positive : 0 < q) (T : List Bool) :
    refBlockL M T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      ((shoreKindCharts M).legString T).side ((shoreKindCharts M).legString T).side
      ((shoreKindCharts M).legString T).current ((shoreKindCharts M).legString T).current
      ((shoreKindCharts M).legString T).chart ((shoreKindCharts M).legString T).chart := by
  rw [refBlockL_eq]
  exact bank_passageBlock (local_adjointClosed conj keep C) (outerCodeChart_iso S.charts false)
    ((shoreKindCharts M).legString T).iso _ _ (strCarrier_pass_mem_sort M xfer positive false T)
    (legString_wire (M := M) C positive T) _ _ (outerCode_pointLeft xfer S.charts C finite roots)
    (outerCode_pointLeft xfer S.charts C finite roots)

include xfer conj keep in
/-- **The passage of the fine classes of columns through a string is a member** in the ordered product of the fine
chart and the chart of the string, when its adjoint is realisable at the wires of the shores. -/
theorem colStringPass_mem (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (T : List Bool) (u : Matrix (strType q T × pair.leftSupport) (pair.leftSupport × strType q T) ℂ)
    (real : (((shoreKindCharts M).legString T).tensor (shoreFineWires M d).wordR).Realisable
      ((shoreFineWires M d).wordR.tensor ((shoreKindCharts M).legString T)) uᴴ) :
    u ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) ((shoreKindCharts M).legString T).side)
      (Fin.append ((shoreKindCharts M).legString T).side (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) ((shoreKindCharts M).legString T).current)
      (Fin.append ((shoreKindCharts M).legString T).current (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) ((shoreKindCharts M).legString T).chart)
      (orderedProductChart ((shoreKindCharts M).legString T).chart (dChartR M)) := by
  have h := WordChart.Realisable.adjoint C conj keep real
  unfold WordChart.Realisable at h
  rw [wordChart_tensor_chart, wordChart_tensor_chart, fineWordR_eq M d] at h
  rw [rightHostAR_currents M]
  rw [← Matrix.conjTranspose_conjTranspose u]
  exact h

include xfer in
/-- **COPY of the fine classes of columns is a member** at the fine chart, transferred from the fine palette. -/
theorem rightFine_copy :
    coordinateCopy (C := pair.leftSupport) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightHostAR M).word) (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (currents (rightHostAR M).word) (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (dChartR M) (orderedProductChart (dChartR M) (dChartR M)) := by
  have h := M.family.copy true
  rw [M.family_chartR, M.family_shore, append_zero_currents'] at h
  have h' := fineToLocal_zero xfer h
  have e : Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word) = 0 := by
    rw [rightHostAR_currents M]; exact append_zero_currents _ _
  rw [e, rightHostAR_currents M]
  exact h'

include xfer roots conj keep in
/-- **Lemma 15.39, the passage of the fine classes of columns through a string commutes with the passages of the
coarse classes**: a passage `u` of the fine classes of columns through the string `T`, on the
range of the cut `B_L` at the reference class of rows, realisable at the wires of the shores and with the seed `w̃_T`
transparent, is a map of carriers `D_R T → T D_R` for both coarse label wires. The coarse passages keep `B_L`; restricted
to its range the passages of `D_R`, of the coarse classes through `T` and `u` are unitary passages with the common
transparent vector `w̃_T`, and the five-wire lemma gives their half-braid. -/
theorem colStringPass_hom (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (T : List Bool) (u : Matrix (strType q T × pair.leftSupport) (pair.leftSupport × strType q T) ℂ)
    (hu : PassageOnRange (refBlockL M T) u)
    (real : (((shoreKindCharts M).legString T).tensor (shoreFineWires M d).wordR).Realisable
      ((shoreFineWires M d).wordR.tensor ((shoreKindCharts M).legString T)) uᴴ)
    (seed : Transparent u (strSeed M T)) :
    CodeFamily.Carrier.Hom (M.DR.tensor ((shoreKindCharts M).strCarrier T))
      (((shoreKindCharts M).strCarrier T).tensor M.DR) u := by
  obtain ⟨hJ1, hJ2⟩ := isoMat_spec (refBlockL_herm M T) (refBlockL_idem M T)
  set JR := isoMat (refBlockL M T) with hJR
  have hu' : PassageOnRange (JR * JRᴴ) u := by rw [hJ2]; exact hu
  have proj : JR * JRᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      ((shoreKindCharts M).legString T).side ((shoreKindCharts M).legString T).side
      ((shoreKindCharts M).legString T).current ((shoreKindCharts M).legString T).current
      ((shoreKindCharts M).legString T).chart ((shoreKindCharts M).legString T).chart := by
    rw [hJ2]; exact refBlockL_mem M xfer roots conj keep positive T
  have hH : (((shoreKindCharts M).legString T).chart * JR)ᴴ * (((shoreKindCharts M).legString T).chart * JR) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ((shoreKindCharts M).legString T).chart,
      ((shoreKindCharts M).legString T).iso, Matrix.one_mul, hJ1]
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  have uMem := colStringPass_mem M xfer conj keep d T u real
  intro s a b
  have : Nonempty ((outerCodeFamily _ _ M.hL M.hR).X s) := ⟨M.pt s⟩
  have : Nonempty (outerClasses (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) s) := ⟨M.pt s⟩
  have hcomm : ∀ a b, passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b * (JR * JRᴴ) =
      (JR * JRᴴ) * passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b := by
    intro a b; rw [hJ2]; exact refBlockL_comm M T s a b
  have magU := restrict_magic_of_comm hJ1 (((shoreKindCharts M).strCarrier T).magic s) hcomm
  have magV := restrict_magic_of_onRange hJ1 hu'
  have hseedQ : JR *ᵥ (JRᴴ *ᵥ strSeed M T) = strSeed M T := by
    rw [Matrix.mulVec_mulVec, hJ2, refBlockL_seed]
  have live : JRᴴ *ᵥ strSeed M T ≠ 0 := by
    intro h
    apply strSeed_ne M T
    rw [← hseedQ, h, Matrix.mulVec_zero]
  have pointU : ∀ i, passageBlock (restrictBetweenCurrentCharts JR JR (((shoreKindCharts M).strCarrier T).pass s)) i i
      *ᵥ (JRᴴ *ᵥ strSeed M T) = JRᴴ *ᵥ strSeed M T := by
    intro i
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ,
      strSeed_transparent M T s i i]
    simp
  have pointV : ∀ j, passageBlock (restrictBetweenCurrentCharts JR JR u) j j
      *ᵥ (JRᴴ *ᵥ strSeed M T) = JRᴴ *ᵥ strSeed M T := by
    intro j
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, seed j j]
    simp
  have copyMat : ∀ (Y : Type) [DecidableEq Y], copyMatrix Y = coordinateCopy (C := Y) := by
    intro Y _
    ext ⟨k, l⟩ i
    simp only [copyMatrix, coordinateCopy, Prod.ext_iff]
  have copyA := outerCode_comul xfer S.charts roots C conj keep s
  rw [copyMat] at copyA
  have braid := (FramedCyclicPresentation.localPalette D period).probeHalfBraid_of_currentHost
    (outerCodeChart_iso S.charts s) (d_isoR M) hH (M.DR.pass s)
    (restrictBetweenCurrentCharts JR JR (((shoreKindCharts M).strCarrier T).pass s))
    (restrictBetweenCurrentCharts JR JR u) (M.DR.unitary s).1 (M.DR.unitary s).2 magU.unitary.2 magV.unitary.2
    ((matrixPassNatural_copyProduct_iff _).mpr (M.DR.magic s).rowProduct)
    (secondCopy_of_carrierMagic (M.DR_magic s))
    ((matrixPassNatural_copyProduct_iff _).mpr magU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr magV.rowProduct)
    (probeExchangeUnits_of_magic (M.DR.magic s) (M.DR_rowUnit s))
    (JRᴴ *ᵥ strSeed M T) live pointU pointV
    (FineBase.pass_mem xfer (rightFine M xfer) s)
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (outerCodeChart_iso S.charts s) ((shoreKindCharts M).legString T).iso JR
      (((shoreKindCharts M).strCarrier T).pass s) (outerCode_wire xfer S.charts s) proj
      (strCarrier_pass_mem_sort M xfer positive s T))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d_isoR M) ((shoreKindCharts M).legString T).iso JR u (rightFine_wire M xfer) proj uMem)
    copyA (rightFine_copy M xfer) (outerCode_wire xfer S.charts s) (rightFine_wire M xfer)
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire proj)
    Mi.placement Mi.edge Mi.left Mi.right conj keep (C.finite_markedRays_of_rawType finite _)
  have hb := ProbeHalfBraid.unrestrict hJ1 hcomm (fun a b => hu'.2.2.1 a b) braid
  have hc := (commutesPass_iff_block _ _ _).1 (commutesPass_of_braid hb)
  exact hc a b

end Bank

end Corner

end SymPlGH.Paper.Section15Steps
