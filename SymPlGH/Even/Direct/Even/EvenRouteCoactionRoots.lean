module

public import SymPlGH.Even.Direct.Even.EvenRouteCoactionKinds
public import SymPlGH.Even.Direct.CarrierMaximalCodePassage
public import SymPlGH.Problem.Native.NativeBankEntryPlacement
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Even.Direct.EntranceExchanges

/-!
# The roots of the maximal codes are member states; the rails at the roots

Lemma 14.13 (the vacuum of a bank current is the marked root atom of its occupied chart), Lemma 14.24 (the pointed
codes `Q_L`, `Q_R` with the points `P_0^s / d_Q^(1/2)` of `Q_s`; the points `e_0^L`, `e_0^R` pass every passage of F),
and Lemma 14.37.

* `rootPoint_mem`: the state `e_root` of the root of the maximal code of a bank is a member at the chart
  of the code. It is the vacuum of the identity current (`exists_markedBankVacuum` at
  `exists_identityBankPlacement`), the projection of the two isolated unit vertices, whose unnormalized
  atom column is the atom length times the normalized column; the atom length lies in the field.
* `rightRail_coactionMem`, `leftRail_coactionMem`: the coactions of the two orientations of the rails
  `A_R`, `A_L`, read by `Q_R`, `Q_L` at their roots, are members of the local palette with extended
  coefficients (`railName_coactionMem` with `rootPoint_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section Roots

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)}
  {C : NativeUniformCodeModel R side colour P.field.complexEmbedding} (Bk : NativeBankShoreData C)

/-- The unnormalized chart of the identity current is the atom length times the chart of the code. -/
theorem unnormalizedPhysicalAtomChart_one :
    C.unnormalizedPhysicalAtomChart 1 Bk.root = C.codeAtomLength Bk.root • C.physicalCodeAtomProbeChart Bk.root := by
  unfold NativeUniformCodeModel.unnormalizedPhysicalAtomChart NativeUniformCodeModel.physicalCodeAtomProbeChart
  rw [C.carriedAtomProbeChart_one, Matrix.mul_smul]

/-- **The root of a maximal code is a member state** (Lemmas 14.13 and 14.24): the vacuum of the identity
current, read at the chart of the code, when the atom length lies in the field. -/
theorem rootPoint_mem (rootK : P.field.K) (rootRead : P.field.complexEmbedding rootK = C.codeAtomLength Bk.root) :
    codePointColumn Bk.root ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) (neutralChannelWord side) 0 0
      (emptyChart q) (C.physicalCodeAtomProbeChart Bk.root) := by
  obtain ⟨M, hM⟩ := Bk.exists_identityBankPlacement
  obtain ⟨G, s, read⟩ := C.exists_markedBankVacuum Bk.control Bk.typed (fun a => by simpa using Bk.line a) M
  have live : rootK ≠ 0 := fun h => C.atomChartLength_live Bk.root (by rw [← rootRead, h, map_zero])
  refine ⟨G, (s : P.field.K) * rootK, mul_ne_zero s.ne_zero live, ?_⟩
  ext y x
  rw [Matrix.map_apply, read y x, hM, unnormalizedPhysicalAtomChart_one Bk]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, codePointColumn, Matrix.of_apply,
    Matrix.conjTranspose_apply, emptyChart, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Fintype.sum_unique, star_one, map_mul, rootRead]
  ring

end Roots

section Entrance

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {Ex : ExactFieldPresentation} (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

end Entrance

end SymPlGH.Record.Direct
