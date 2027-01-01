module

public import SymPlGH.Paper.Section15StepsShoreChartsMembers
public import SymPlGH.Paper.Section15StepsTransferListActions
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnCharts
public import SymPlGH.Paper.Section15StepsColumnsTransferListActions
public import SymPlGH.Paper.Section15StepsColumnsTransferLetters

/-!
# Lemma 15.36 (7e): the transfer wire

At the matrices of the left shore, with lists of `N + 1` numbers adjoined, the place `p = γ_𝔯(e_{csup})` at the
number `r`, `A = L_0` and the transfer wire `𝒥 = (A A)^p` (`Corner.transferProj`):

* `lemma_15_36`: **Lemma 15.36** for the fine classes of rows: the map `ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)` from
  `𝒥` into `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y` is realisable; `n_R ι` is an isometry on `𝒥`; the projection `Q_ι` onto its
  range is realisable and preserved by the passage `c_𝒱` of the fine classes of rows through `𝒱`; so these
  pass `𝒥` by `c_𝒥 = n_R² (ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)`, a realisable passage (`c_𝒥^* c_𝒥 = 1 ⊗ l(p) r(p)`,
  `c_𝒥 c_𝒥^* = l(p) r(p) ⊗ 1`, and `ι` carries it to `c_𝒱`) that commutes with the two actions of `𝒩` and
  has `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` transparent; and the two actions of the fine classes on `𝒥`, on its first
  and on its second letter, commute with the passages.
* `lemma_15_36_columns`: the same for the fine classes of columns, on the other side.

Here `n_R = q / |S|`, so `n_R^{-2}` is `transferScale ^ 2 = (|S| / q)²`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Rows

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer roots conj keep in
set_option maxHeartbeats 1000000 in
/-- **Lemma 15.36** ((7e) the transfer wire), for the fine classes of rows: with `N + 1` numbers on the lists and
the place at the number `r`,
(1) `ι` is realisable, into the string `Vᵛ V Vᵛ V` and into `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y` (read letterwise);
(2) `n_R ι` is an isometry: `ι^* ι = n_R^{-2}` on `𝒩 ⊗ A ⊗ A`, and on `𝒱`, `ι^* ι = n_R^{-2} l(p) r(p)`;
(3) the projection `Q_ι = n_R² ι ι^*` onto its range is realisable, and the passage `c_𝒱` of the fine classes of
rows through `𝒱` preserves it, `c_𝒱 (1 ⊗ Q_ι) = (Q_ι ⊗ 1) c_𝒱`;
(4) `c_𝒥 = n_R² (ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)`, `ι` carries `c_𝒥` to `c_𝒱`, and `c_𝒥` is a passage through `𝒥`:
`c_𝒥^* c_𝒥 = 1 ⊗ l(p) r(p)`, `c_𝒥 c_𝒥^* = l(p) r(p) ⊗ 1`;
(5) `c_𝒥` is realisable, for every choice `d` of the fine code data;
(6) `c_𝒥` commutes with the two actions of `𝒩`;
(7) the vector `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` is transparent;
(8) the actions of the fine classes on the first and on the second letter of `𝒥` commute with the passages. -/
theorem lemma_15_36_core (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    (Corner.transferIota M (N + 1) r ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (transShores D period N)
          (ambShores D period N) (transCurrents D period N) (ambCurrents D period N) (transChart M N) (ambChart M N) ∧
      Corner.transferIotaV M (N + 1) r ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (transShores D period N) (vShores D period N) (transCurrents D period N) (vCurrents D period N)
        (transChart M N) (vLetterChart M N)) ∧
    ((Corner.transferIota M (N + 1) r)ᴴ * Corner.transferIota M (N + 1) r =
        (Corner.transferScale (pair := pair) (q := q)) ^ 2 • 1 ∧
      (Corner.transferIotaV M (N + 1) r)ᴴ * Corner.transferIotaV M (N + 1) r =
        (Corner.transferScale (pair := pair) (q := q)) ^ 2 • Corner.transferProj M (N + 1) r) ∧
    (Corner.transferRangeProj M (N + 1) r ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (vShores D period N) (vShores D period N) (vCurrents D period N) (vCurrents D period N)
        (vLetterChart M N) (vLetterChart M N) ∧
      CommutesPass (Corner.transferAmbPass M (N + 1)) (Corner.transferAmbPass M (N + 1))
        (Corner.transferRangeProj M (N + 1) r)) ∧
    (Corner.transferPass M (N + 1) r =
        ((Corner.transferScale (pair := pair) (q := q)) ^ 2)⁻¹ • Corner.transferCompress M (N + 1) r ∧
      CommutesPass (Corner.transferPass M (N + 1) r) (Corner.transferAmbPass M (N + 1))
        (Corner.transferIotaV M (N + 1) r) ∧
      (Corner.transferPass M (N + 1) r)ᴴ * Corner.transferPass M (N + 1) r =
          (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Corner.transferProj M (N + 1) r ∧
      Corner.transferPass M (N + 1) r * (Corner.transferPass M (N + 1) r)ᴴ =
          Corner.transferProj M (N + 1) r ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) ∧
    (∀ d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left,
      ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
          ((legAWord D period).tensor (legAWord D period)))).Realisable
        ((((shoreKindCharts M).listChart (listR (N + 1))).tensor
          ((legAWord D period).tensor (legAWord D period))).tensor (shoreFineWires M d).wordL)
        (Corner.transferPass M (N + 1) r)) ∧
    Corner.transferPass_actions_statement M (N + 1) r ∧
    Transparent (Corner.transferPass M (N + 1) r) (Corner.transferProj M (N + 1) r *ᵥ fun _ => 1) ∧
    Corner.transferPass_letters_statement M (N + 1) r := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive N r
  have hlaws := Corner.transferPass_laws M (N + 1) r hfin
  exact ⟨⟨transferIota_mem M xfer roots conj keep positive N r,
      transferIotaV_mem_letter M xfer roots conj keep positive N r⟩,
    ⟨Corner.iota_isometry M (N + 1) r, Corner.iotaV_isometry M (N + 1) r⟩,
    ⟨transferRangeProj_mem_letter M xfer roots conj keep positive N r, Corner.transfer_range_step M (N + 1) r hfin⟩,
    ⟨Corner.transferPass_eq M (N + 1) r, Corner.iota_commutesPass M (N + 1) r hfin, hlaws.1, hlaws.2⟩,
    fun d => transferPass_realisable M xfer roots conj keep positive d N r,
    Corner.transferPass_actions M (N + 1) r hfin, Corner.transferSeed_transparent M (N + 1) r,
    Corner.transferPass_letters M (N + 1) r hfin⟩

end Rows

section Columns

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
set_option maxHeartbeats 1000000 in
/-- **Lemma 15.36** ((7e) the transfer wire), for the fine classes of columns, on the other side: the eight
clauses of `lemma_15_36` with the coarse classes of rows, the leg `A = R_0` and `n_L = q / |T|`. -/
theorem lemma_15_36_columns (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    (Corner.transferIotaC M (N + 1) r ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (transShoresC D period N)
          (ambShoresC D period N) (transCurrentsC D period N) (ambCurrentsC D period N) (transChartC M N)
          (ambChartC M N) ∧
      Corner.transferIotaVC M (N + 1) r ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (transShoresC D period N) (vShoresC D period N) (transCurrentsC D period N) (vCurrentsC D period N)
        (transChartC M N) (vLetterChartC M N)) ∧
    ((Corner.transferIotaC M (N + 1) r)ᴴ * Corner.transferIotaC M (N + 1) r =
        (Corner.transferScaleC (pair := pair) (q := q)) ^ 2 • 1 ∧
      (Corner.transferIotaVC M (N + 1) r)ᴴ * Corner.transferIotaVC M (N + 1) r =
        (Corner.transferScaleC (pair := pair) (q := q)) ^ 2 • Corner.transferProjC M (N + 1) r) ∧
    (Corner.transferRangeProjC M (N + 1) r ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (vShoresC D period N) (vShoresC D period N) (vCurrentsC D period N) (vCurrentsC D period N)
        (vLetterChartC M N) (vLetterChartC M N) ∧
      CommutesPass (Corner.transferAmbPassC M (N + 1)) (Corner.transferAmbPassC M (N + 1))
        (Corner.transferRangeProjC M (N + 1) r)) ∧
    (Corner.transferPassC M (N + 1) r =
        ((Corner.transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ • Corner.transferCompressC M (N + 1) r ∧
      CommutesPass (Corner.transferPassC M (N + 1) r) (Corner.transferAmbPassC M (N + 1))
        (Corner.transferIotaVC M (N + 1) r) ∧
      (Corner.transferPassC M (N + 1) r)ᴴ * Corner.transferPassC M (N + 1) r =
          (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Corner.transferProjC M (N + 1) r ∧
      Corner.transferPassC M (N + 1) r * (Corner.transferPassC M (N + 1) r)ᴴ =
          Corner.transferProjC M (N + 1) r ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) ∧
    (∀ d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left,
      ((shoreFineWires M d).wordR.tensor (((Corner.mirrorKindCharts M).listChart (listL (N + 1))).tensor
          ((legAWordColumn D period).tensor (legAWordColumn D period)))).Realisable
        ((((Corner.mirrorKindCharts M).listChart (listL (N + 1))).tensor
          ((legAWordColumn D period).tensor (legAWordColumn D period))).tensor (shoreFineWires M d).wordR)
        (Corner.transferPassC M (N + 1) r)) ∧
    Corner.transferPass_actions_statementC M (N + 1) r ∧
    Transparent (Corner.transferPassC M (N + 1) r) (Corner.transferProjC M (N + 1) r *ᵥ fun _ => 1) ∧
    Corner.transferPass_letters_statementC M (N + 1) r := by
  have hfin := transfer_finitePowerRaysC M xfer roots conj keep positive N r
  have hlaws := Corner.transferPass_lawsC M (N + 1) r hfin
  exact ⟨⟨transferIota_memC M xfer roots conj keep positive N r,
      transferIotaV_mem_letterColumn M xfer roots conj keep positive N r⟩,
    ⟨Corner.iota_isometryC M (N + 1) r, Corner.iotaV_isometryC M (N + 1) r⟩,
    ⟨transferRangeProj_mem_letterC M xfer roots conj keep positive N r,
      Corner.transfer_range_stepC M (N + 1) r hfin⟩,
    ⟨Corner.transferPass_eqC M (N + 1) r, Corner.iota_commutesPassC M (N + 1) r hfin, hlaws.1, hlaws.2⟩,
    fun d => transferPass_realisableColumn M xfer roots conj keep positive d N r,
    Corner.transferPass_actionsC M (N + 1) r hfin, Corner.transferSeed_transparentC M (N + 1) r,
    Corner.transferPass_lettersC M (N + 1) r hfin⟩

end Columns

end SymPlGH.Paper.Section15Steps
