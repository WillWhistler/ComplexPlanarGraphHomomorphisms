module

public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsPlace
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange

/-!
# Section 15.11, Lemma 15.46 for the range of a projection on a string, at a place

At a place, for the passages `FPc` of Lemma 15.39 read on the padded strings (`FinePasses39`), the readouts of the
strings at the place (`placeReadout`, with the scales `placeScale`) give Lemma 15.46 for every object `X` of grade
zero, the range of `ι ι^*` on its string `W`: `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X = ρ_W ι^♮` is a realisation of the lift of
`X` with `ν_X = ν_W` (its range projection is realisable, the readout and `ι` being realisable in the chart of the
range), it carries the lift of `ι^* 𝟙` to `E U`, and to `U` when `𝟙` lies in `X`.

* `rangeProj_place_realisable`: `ν⁻¹ ρ_X ρ_X^*` is realisable.
* `realisation_range_holds`: Lemma 15.46 for ranges (`realisation_range_statement`) at the place readouts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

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
  (d : FineCodeData M.X S.charts.right S.charts.left)

local notation "LC" sort => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
/-- **The range projection of the realisation of a range is realisable**, at the place readouts:
`ν⁻¹ ρ_X ρ_X^* = ν⁻¹ (J_W (1 ⊗ ι ⊗ 1) A_X)(J_W (1 ⊗ ι ⊗ 1) A_X)^*`, the readout `J_W (1 ⊗ ι ⊗ 1)` being realisable
from the chart of the range. -/
theorem rangeProj_place_realisable (positive : 0 < q) {N : ℕ} (sort : Fin (N + 1) → Bool)
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (X : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y : Lifted X) :
    (shoreKindCharts M).Realisable sort (realPow (wordLen X.word)) (realPow (wordLen X.word))
      ((((placeScale pair X.word : ℝ) : ℂ)⁻¹) •
        (realOf (placeReadout M d sort pc FPc) Y * (realOf (placeReadout M d sort pc FPc) Y)ᴴ)) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨hν, hνK⟩ := placeScale_field M X.word
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  have hPr := GradeZeroRange.inclProj_realisable M xfer d sort X
  have hX := rangeChart_wire X.iso hPr
  have hι := rangeChart_incl X.iso hPr
  have hιa := rangeChart_incl_adjoint X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hJ := (hH.tensor (hι.tensor hM)).comp
    (stringJ_realisable M xfer roots conj keep d sort positive hpc (fun T => FPc (padded T)) _ hl0 hl0K X.word)
  have h0 : ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor
      (((shoreKindCharts M).listChart sort).tensor (Ls (padded [])))).Realisable
      ((((shoreKindCharts M).listChart sort).tensor (Ls (padded []))).tensor
        (rangeChart (stringWC M (d := d) X.word) X.incl X.iso)) (X.pass []) := by
    have hY := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive (padded []))
    have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded []))
    have r2 := hι.tensor hY
    have r3 := stringThrough_realisable M xfer conj keep d sort positive (fun T => FPc (padded T)) [] X.word
    have r4 := hY.tensor hιa
    exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold GradeZeroRange.pass; simp only [Matrix.mul_assoc])
  exact rangeProj_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive hX Y (wordLen X.word) _ hJ
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    h0 lam hlam hgram hP hQ _ hν hνK hlamK

include xfer roots conj keep in
/-- **Lemma 15.46, for an object that is the range of a projection on a string** (`realisation_range_statement`), at
the place readouts: at a place, for the passages of Lemma 15.39 (`FinePasses39`), every lift of an object `X` of grade
zero, with the lift `ι^♮` of its inclusion into a lift of its string, has the realisation `ρ_X = ρ_W ι^♮`, a
realisation with `ν_X = ν_W` that carries the lift of `ι^* 𝟙` to `E U`, and to a positive multiple of `U` when `𝟙`
lies in `X`. -/
theorem realisation_range_holds {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))} (Y : Lifted X)
    (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) X.word)
    (il : Matrix Yw.Λ.L Y.Λ.L ℂ) :
    realisation_range_statement FPc Y Yw il (placeReadout M d sort pc FPc) (placeScale pair) := by
  obtain ⟨⟨x, -⟩⟩ := M.nonemptyS
  have positive : 0 < q := Fin.pos x
  exact realisation_range_of FPc Y Yw il _ _
    (fun hpc _ => rangeProj_place_realisable M xfer roots conj keep d positive sort hpc X Y)
    (fun hpc => liftedString_ones_range hpc h39 Yw)
    (fun hpc => placeReadout_ones hpc positive X.word)

end SymPlGH.Paper.Section15Steps
