module

public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStrings

/-!
# Section 15.11, Lemma 15.46: the realisation of the lift of an object of grade zero is realisable

An object `X` of grade zero is the range of a realisable projection `ι ι^*` on its string `W` (the part of grade zero
`P_X`, or an anchored projection below it), so `X` is read in the chart of `W` followed by `ι`. In that chart the
inclusion `ι`, its adjoint and the passages of `X` through the padded strings are realisable, and so the passages of
the lift of `X`, read through its realisation `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X`, are realisable.

* `rangeChart`, `rangeChart_wire`, `rangeChart_incl`, `rangeChart_incl_adjoint`: the range of a realisable projection
  read on the boundary of the wire.
* `GradeZeroRange.inclProj_realisable`: the projection `ι ι^*` of an object of grade zero is realisable.
* `range_passagesRealised`: **the realisation of the lift of an object of grade zero is realisable**
  (`PassagesRealised`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {W Xo : Type} [Fintype W] [DecidableEq W]
  [Fintype Xo] [DecidableEq Xo]

/-- **The range of an isometry `ι` into a wire, read on the boundary of the wire**: the chart of the wire followed
by `ι`. -/
def rangeChart (Wc : WordChart R W) (ι : Matrix W Xo ℂ) (hι : ιᴴ * ι = 1) : WordChart R Xo where
  k := Wc.k
  side := Wc.side
  current := Wc.current
  chart := Wc.chart * ι
  iso := by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hι]

variable {Wc : WordChart R W} {ι : Matrix W Xo ℂ} (hι : ιᴴ * ι = 1)

/-- **The identity of the range of a realisable projection is realisable**, in its chart. -/
theorem rangeChart_wire (hP : Wc.Realisable Wc (ι * ιᴴ)) :
    (rangeChart Wc ι hι).Realisable (rangeChart Wc ι hι) 1 := by
  show (1 : Matrix Xo Xo ℂ) ∈ R.currentCodeMapBank Wc.side Wc.side Wc.current Wc.current (Wc.chart * ι) (Wc.chart * ι)
  exact bank_of_table R hP (by
    rw [Matrix.mul_one, conjTranspose_mul]
    simp only [Matrix.mul_assoc])

/-- **The inclusion of the range of a realisable projection is realisable.** -/
theorem rangeChart_incl (hP : Wc.Realisable Wc (ι * ιᴴ)) : (rangeChart Wc ι hι).Realisable Wc ι := by
  show ι ∈ R.currentCodeMapBank Wc.side Wc.side Wc.current Wc.current (Wc.chart * ι) Wc.chart
  exact bank_of_table R hP (by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc])

/-- **The adjoint of the inclusion of the range of a realisable projection is realisable.** -/
theorem rangeChart_incl_adjoint (hP : Wc.Realisable Wc (ι * ιᴴ)) : Wc.Realisable (rangeChart Wc ι hι) ιᴴ := by
  show ιᴴ ∈ R.currentCodeMapBank Wc.side Wc.side Wc.current Wc.current Wc.chart (Wc.chart * ι)
  exact bank_of_table R hP (by
    simp only [Matrix.mul_assoc])

end Generic

section Charged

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
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer in
/-- **The projection `ι ι^*` onto an object of grade zero is realisable** on its string: it is the part of grade
zero `P_X` (realisable in the fine palette) or a projection of (O2) (realisable by definition). -/
theorem GradeZeroRange.inclProj_realisable {pc : G → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d sort pc FP) :
    (stringWC M (d := d) X.word).Realisable (stringWC M (d := d) X.word) (X.incl * X.inclᴴ) := by
  rcases X.admitted with h | ⟨-, hA, -⟩
  · rw [h]
    exact fineToLocal_zero xfer X.part.actual
  · exact hA

include xfer roots conj keep in
/-- **Lemma 15.46: the realisation of the lift of an object of grade zero is realisable** (`PassagesRealised`): at a
place, for every object `X` of grade zero that is the range of a projection on its string `W` and every lift of
`X`, the passages of the lift read through `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X` are realisable, with `ν_X = ν_W`. -/
theorem range_passagesRealised (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (X : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y : Lifted X) :
    PassagesRealised Y (wordLen X.word) (realOf (placeReadout M d sort pc FPc) Y) (placeScale pair X.word) := by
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
  have hcX : ∀ T : List Bool, ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor
      ((LC).tensor (Ls (padded T)))).Realisable
      (((LC).tensor (Ls (padded T))).tensor (rangeChart (stringWC M (d := d) X.word) X.incl X.iso)) (X.pass T) := by
    intro T
    have hY := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive (padded T))
    have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
    have r2 := hι.tensor hY
    have r3 := stringThrough_realisable M xfer conj keep d sort positive (fun T => FPc (padded T)) T X.word
    have r4 := hY.tensor hιa
    exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold GradeZeroRange.pass; simp only [Matrix.mul_assoc])
  exact passagesRealised_of_readout M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive hX Y (wordLen X.word) _ hJ
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    hcX lam hlam hgram hP hQ _ hν hνK hlamK

end Charged

end SymPlGH.Paper.Section15Steps
