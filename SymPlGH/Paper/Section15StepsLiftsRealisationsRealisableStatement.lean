module

public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange

/-!
# Section 15.11, Lemma 15.46 ((10b) Realisations): the realisations are realisable, as printed

At a place, for the passages of Lemma 15.39 with their seeds and the passage of the host, there are readouts of the
strings, forming a family of readouts (realisations carrying the lifted unit, multiplicative under juxtaposition),
which are realisable, such that the realisation `ρ_W` of the lift of every string and the realisation `ρ_X` of the
lift of every object of grade zero are realisable: the passages of the lift, read through the realisation, are
realisable (`PassagesRealised`).

* `realisations_realisable_statement`: Lemma 15.46, the realisability clause, as printed.
* `realisations_realisable_of_lifts`: the statement, when every string has a lift at the place.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts) (N : ℕ)
  {d : FineCodeData M.X S.charts.right S.charts.left} {pc : CodeFamily.Tup (shoreFamily M) (listR (N + 1)) → ℂ}

/-- **Lemma 15.46 ((10b) Realisations), the realisations are realisable, as printed**: at the charts of the shores,
at a place, for the passages of Lemma 15.39 with their seeds and the passage of the host, there is a family of
readouts of the strings (`StringReadout`: realisations of the lifts of the strings carrying the lifted unit,
multiplicative under juxtaposition), the readouts realisable, such that the realisation of the lift of every string
and the realisation `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X` of the lift of every object of grade zero are realisable: the
passages of the lift, read through the realisation, are realisable. -/
def realisations_realisable_statement
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) (listR (N + 1)) (shoreFineWires M d) pc T) : Prop :=
  ∀ {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder},
    FineToLocal D period M.X hl hr →
    (∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n) →
    ∀ (conj : D.presentation.field.K →+* D.presentation.field.K),
    (∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) →
    0 < q → IsPlace M (listR (N + 1)) pc → FinePasses39 M d (listR (N + 1)) pc FPc →
    (letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d (listR (N + 1)) pc FPc) →
    ∃ (J : Readout M d (listR (N + 1))) (ν : List FineLetter → ℝ), StringReadout FPc J ν ∧ ReadoutRealisable M N J ∧
      (∀ (L : List FineLetter) (Yw : LiftedString (FP := fun T => FPc (padded T)) L),
        PassagesRealised Yw (wordLen L) (realOfString J Yw) (ν L)) ∧
      ∀ (X : GradeZeroRange M d (listR (N + 1)) pc (fun T => FPc (padded T))) (Y : Lifted X),
        PassagesRealised Y (wordLen X.word) (realOf J Y) (ν X.word)

/-- **Lemma 15.46, the realisations are realisable, when every string has a lift at the place**: the readouts
`placeReadout` with the scales `placeScale`. -/
theorem realisations_realisable_of_lifts
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) (listR (N + 1)) (shoreFineWires M d) pc T)
    (hex : ∀ L, Nonempty (LiftedString (M := M) (d := d) (sort := listR (N + 1)) (pc := pc)
      (FP := fun T => FPc (padded T)) L)) :
    realisations_realisable_statement M N FPc := by
  intro hl hr xfer roots conj keep positive hpc h39 hSH
  obtain ⟨hgram, hlam0⟩ := place_legCap_gram hpc
  have hlam : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  exact ⟨placeReadout M d (listR (N + 1)) pc FPc, placeScale pair,
    stringReadout_holds xfer roots conj keep positive hpc hSH hex
      (fun Y => capRow_realisation_nil xfer positive hpc hgram hlam Y),
    fun L => stringJ_realisable M xfer roots conj keep d (listR (N + 1)) positive hpc _ _ hlam hlamK L,
    fun L Yw => string_passagesRealised M xfer roots conj keep d (listR (N + 1)) positive hpc L Yw,
    fun X Y => range_passagesRealised M xfer roots conj keep d (listR (N + 1)) positive hpc X Y⟩

end SymPlGH.Paper.Section15Steps
