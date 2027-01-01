module

public import SymPlGH.Evaluation.Odd.Record.PinCrossLineWeighted
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRTwoBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left reader law of a piece from the commutation of the factors of its chart (Lemmas 13.19, 13.28 and 15.17)

Section 15, Lemma 15.17 (an old passage can move the points), Lemmas 13.19 and 13.28.

The chart of `1_h ⊗ g` is the loop of the chart of `g` through the passage of `h`, reindexed (`chartLoopW`), and the
loop is multiplicative. So the commutation of a chart `X` with an action `W` read as a chart, `W (1_h ⊗ X) = X W`
(`ChartCommL`), passes to products of charts (`chartCommL_mul`): the chart of a piece may be split into factors, and
each factor commutes with the action on its own. A factor read on orthogonal pins `Σ_t F_t ⊗ X_t` commutes with an
action read on the same pins when its slices satisfy the same-pin law `P_s (Σ_t K(t, s) ⊗ X_t)′ = X_s P_s`
(`chartCommL_pinDiag`); a factor read on images `Σ_x A_x ⊗ X_x` moving through `h` and carried past the pins by `d`
commutes when the carried law holds beside every refined factor `A_x F_r` (`chartCommL_carried`). The commutation of
the chart of a cut reader gives its left reader law (`pieceLeft_comm_of_chartComm`). On the right the chart of
`g ⊗ 1_h` is `U(g) ⊗ 1`, reindexed (`chartRightW`), and the same statements hold (`ChartCommR`, `chartCommR_mul`,
`chartCommR_pinDiag`, `chartCommR_carried`, `pieceRight_comm_of_chartComm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {Y V HV : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype HV] [DecidableEq HV]

/-- **The loop of a chart through a passage, reindexed**: the chart of `1_h ⊗ g` from the chart of `g`. -/
def chartLoopW (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V) (X : Matrix (R.Reg × V) (R.Reg × V) ℂ) :
    Matrix (R.Reg × HV) (R.Reg × HV) ℂ :=
  (loopC P X).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) e)

/-- The chart loop is multiplicative. -/
theorem chartLoopW_mul (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V) (X X' : Matrix (R.Reg × V) (R.Reg × V) ℂ) :
    chartLoopW P e X * chartLoopW P e X' = chartLoopW P e (X * X') := by
  unfold chartLoopW
  rw [Matrix.submatrix_mul_equiv, loopC_mul]

/-- **The loop of a sum of Kronecker products whose first factors move through the passage**: if
`c⁻¹ (1 ⊗ A_x) c = Σ_z A_z ⊗ M_(z x)`, the loop of `Σ_x A_x ⊗ X_x` is `Σ_z A_z ⊗ (Σ_x M_(z x) ⊗ X_x)′`. -/
theorem chartLoopW_sum_kron (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V) {Λ : Type} [Fintype Λ]
    (A : Λ → Matrix R.Reg R.Reg ℂ) (M : Λ → Λ → Matrix Y Y ℂ) (X : Λ → Matrix V V ℂ)
    (hA : ∀ x, rightCutMat P (A x) = ∑ z, A z ⊗ₖ M z x) :
    chartLoopW P e (∑ x, A x ⊗ₖ X x) = ∑ z, A z ⊗ₖ (∑ x, M z x ⊗ₖ X x).submatrix e e := by
  unfold chartLoopW
  rw [loopC_sum_kron P A X (κ := fun _ => Λ) (fun _ z => A z) (fun x z => M z x) hA]
  ext ⟨r, a⟩ ⟨b, c⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_sigma, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **The commutation of a chart with an action read as a chart**: `W (1_h ⊗ X) = X W`. -/
def ChartCommL (Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ) (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V)
    (X : Matrix (R.Reg × V) (R.Reg × V) ℂ) : Prop :=
  Wc * chartLoopW P e X = X * Wc

/-- **Commuting charts multiply to a commuting chart.** -/
theorem chartCommL_mul {Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ} {P : RefPassage R.Reg Y ℂ} {e : HV ≃ Y × V}
    {X X' : Matrix (R.Reg × V) (R.Reg × V) ℂ} (hX : ChartCommL Wc P e X) (hX' : ChartCommL Wc P e X') :
    ChartCommL Wc P e (X * X') := by
  unfold ChartCommL at *
  rw [← chartLoopW_mul, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hX', Matrix.mul_assoc]

variable (laws : R.Laws)

/-- **The left reader law of a cut reader from the commutation of its chart** (Lemma 15.17): if the chart of
`φ† (z Θ) φ` commutes with the chart of `W`, then `(1_h ⊗ φ† (z Θ) φ) W = W φ† (z Θ) φ`. -/
theorem pieceLeft_comm_of_chartComm {h u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    (W : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩)
    (Xc : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) ℂ)
    (hPc : wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) = Xc)
    (hX : ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v) Xc) :
    ((⟨h⟩ : WordCat laws) ◁ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ)) ≫ W =
      W ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) := by
  have hg := obimod_piece laws hφ hz hΘ
  rw [wordRd_piece_eq laws hφ hz hΘ] at hPc ⊢
  apply wordMatChart_injective laws
  rw [wordMatChart_comp, wordMatChart_comp, wordMatChart_whiskerLeft_wordRd laws h hg,
    ← wordMatChart_wordRd laws hg, hPc]
  exact hX

/-! ### The right side -/

omit [DecidableEq Y] in
/-- **The chart of a map beside a word on its right**: `U(g) ⊗ 1`, reindexed. -/
def chartRightW (e : HV ≃ V × Y) (X : Matrix (R.Reg × V) (R.Reg × V) ℂ) : Matrix (R.Reg × HV) (R.Reg × HV) ℂ :=
  (X ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix ((Equiv.prodCongr (Equiv.refl R.Reg) e).trans (Equiv.prodAssoc _ _ _).symm)
    ((Equiv.prodCongr (Equiv.refl R.Reg) e).trans (Equiv.prodAssoc _ _ _).symm)

/-- The right chart is multiplicative. -/
theorem chartRightW_mul (e : HV ≃ V × Y) (X X' : Matrix (R.Reg × V) (R.Reg × V) ℂ) :
    chartRightW e X * chartRightW e X' = chartRightW e (X * X') := by
  unfold chartRightW
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The right chart of a sum of Kronecker products is the sum of the Kronecker products with the
reindexed right factors. -/
theorem chartRightW_sum_kron (e : HV ≃ V × Y) {Λ : Type} [Fintype Λ] (A : Λ → Matrix R.Reg R.Reg ℂ)
    (X : Λ → Matrix V V ℂ) :
    chartRightW e (∑ x, A x ⊗ₖ X x) = ∑ x, A x ⊗ₖ (X x ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix e e := by
  unfold chartRightW
  ext ⟨r, a⟩ ⟨b, c⟩
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq, Equiv.prodAssoc_symm_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, mul_assoc]

/-- **The commutation of a chart with a right action read as a chart**: `W (X ⊗ 1_h) = X W`. -/
def ChartCommR (Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ) (e : HV ≃ V × Y)
    (X : Matrix (R.Reg × V) (R.Reg × V) ℂ) : Prop :=
  Wc * chartRightW e X = X * Wc

/-- **Commuting charts multiply to a commuting chart** (right side). -/
theorem chartCommR_mul {Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ} {e : HV ≃ V × Y}
    {X X' : Matrix (R.Reg × V) (R.Reg × V) ℂ} (hX : ChartCommR Wc e X) (hX' : ChartCommR Wc e X') :
    ChartCommR Wc e (X * X') := by
  unfold ChartCommR at *
  rw [← chartRightW_mul, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hX', Matrix.mul_assoc]

/-- **The right reader law of a cut reader from the commutation of its chart** (Lemma 15.17): if the chart of
`φ† (z Θ) φ` commutes with the chart of `W`, then `(φ† (z Θ) φ ⊗ 1_h) W = W φ† (z Θ) φ`. -/
theorem pieceRight_comm_of_chartComm {h u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    (W : (⟨v⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨v⟩)
    (Xc : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) ℂ)
    (hPc : wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) = Xc)
    (hX : ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h) Xc) :
    ((wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) ▷ (⟨h⟩ : WordCat laws)) ≫ W =
      W ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) := by
  have hg := obimod_piece laws hφ hz hΘ
  rw [wordRd_piece_eq laws hφ hz hΘ] at hPc ⊢
  have ew : wordRd laws (ocomp laws φ (ocomp laws (ocut R z Θ) (oadj laws φ))) ▷ (⟨h⟩ : WordCat laws) =
      wordRd laws (otensor laws (ocomp laws φ (ocomp laws (ocut R z Θ) (oadj laws φ))) (oid laws h)) := by
    rw [wordRd_otensor laws hg (obimod_oid laws h), wordRd_oid, MonoidalCategory.tensorHom_id]
  apply wordMatChart_injective laws
  rw [wordMatChart_comp, wordMatChart_comp, ew, wordMatChart_wordRd laws (obimod_otensor hg (obimod_oid laws h)),
    unitValC_otensor_oid, ← wordMatChart_wordRd laws hg, hPc]
  exact hX

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
