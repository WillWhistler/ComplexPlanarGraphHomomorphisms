module

public import SymPlGH.Paper.Section15StepsColumnsCorner
public import SymPlGH.Paper.Section15StepsCornerDual

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.34 (7c) on the other side: the two squares of the corner wire of the mirror leg

The fine classes of columns act on the corner wire `Y'` of the mirror leg by `ȷ'(e_ψ)`, the compression of the
diagonal projection of the class `ψ`, read in the conjugate coordinates of the mirror shore (`cornerJR`); the
self-passage of the fine classes of columns in those coordinates is the conjugate `σ' = R̄_R` of the self-passage of
the family (`fineSelfR`, the self-passage of the mirror S-host).

* `two_squaresR`: **Lemma 15.34 on the other side**, the two squares (15.squares) of `c' = cornerPassR` with `σ'`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The action `ȷ'(e_ψ)` of a fine class of columns on the corner wire of the mirror leg**, in the coordinates `T`
of `Y'`: the conjugate of the compression of the diagonal projection of the class by the left masked source. -/
abbrev cornerJR (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (ψ : pair.leftSupport) : Matrix pair.leftSupport pair.leftSupport ℂ :=
  (charts.left.fineSourceCorner ψ).map star

/-- **The self-passage `σ'` of the fine classes of columns** in the coordinates of the mirror shore: the conjugate of
the self-passage `R_R` of the family, the self-passage of the mirror S-host. -/
abbrev fineSelfR (M : pair.ShoreMatrices C finite charts) :
    Matrix (pair.leftSupport × pair.leftSupport) (pair.leftSupport × pair.leftSupport) ℂ :=
  (M.family.exchange true true).exchange.map star

theorem fineSelfR_eq : fineSelfR M = M.rightSide.r := rfl

/-- **Lemma 15.34 (7c) on the other side, the two squares.** The two actions `a(d ⊗ y) = ȷ'(d) y` and
`a'(y ⊗ d) = ȷ'(d) y` of the fine classes of columns on the corner wire `Y'` commute with the passages
(15.squares): `c' (1 ⊗ a) = (a ⊗ 1)(1 ⊗ c')(σ' ⊗ 1)` and `c' (1 ⊗ a') = (a' ⊗ 1)(1 ⊗ σ')(c' ⊗ 1)`, written in
entries (`c' = cornerPassR`, `σ' = fineSelfR`). -/
theorem two_squaresR :
    (∀ x z d l t : pair.leftSupport, ∑ s, cornerPassC M (x, z) (d, s) * cornerJR charts l s t =
      ∑ i, ∑ a, ∑ x', cornerJR charts i x x' * cornerPassC M (x', z) (a, t) * fineSelfR M (i, a) (d, l)) ∧
    (∀ x a d l t : pair.leftSupport, ∑ s, cornerPassC M (x, a) (d, s) * cornerJR charts l s t =
      ∑ i, ∑ z, ∑ x', cornerJR charts i x x' * fineSelfR M (i, a) (z, l) * cornerPassC M (x', z) (d, t)) := by
  obtain ⟨hR, hL⟩ := M.X.transpose.transposedSquares charts.left charts.leftForm
  have hJ : ∀ l s t, charts.left.fineSourceCorner l s t =
      familyTranspose charts.leftForm.referenceSourceEndInclusion (s, t) l := by
    intro l s t
    rw [charts.leftForm.fineSourceCorner_eq_transpose M.hadamard.transpose l]
    rfl
  have hσ : (M.family.exchange true true).exchange = restrictProbePassage charts.leftForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL))) :=
    M.family_RR
  refine ⟨fun x z d l t => ?_, fun x a d l t => ?_⟩
  · have h := congrArg star (hL x z d l t)
    simp only [star_sum, star_mul'] at h
    simp only [cornerPassC, OddSupportPair.ShoreMatrices.cornerPassR, cornerJR, fineSelfR, Matrix.map_apply, hJ, hσ]
    exact h
  · have h := congrArg star (hR x a d l t)
    simp only [star_sum, star_mul'] at h
    simp only [cornerPassC, OddSupportPair.ShoreMatrices.cornerPassR, cornerJR, fineSelfR, Matrix.map_apply, hJ, hσ]
    exact h

open SymPlGH.Paper.StepsDualYB (mate)

theorem mate_map_star {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    (c : Matrix (X × D) (D × X) ℂ) : mate (c.map star) = (mate c).map star := by
  ext ⟨x, z⟩ ⟨d, s⟩
  simp [mate, Matrix.conjTranspose_apply]

/-- **The mate `c̄'` of the corner passage of the mirror shore** is the conjugate of the charged fine crossing of the
transposed palette at the left field. -/
theorem mate_cornerPassC : mate (cornerPassC M) = (charts.leftForm.chargedFineCrossing M.fieldRefL).map star := by
  rw [cornerPassC, OddSupportPair.ShoreMatrices.cornerPassR, mate_map_star]
  congr 1
  ext ⟨x, z⟩ ⟨d, s⟩
  simp only [mate, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [charts.leftForm.chargedFineCrossing_star_entry,
    ← charts.leftForm.labelTranspose_chargedFineCrossing M.fieldRefL]
  rfl

/-- **The action of a fine class of columns on the dual corner wire of the mirror leg**: the conjugate of `ȷ'(e_ψ)`. -/
abbrev cornerJDualR (ψ : pair.leftSupport) : Matrix pair.leftSupport pair.leftSupport ℂ :=
  (cornerJR charts ψ).map star

/-- **Lemma 15.34 (7c) on the other side, the two squares on the dual corner wire**: the two actions of the fine
classes of columns on `Ȳ'` commute with the passages (15.squares), `c̄'` the mate of the corner passage. -/
theorem two_squaresR_dual :
    (∀ x z d l t : pair.leftSupport, ∑ s, mate (cornerPassC M) (x, z) (d, s) * cornerJDualR (charts := charts) l s t =
      ∑ i, ∑ a, ∑ x', cornerJDualR (charts := charts) i x x' * mate (cornerPassC M) (x', z) (a, t) *
        fineSelfR M (i, a) (d, l)) ∧
    (∀ x a d l t : pair.leftSupport, ∑ s, mate (cornerPassC M) (x, a) (d, s) * cornerJDualR (charts := charts) l s t =
      ∑ i, ∑ z, ∑ x', cornerJDualR (charts := charts) i x x' * fineSelfR M (i, a) (z, l) *
        mate (cornerPassC M) (x', z) (d, t)) := by
  have hσ : (M.family.exchange true true).exchange = restrictProbePassage charts.leftForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL))) :=
    M.family_RR
  have flat : ∀ t, star (M.fieldRefL t) * M.fieldRefL t = 1 := M.fieldRefL_unit
  have hleft := leftSquare_of_restrict_isometry (charts.leftForm.chargedFineCrossing_blocks M.fieldRefL flat)
    charts.leftForm.referenceSourceEndInclusion charts.leftForm.referenceSourceEndInclusion_isometry
    (M.X.transpose.restrict_unitary charts.left charts.leftForm).1
  have hright := M.X.transpose.rightSquare charts.left charts.leftForm
  simp only at hright
  have hJ : ∀ l s t, cornerJDualR (charts := charts) l s t =
      star (charts.leftForm.referenceSourceEndInclusion (s, t) l) := by
    intro l s t
    rw [cornerJDualR, Matrix.map_apply, cornerJR, Matrix.map_apply, star_star,
      charts.leftForm.fineSourceCorner_eq_transpose M.hadamard.transpose l, Matrix.of_apply, familyTranspose,
      charts.leftForm.referenceSourceEndInclusion_star]
    rfl
  refine ⟨fun x z d l t => ?_, fun x a d l t => ?_⟩
  · have h := congrArg star (hleft x z d l t)
    simp only [star_sum, star_mul'] at h
    simp only [mate_cornerPassC, hJ, fineSelfR, Matrix.map_apply, hσ]
    exact h
  · have h := congrArg star (hright x a d l t)
    simp only [star_sum, star_mul'] at h
    simp only [mate_cornerPassC, hJ, fineSelfR, Matrix.map_apply, hσ]
    exact h

/-- **The two actions of the fine classes of columns on the corner wire of the mirror leg commute with the
passages** (Lemma 15.34 on the other side). -/
theorem corner_actions_commutesPassR :
    CommutesPass (successiveCarrierPassage (fineSelfR M) (cornerPassC M)) (cornerPassC M)
        (actLeft (cornerJR charts)) ∧
      CommutesPass (successiveCarrierPassage (cornerPassC M) (fineSelfR M)) (cornerPassC M)
        (actRight (cornerJR charts)) :=
  squares_commutesPass _ _ _ (two_squaresR M).1 (two_squaresR M).2

/-- **The two actions of the fine classes of columns on the dual corner wire of the mirror leg commute with the
passages** (Lemma 15.34 on the other side). -/
theorem dual_actions_commutesPassR :
    CommutesPass (successiveCarrierPassage (fineSelfR M) (mate (cornerPassC M))) (mate (cornerPassC M))
        (actLeft (cornerJDualR (charts := charts))) ∧
      CommutesPass (successiveCarrierPassage (mate (cornerPassC M)) (fineSelfR M)) (mate (cornerPassC M))
        (actRight (cornerJDualR (charts := charts))) :=
  squares_commutesPass _ _ _ (two_squaresR_dual M).1 (two_squaresR_dual M).2

end Corner

end SymPlGH.Paper.Section15Steps
