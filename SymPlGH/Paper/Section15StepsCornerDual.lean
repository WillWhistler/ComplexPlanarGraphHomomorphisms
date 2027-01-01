module

public import SymPlGH.Paper.Section15StepsStringsCorner
public import SymPlGH.Evaluation.Odd.Structure.FineTransposedPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.34 (7c): the two squares on the dual corner wire, and the squares as commutations

The dual corner wire `Ȳ` is passed by the mate `c̄` of the passage `c` of the fine classes of rows through
`Y`, and the fine classes act on it by the conjugate matrices `ȷ(d)‾`. The mate of `c` is the charged fine
crossing at the field state itself, and `ȷ(e_φ)‾` is the fine end inclusion, so the two squares on `Ȳ` are
the squares of that crossing.

* `mate_cornerPass`: `c̄` is the charged fine crossing at the field state.
* `two_squares_dual`: the squares (15.squares) on `Ȳ`.
* `actLeft`, `actRight`: the two actions `a(d ⊗ y) = ȷ(d) y` and `a'(y ⊗ d) = ȷ(d) y` of a family of
  matrices, as maps; `squares_commutesPass`: the squares read as `c (1 ⊗ a) = (a ⊗ 1) c_{DY}` and
  `c (1 ⊗ a') = (a' ⊗ 1) c_{YD}`; `corner_actions_commutesPass` and `dual_actions_commutesPass`: the two
  actions on `Y` and on `Ȳ` commute with the passages.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Actions

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

/-- **The left action** `a(d ⊗ y) = J(d) y` of a family of matrices `J : D → End(X)`. -/
def actLeft (J : D → Matrix X X ℂ) : Matrix X (D × X) ℂ := Matrix.of fun x p => J p.1 x p.2

/-- **The right action** `a'(y ⊗ d) = J(d) y` of a family of matrices `J : D → End(X)`. -/
def actRight (J : D → Matrix X X ℂ) : Matrix X (X × D) ℂ := Matrix.of fun x p => J p.2 x p.1

/-- **The squares (15.squares) as commutations**: the first square in entries is
`c (1 ⊗ a) = (a ⊗ 1) c_{DX}`, with `c_{DX} = (1 ⊗ c)(σ ⊗ 1)` the passage through `D ⊗ X`; the second is
`c (1 ⊗ a') = (a' ⊗ 1) c_{XD}`. -/
theorem squares_commutesPass (c : Matrix (X × D) (D × X) ℂ) (σ : Matrix (D × D) (D × D) ℂ)
    (J : D → Matrix X X ℂ)
    (first : ∀ x z d l t, ∑ s, c (x, z) (d, s) * J l s t =
      ∑ i, ∑ a, ∑ x', J i x x' * c (x', z) (a, t) * σ (i, a) (d, l))
    (second : ∀ x a d l t, ∑ s, c (x, a) (d, s) * J l s t =
      ∑ i, ∑ z, ∑ x', J i x x' * σ (i, a) (z, l) * c (x', z) (d, t)) :
    CommutesPass (successiveCarrierPassage σ c) c (actLeft J) ∧
      CommutesPass (successiveCarrierPassage c σ) c (actRight J) := by
  constructor
  · unfold CommutesPass
    ext ⟨x, z⟩ ⟨d, ⟨l, t⟩⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, actLeft,
      Matrix.of_apply, successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one,
      mul_zero]
    refine Eq.trans (first x z d l t) ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x' _ => by ring
  · unfold CommutesPass
    ext ⟨x, a⟩ ⟨d, ⟨t, l⟩⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, actRight,
      Matrix.of_apply, successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one,
      mul_zero]
    refine Eq.trans (second x a d l t) ?_
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

end Actions

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

open SymPlGH.Paper.StepsDualYB (mate)

/-- **The mate `c̄` of the corner passage is the charged fine crossing at the field state.** -/
theorem mate_cornerPass : mate (cornerPass M) = charts.rightForm.chargedFineCrossing M.fieldRef := by
  ext ⟨x, z⟩ ⟨d, s⟩
  simp only [mate, Matrix.of_apply, Matrix.conjTranspose_apply, cornerPass]
  rw [charts.rightForm.chargedFineCrossing_star_entry,
    ← charts.rightForm.labelTranspose_chargedFineCrossing M.fieldRef]
  rfl

/-- **The action `ȷ(e_φ)‾` of a fine class of rows on the dual corner wire.** -/
abbrev cornerJDual (φ : pair.rightSupport) : Matrix pair.rightSupport pair.rightSupport ℂ :=
  (cornerJ charts φ).map star

include M in
theorem cornerJ_apply (l s t : pair.rightSupport) :
    cornerJ charts l s t = charts.rightForm.referenceSourceEndInclusion (t, s) l := by
  rw [cornerJ, charts.rightForm.fineSourceCorner_eq_transpose M.hadamard l]
  rfl

include M in
theorem cornerJDual_apply (l s t : pair.rightSupport) :
    cornerJDual (charts := charts) l s t = charts.rightForm.referenceSourceEndInclusion (s, t) l := by
  rw [cornerJDual, Matrix.map_apply, cornerJ_apply M, charts.rightForm.referenceSourceEndInclusion_star]

/-- **Lemma 15.34 (7c), the two squares on the dual corner wire**: the two actions of the fine classes of rows
on `Ȳ`, by `ȷ(d)‾`, commute with the passages (15.squares), `c̄` the mate of the corner passage. -/
theorem two_squares_dual :
    (∀ x z d l t : pair.rightSupport, ∑ s, mate (cornerPass M) (x, z) (d, s) * cornerJDual (charts := charts) l s t =
      ∑ i, ∑ a, ∑ x', cornerJDual (charts := charts) i x x' * mate (cornerPass M) (x', z) (a, t) *
        fineSelf M (i, a) (d, l)) ∧
    (∀ x a d l t : pair.rightSupport, ∑ s, mate (cornerPass M) (x, a) (d, s) * cornerJDual (charts := charts) l s t =
      ∑ i, ∑ z, ∑ x', cornerJDual (charts := charts) i x x' * fineSelf M (i, a) (z, l) *
        mate (cornerPass M) (x', z) (d, t)) := by
  have hσ : fineSelf M = restrictProbePassage charts.rightForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing M.fieldRef))) :=
    M.family_RL
  have flat : ∀ s, star (M.fieldRef s) * M.fieldRef s = 1 := M.fieldRef_unit
  have hleft := leftSquare_of_restrict_isometry (charts.rightForm.chargedFineCrossing_blocks M.fieldRef flat)
    charts.rightForm.referenceSourceEndInclusion charts.rightForm.referenceSourceEndInclusion_isometry
    (M.X.restrict_unitary charts.right charts.rightForm).1
  have hright := M.X.rightSquare charts.right charts.rightForm
  simp only at hright
  simp only [mate_cornerPass, cornerJDual_apply M, hσ]
  exact ⟨fun x z d l t => hleft x z d l t, fun x a d l t => hright x a d l t⟩

/-- **The two actions of the fine classes of rows on the corner wire commute with the passages** (Lemma 15.34):
`c (1 ⊗ a) = (a ⊗ 1) c_{DY}` and `c (1 ⊗ a') = (a' ⊗ 1) c_{YD}`. -/
theorem corner_actions_commutesPass :
    CommutesPass (successiveCarrierPassage (fineSelf M) (cornerPass M)) (cornerPass M) (actLeft (cornerJ charts)) ∧
      CommutesPass (successiveCarrierPassage (cornerPass M) (fineSelf M)) (cornerPass M) (actRight (cornerJ charts)) :=
  squares_commutesPass _ _ _ (two_squares_core M).1 (two_squares_core M).2

/-- **The two actions of the fine classes of rows on the dual corner wire commute with the passages**
(Lemma 15.34): `c̄ (1 ⊗ ā) = (ā ⊗ 1) c_{DȲ}` and `c̄ (1 ⊗ ā') = (ā' ⊗ 1) c_{ȲD}`. -/
theorem dual_actions_commutesPass :
    CommutesPass (successiveCarrierPassage (fineSelf M) (mate (cornerPass M))) (mate (cornerPass M))
        (actLeft (cornerJDual (charts := charts))) ∧
      CommutesPass (successiveCarrierPassage (mate (cornerPass M)) (fineSelf M)) (mate (cornerPass M))
        (actRight (cornerJDual (charts := charts))) :=
  squares_commutesPass _ _ _ (two_squares_dual M).1 (two_squares_dual M).2

end Corner

end SymPlGH.Paper.Section15Steps
