module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLamHFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The reading of `Λ ⊗ Λ` on the wire twin fixes the columns of the comparison code on the cut range

Lemma 15.17 (the projection `Λ` onto the crossed commutant), Lemma 15.17 (`J′ = (Λ ⊗ Λ) T₀`
lies in the range of `Λ ⊗ Λ`; the comparison code `J = (D ⊗ D) J′` with the end cuts), Lemma 15.17.

At the cell (`RNatCell`), for an end-cut map `Dm` and a number `n` of grades with the laws of the code on the cut range:

* `cutRange_comp_fix`: in any category, a map `j ≫ f ≫ i` conjugated by an isometry `i ≫ j = 𝟙` and fixed by `L` on
  the right gives a fixed map `j ≫ (i ≫ (D ≫ (j ≫ f ≫ i)) ≫ j) ≫ i`;
* `jCutCode_e_lam`: **the projection of the comparison code on the cut range is fixed by `Λ ⊗ Λ`**: the cut range is
  the end cuts before `J′`, compressed to `X_t ⊗ X_f`, and `J′` is fixed by `Λ ⊗ Λ`;
* `rhat_cellLamH_jCutEmb_apply`: **the reading of `ΛH ⊗ ΛH` fixes the columns of the comparison code on the cut
  range**;
* `oldCodes_legs_cutComp`: **the action of the comparison codes on the cut range at the old codes by the legs of an
  actual chart on the wire twin is that by the legs of the chart through `Λ`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

/-- **A conjugated map fixed on the right stays fixed after compressing a precomposite**: for an isometry
`i ≫ j = 𝟙` and `(j ≫ f ≫ i) ≫ L = j ≫ f ≫ i`, the map `j ≫ (i ≫ (D ≫ (j ≫ f ≫ i)) ≫ j) ≫ i` is fixed by `L`. -/
theorem cutRange_comp_fix {𝒞 : Type*} [Category 𝒞] {X Z : 𝒞} {i : Z ⟶ X} {j : X ⟶ Z}
    (hij : i ≫ j = 𝟙 Z) (f : Z ⟶ Z) (dd : X ⟶ X) {L : X ⟶ X} (hL : (j ≫ f ≫ i) ≫ L = j ≫ f ≫ i) :
    (j ≫ (i ≫ (dd ≫ (j ≫ f ≫ i)) ≫ j) ≫ i) ≫ L = j ≫ (i ≫ (dd ≫ (j ≫ f ≫ i)) ≫ j) ≫ i := by
  have h1 : ∀ {W : 𝒞} (g : Z ⟶ W), i ≫ j ≫ g = g := fun g => by
    rw [← Category.assoc, hij, Category.id_comp]
  simp only [Category.assoc] at hL ⊢
  simp only [h1]
  rw [hL]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.EActY Notation.LamPY Notation.LamY Notation.ExtCY_2 Notation.CoY Notation.JRgY Notation.JRgYY
  Notation.InclIso

set_option maxHeartbeats 1000000 in
/-- **The projection of the comparison code on the cut range is fixed by `Λ ⊗ Λ`** on the word of two host letters
(Lemma 15.17), for any end-cut map and number of grades with the laws of the code on the cut range: the cut range is
the end cuts before `J′` compressed to `X_t ⊗ X_f`, and `J′`, conjugated by the inclusion of `X_t ⊗ X_f`, is fixed by
`Λ ⊗ Λ` (`cJRange_lambda`, `cJRange_lambda_left` at a fine cut of the conjugate-mirror datum). -/
theorem jCutCode_e_lam (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutCode Dm n h).e ≫ ((LamPY) ⊗ₘ (LamPY)) = (Y.jCutCode Dm n h).e := by
  refine InducedCategory.hom_ext ?_
  obtain ⟨c⟩ := FineCut.nonempty Y.d.conjMirror
  have h1 := cJRange_lambda Y c
  have h2 := cJRange_lambda_left Y c
  have h3 := MonoidalCategory.tensorHom_def (LamY) (LamY)
  have h4 := (congrArg (fun t => (JRgY) ≫ t) h3).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ (((ExtCY).Q.obj ⊗ (ExtCY).P.obj) ◁ (LamY))) h1).trans h2))
  have h5 := cutRange_comp_fix (InclIso) (JRgYY) (Dm ⊗ₘ Dm) h4
  exact h5

/-- **The reading of `ΛH ⊗ ΛH` fixes the columns of the comparison code on the cut range**
(Lemma 15.17): entrywise, `Σ_x R(ΛH ⊗ ΛH)_(x' x) emb_(x h) = emb_(x' h)`. -/
theorem rhat_cellLamH_jCutEmb_apply (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (x' : openedIdx S (keptWord Y Y.jWord)) (k : (Y.jCutWordCode Dm n h hs).codeR.H) :
    ∑ x, rhat Y (Y.cellLamH ⊗ₘ Y.cellLamH) x' x * (Y.jCutWordCode Dm n h hs).embR x k =
      (Y.jCutWordCode Dm n h hs).embR x' k := by
  have hΛ : ((LamPY) ⊗ₘ (LamPY)).hom ∈ (EActY).actual :=
    Detectors.Alpha.actual_tensorHom (EActY) (cellLambdaW_actual_Y Y) (cellLambdaW_actual_Y Y)
  have h1 := rhat_mul_embR_of_fix (Y.jCutWordCode Dm n h hs) hΛ (jCutCode_e_lam Y Dm n h)
  have e := congrFun (congrFun h1 x') k
  rw [Matrix.mul_apply] at e
  have h2 := rhat_cellLamH_tensor Y
  refine (Finset.sum_congr rfl fun x _ => ?_).trans e
  exact congrArg (· * (Y.jCutWordCode Dm n h hs).embR x k) (congrFun (congrFun h2 x') x)

/-- The chart of the host letters through `Λ` is `ΛH` followed by the chart. -/
theorem jHostChartLam_eq_comp : Y.jHostChartLam = Y.cellLamH ≫ Y.jHostChartW := rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
