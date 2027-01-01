module

public import SymPlGH.Paper.Section15StepsLiftsNatural

/-!
# Section 15.11, Lemma 15.43 (8b): the passage of a juxtaposition of objects of grade zero

For a juxtaposition `X'' = X ⊗ X'` of objects of grade zero (`IsJuxt`, by the unitary `j`), the passage of `X''`
through every padded string is that of `X` after that of `X'`, read through `j`:
`c_{X'', T⁺} = (1 ⊗ j^*) (c_{X, T⁺} ⊗ 1)(1 ⊗ c_{X', T⁺}) (j ⊗ 1)` (`GradeZeroRange.pass_juxt`).

* `passageBlock_ext_obj`, `passageBlock_conj_obj`: passages are determined by their blocks; the blocks of a passage
  conjugated by maps of the passing object.
* `cutBlock_append_cast`: the blocks of a string equal to a juxtaposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable {Tw W W₁ W₂ : Type} [Fintype Tw] [DecidableEq Tw] [Fintype W] [DecidableEq W] [Fintype W₁] [DecidableEq W₁]
  [Fintype W₂] [DecidableEq W₂]

theorem passageBlock_ext_obj {c c' : Matrix (Tw × W₁) (W₁ × Tw) ℂ} (h : ∀ a b, passageBlock c a b = passageBlock c' a b) :
    c = c' := by
  ext ⟨t, a⟩ ⟨b, t'⟩
  exact congrFun (congrFun (h a b) t) t'

/-- The blocks of a passage conjugated by maps of the passing object. -/
theorem passageBlock_conj_obj (A : Matrix W₁ W ℂ) (c : Matrix (Tw × W) (W × Tw) ℂ) (B : Matrix W W₁ ℂ) (a b : W₁) :
    passageBlock ((1 : Matrix Tw Tw ℂ) ⊗ₖ A * c * (B ⊗ₖ (1 : Matrix Tw Tw ℂ))) a b =
      ∑ a', ∑ b', (A a a' * B b' b) • passageBlock c a' b' := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_sum_equiv {α β A : Type} [Fintype α] [Fintype β] [AddCommMonoid A] (E : α ≃ β) (F : β → β → A) :
    ∑ a, ∑ b, F (E a) (E b) = ∑ p, ∑ q, F p q := by
  rw [← E.sum_comp (fun p => ∑ q, F p q)]
  exact Finset.sum_congr rfl fun a _ => E.sum_comp (F (E a))

theorem sum_perm_eight {A₁ A₂ B₁ B₂ X₁ X₂ Y₁ Y₂ R : Type} [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [AddCommMonoid R]
    (t : A₁ → A₂ → B₁ → B₂ → X₁ → X₂ → Y₁ → Y₂ → R) :
    ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, t a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ =
      ∑ y₁, ∑ y₂, ∑ x₁, ∑ x₂, ∑ a₂, ∑ b₂, ∑ a₁, ∑ b₁, t a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ := by
  let e : (A₁ × A₂ × B₁ × B₂ × X₁ × X₂ × Y₁ × Y₂) ≃ (Y₁ × Y₂ × X₁ × X₂ × A₂ × B₂ × A₁ × B₁) :=
    { toFun := fun v => (v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.1, v.2.2.2.1, v.1, v.2.2.1)
      invFun := fun w => (w.2.2.2.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.2.2, w.2.2.2.2.2.1, w.2.2.1, w.2.2.2.1, w.1, w.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, t a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ =
      ∑ v : A₁ × A₂ × B₁ × B₂ × X₁ × X₂ × Y₁ × Y₂, t v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1
        v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ y₁, ∑ y₂, ∑ x₁, ∑ x₂, ∑ a₂, ∑ b₂, ∑ a₁, ∑ b₁, t a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ =
      ∑ w : Y₁ × Y₂ × X₁ × X₂ × A₂ × B₂ × A₁ × B₁, t w.2.2.2.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.2.2 w.2.2.2.2.2.1
        w.2.2.1 w.2.2.2.1 w.1 w.2.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end Blocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section Cast

variable {Tw : Type} [Fintype Tw] [DecidableEq Tw] (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
  {Q : Matrix Tw Tw ℂ} (hc : ∀ b, PassageOnRange Q (c b)) (hQ : Qᴴ = Q ∧ Q * Q = Q)

include hc hQ in
/-- The blocks of a string equal to a juxtaposition of two strings. -/
theorem cutBlock_append_cast (L₁ L₂ : List FineLetter) : ∀ (L : List FineLetter) (h : L = L₁ ++ L₂)
    (a b : stringWire d L),
    cutBlock d c Q L a b =
      cutBlock d c Q L₁ (((Equiv.cast (congrArg (stringWire d) h)).trans (stringAppendEquiv d L₁ L₂)) a).1
          (((Equiv.cast (congrArg (stringWire d) h)).trans (stringAppendEquiv d L₁ L₂)) b).1 *
        cutBlock d c Q L₂ (((Equiv.cast (congrArg (stringWire d) h)).trans (stringAppendEquiv d L₁ L₂)) a).2
          (((Equiv.cast (congrArg (stringWire d) h)).trans (stringAppendEquiv d L₁ L₂)) b).2 := by
  intro L h
  subst h
  intro a b
  exact cutBlock_append c hc hQ L₁ L₂ a b

end Cast

variable {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The passage of a juxtaposition** (Lemma 15.43, (L2)): `c_{X'', T⁺} = (1 ⊗ j^*) (c_X ⊗ 1)(1 ⊗ c_{X'}) (j ⊗ 1)`. -/
theorem GradeZeroRange.pass_juxt {X X' X'' : GradeZeroRange M d sort pc FP} {j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ}
    (hj : IsJuxt X X' X'' j) (T : List Bool) :
    X''.pass T = (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ jᴴ *
      successiveCablePassage (X.pass T) (X'.pass T) *
      (j ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  obtain ⟨-, -, hw, hinc⟩ := hj
  have hQ := returning_proj_of_finePasses FP T
  have hc := paddedFinePass_onRange (FP := FP) T
  set E := (Equiv.cast (congrArg (stringWire d) hw)).trans (stringAppendEquiv d X.word X'.word) with hE
  have hi : ∀ a y, X''.incl a y =
      ∑ Y : X.Xo × X'.Xo, X.incl (E a).1 Y.1 * X'.incl (E a).2 Y.2 * j Y y := fun a y => by
    have e := congrFun (congrFun hinc (E a)) y
    simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply] at e
    exact e.symm
  refine passageBlock_ext_obj fun y'' x'' => ?_
  rw [passageBlock_conj_obj, GradeZeroRange.pass_block]
  set c := paddedFinePass M d sort pc FP T
  set Q := returning (shoreKindCharts M) sort pc (padded T)
  have hcb := cutBlock_append_cast c hc hQ X.word X'.word X''.word hw
  rw [← hE] at hcb
  unfold compressFamily
  set F : stringWire d X.word × stringWire d X'.word → stringWire d X.word × stringWire d X'.word →
      Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ := fun p q =>
    (star (∑ Y : X.Xo × X'.Xo, X.incl p.1 Y.1 * X'.incl p.2 Y.2 * j Y y'') *
      ∑ Y : X.Xo × X'.Xo, X.incl q.1 Y.1 * X'.incl q.2 Y.2 * j Y x'') •
      (cutBlock d c Q X.word p.1 q.1 * cutBlock d c Q X'.word p.2 q.2) with hF
  have hL : ∀ a b, (star (X''.incl a y'') * X''.incl b x'') • cutBlock d c Q X''.word a b = F (E a) (E b) :=
    fun a b => by rw [hi, hi, hcb]
  calc _ = ∑ a, ∑ b, F (E a) (E b) := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hL a b
    _ = ∑ p, ∑ q, F p q := sum_sum_equiv E F
    _ = _ := by
      simp only [hF, Fintype.sum_prod_type, passageBlock_successiveCablePassage, GradeZeroRange.pass_block,
        compressFamily, conjTranspose_apply, star_sum, star_mul', Finset.sum_smul, Finset.smul_sum, smul_smul,
        Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      rw [sum_perm_eight]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      congr 1
      ring

end SymPlGH.Paper.Section15Steps
