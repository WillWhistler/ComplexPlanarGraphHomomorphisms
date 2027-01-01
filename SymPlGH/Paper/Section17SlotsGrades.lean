module

public import SymPlGH.Paper.Section17SlotsProducts
public import SymPlGH.Paper.Section17GradingCut

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii): the grades of products

For grade factors `π_t` of the strand (`GradeFactorsA`) grading its product with the index law `mulIdx`
(`GradedMulR`):

* `prodAt_grades`, `prodAt_mem_gradePart`: the product of a part of grade `a` and a part of grade `c` lies in the part
  of grade `a c`;
* `lmulA_comm_gr`, `rmulA_comm_gr`: the left and the right multiplications by a state of the neutral grade commute
  with every grade factor;
* `gradePart_eq_sum_prodAt`: **Lemma 17.15(a) at face labels**: when the grade factors are a scaled coisometry for the
  product (`CoisometryFamily`) and the grade factor of `a` has the label support `σ`, every arrow of the part of grade
  `a c` between `l` and `l'` is a sum of products `ξ · ζ` of an arrow `ξ` of the part of grade `a` between `l` and
  `σ l` and an arrow `ζ` of the part of grade `c` between `σ l` and `l'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {Lab : Type} {Pl : PointedLabels d Lab}

/-- The product of two arrows with endomorphisms after them, as the product of the endomorphisms. -/
theorem prodAt_grades {l b e : Lab}
    (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
    (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj e)
    (g g' : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    prodAt R Pl (ξ ≫ (g ▷ Pl.obj b)) (ζ ≫ (g' ▷ Pl.obj e)) =
      ξ ≫ (R.w _ ◁ ζ) ≫ (α_ _ _ _).inv ≫ (((g ⊗ₘ g') ≫ mulReadA P words R) ▷ Pl.obj e) := by
  unfold prodAt
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, MonoidalCategory.tensorHom_def]
  rw [associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

variable {D : ℕ} {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (HF : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R gr mulIdx)

include hgm in
/-- **The product of parts of two grades lies in the part of the product grade.** -/
theorem prodAt_mem_gradePart {l b e : Lab} {a c : Fin D}
    {ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b}
    {ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj e}
    (hξ : ξ ∈ gradePart Pl (gr a) l b) (hζ : ζ ∈ gradePart Pl (gr c) b e) :
    prodAt R Pl ξ ζ ∈ gradePart Pl (gr (mulIdx a c)) l e := by
  rw [mem_gradePart] at *
  rw [← hξ, ← hζ, prodAt_grades]
  simp only [Category.assoc, ← comp_whiskerRight, hgm a c]

include HF hgm in
/-- A product of two grades followed by a different grade vanishes. -/
theorem gr_mul_gr_eq_zero (a c t : Fin D) (h : mulIdx a c ≠ t) :
    (gr a ⊗ₘ gr c) ≫ mulReadA P words R ≫ gr t = 0 := by
  rw [← Category.assoc, ← hgm a c]
  simp only [Category.assoc, HF.orth _ _ h, Limits.comp_zero]

variable {t₀ : Fin D}

include HF hgm in
/-- **The left multiplication by a state of the neutral grade commutes with every grade factor.** -/
theorem lmulA_comm_gr (hl : ∀ h, mulIdx t₀ h = h)
    (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (hz : z ≫ gr t₀ = z) (t : Fin D) :
    lmulA P words R z ≫ gr t = gr t ≫ lmulA P words R z := by
  have key : ∀ h l, gr h ≫ lmulA P words R z ≫ gr l =
      (λ_ _).inv ≫ (z ▷ _) ≫ (gr t₀ ⊗ₘ gr h) ≫ mulReadA P words R ≫ gr l := by
    intro h l
    unfold lmulA
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← comp_whiskerRight_assoc, hz, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  have zero : ∀ h l, h ≠ l → gr h ≫ lmulA P words R z ≫ gr l = 0 := fun h l hne => by
    rw [key, gr_mul_gr_eq_zero HF hgm _ _ _ (by rw [hl]; exact hne), Limits.comp_zero, Limits.comp_zero]
  calc lmulA P words R z ≫ gr t = ∑ h, gr h ≫ lmulA P words R z ≫ gr t := by
        rw [← Preadditive.sum_comp, HF.total, Category.id_comp]
    _ = gr t ≫ lmulA P words R z ≫ gr t :=
        Finset.sum_eq_single t (fun h _ hne => zero h t hne) (fun h => absurd (Finset.mem_univ t) h)
    _ = ∑ h, gr t ≫ lmulA P words R z ≫ gr h :=
        (Finset.sum_eq_single t (fun h _ hne => zero t h (Ne.symm hne)) (fun h => absurd (Finset.mem_univ t) h)).symm
    _ = gr t ≫ lmulA P words R z := by
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, HF.total, Category.comp_id]

include HF hgm in
/-- **The right multiplication by a state of the neutral grade commutes with every grade factor.** -/
theorem rmulA_comm_gr (hr : ∀ h, mulIdx h t₀ = h)
    (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (hz : z ≫ gr t₀ = z) (t : Fin D) :
    rmulA P words R z ≫ gr t = gr t ≫ rmulA P words R z := by
  have key : ∀ h l, gr h ≫ rmulA P words R z ≫ gr l =
      (ρ_ _).inv ≫ (_ ◁ z) ≫ (gr h ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr l := by
    intro h l
    unfold rmulA
    simp only [tensorHom_def', Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hz, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have zero : ∀ h l, h ≠ l → gr h ≫ rmulA P words R z ≫ gr l = 0 := fun h l hne => by
    rw [key, gr_mul_gr_eq_zero HF hgm _ _ _ (by rw [hr]; exact hne), Limits.comp_zero, Limits.comp_zero]
  calc rmulA P words R z ≫ gr t = ∑ h, gr h ≫ rmulA P words R z ≫ gr t := by
        rw [← Preadditive.sum_comp, HF.total, Category.id_comp]
    _ = gr t ≫ rmulA P words R z ≫ gr t :=
        Finset.sum_eq_single t (fun h _ hne => zero h t hne) (fun h => absurd (Finset.mem_univ t) h)
    _ = ∑ h, gr t ≫ rmulA P words R z ≫ gr h :=
        (Finset.sum_eq_single t (fun h _ hne => zero t h (Ne.symm hne)) (fun h => absurd (Finset.mem_univ t) h)).symm
    _ = gr t ≫ rmulA P words R z := by
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, HF.total, Category.comp_id]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The product along an equality of intermediate labels. -/
theorem prodAt_cast {l b b' e : Lab} (h : b = b') (ξ : Pl.obj l ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
    (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj e) :
    prodAt R Pl ξ ζ = prodAt R Pl (ξ
        ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ eqToHom (congrArg Pl.obj h)))
      (eqToHom (congrArg Pl.obj h.symm) ≫ ζ) := by
  subst h
  simp

include hgm in
/-- **Lemma 17.15(a) at face labels**: when the grade factors are a scaled coisometry for the product and the grade
factor of `a` has the label support `σ`, every arrow of the part of grade `a c` between `l` and `l'` is a sum of
products `ξ · ζ` of arrows of the part of grade `a` between `l` and `σ l` and of the part of grade `c` between `σ l`
and `l'`. -/
theorem gradePart_eq_sum_prodAt (HF : GradeFactorsA P words R gr) {k : ℂ} (hco : CoisometryFamily P words R gr k mulIdx)
    (a c : Fin D) {σ : Lab → Lab} (hσ : Pl.LabelSupport (gr a) σ) (l l' : Lab)
    {w : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l'}
        (hw : w ∈ gradePart Pl (gr (mulIdx a c)) l l') :
    ∃ (n : ℕ) (ξ : Fin n → (Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj
        (σ l))) (ζ : Fin n → (Pl.obj (σ l) ⟶ R.w (Word.letter
            (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l')),
      (∀ i, ξ i ∈ gradePart Pl (gr a) l (σ l)) ∧ (∀ i, ζ i ∈ gradePart Pl (gr c) (σ l) l') ∧
        w = ∑ i, prodAt R Pl (ξ i) (ζ i) := by
  classical
  obtain ⟨n, lb, v, -, hv⟩ := Pl.resolve (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l')
  set X := (gr a ⊗ₘ gr c) ≫ mulReadA P words R with hX
  set y := w ≫ (d.adjoint X ▷ Pl.obj l') ≫ (α_ _ _ _).hom with hy
  have hw' : w = k • (y ≫ (α_ _ _ _).inv ≫ (X ▷ Pl.obj l')) := by
    conv_lhs => rw [← (mem_gradePart Pl).mp hw, ← hco a c]
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, hy]
    simp only [hX, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  have hy' : y = ∑ i, (y ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ d.adjoint (v i)))
      ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ v i) := by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [← Preadditive.comp_sum, ← CategoryTheory.whiskerLeft_sum, hv, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have hterm : ∀ i, ((y ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ d.adjoint (v i)))
      ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ v i)) ≫ (α_ _ _ _).inv ≫ (X ▷ Pl.obj l') =
      prodAt R Pl ((y ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ d.adjoint (v i)))
          ≫ (gr a ▷ Pl.obj (lb i))) (v i ≫ (gr c ▷ Pl.obj l')) := by
    intro i
    rw [prodAt_grades]
    simp only [hX, Category.assoc]
  set ξ : Fin n → (Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj
      (σ l)) := fun i =>
    if h : lb i = σ l then k • (((y
        ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ d.adjoint (v i)))
            ≫ (gr a ▷ Pl.obj (lb i))) ≫
      (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ eqToHom (congrArg Pl.obj h))) else 0 with hξ
  set ζ : Fin n → (Pl.obj (σ l) ⟶ R.w (Word.letter
      (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l') := fun i =>
    if h : lb i = σ l then eqToHom (congrArg Pl.obj h.symm) ≫ v i ≫ (gr c ▷ Pl.obj l') else 0 with hζ
  refine ⟨n, ξ, ζ, fun i => ?_, fun i => ?_, ?_⟩
  · rw [mem_gradePart]
    simp only [hξ]
    split_ifs with h
    · rw [Linear.smul_comp]
      congr 1
      simp only [Category.assoc]
      rw [whisker_exchange, ← comp_whiskerRight_assoc, HF.idem]
    · rw [Limits.zero_comp]
  · rw [mem_gradePart]
    simp only [hζ]
    split_ifs with h
    · simp only [Category.assoc, ← comp_whiskerRight, HF.idem]
    · rw [Limits.zero_comp]
  · rw [hw', hy', Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i]
    simp only [hξ, hζ]
    split_ifs with h
    · rw [prodAt_smul_left, prodAt_cast h]
    · have h0 : (y ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ d.adjoint (v i)))
        ≫ (gr a ▷ Pl.obj (lb i)) = 0 := hσ l (lb i) _ h
      rw [h0]
      unfold prodAt
      simp

/-- **The part of a grade vanishes between labels outside its label support**: if the grade factor `π` joins `l`
only to `σ l`, the part of the grade between `l` and any `b ≠ σ l` is zero. In particular, for the grade zero with
the identity as label support, the coordinate space of a grade-zero wire between two different face labels is
zero. -/
theorem gradePart_eq_bot_of_support {π : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} {σ : Lab → Lab} (hσ : Pl.LabelSupport π σ)
    {l b : Lab} (hb : b ≠ σ l) : gradePart Pl π l b = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  rw [mem_gradePart] at hh
  rw [Submodule.mem_bot, ← hh]
  exact hσ l b h hb

end SymPlGH.Paper.Section17
