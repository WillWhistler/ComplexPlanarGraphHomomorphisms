module

public import SymPlGH.Paper.Section17SlotsCoords
public import SymPlGH.Paper.Section17CutSlots

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii) at two face labels

Let a reading of the palette with field lines on states carry grade factors `π_t` of the strand (`GradeFactorsA`)
grading its product (`GradedMulR`) with a neutral index `t₀`, forming a scaled coisometry for the product (Lemma
17.15(a), `CoisometryFamily`), each `π_t` with a label support `σ_t`; orthonormal points of the neutral grade
(`pointsProj u = π_{t₀}`) and matrix units `f_{ipr}` of the neutral algebra in their span with nonzero blocks and at
least as many units as points. For a grade `γ` with inverse `γ'`, a face label `l` and `b = σ_γ l` with
`σ_{γ'} b = l`, let `P` be the part of grade `γ` between `l` and `b` and `P'` the part of grade `γ'` between `b` and
`l` (`gradePart`).

* `colourSlots`: the left and right actions of the matrix units on `P` and `P'` (`gradeUnitsL`, `gradeUnitsR`) and
  the products `μ : P ⊗ P' → A_0^l`, `ν : P' ⊗ P → A_0^b` in the coordinates of part (i) at the two labels
  (`neutralCoords`) satisfy all the laws of `InvertibleSlots`;
* `colourWire_exists_perm`: **so a colour wire has no multiplicity slot**: there is a bijection `σ` of the blocks with
  `dim Q_{jj'} = [σ j = j']` for the multiplicity spaces of `P`;
* `colourWire_slotEquiv`: and `P` is the sum of row slot ⊗ multiplicity slot ⊗ column slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Matrix Module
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
  {Lab : Type} (Pl : PointedLabels d Lab) [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {D : ℕ} {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (HF : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h)
  {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) (hu : pointsProj d u = gr t₀)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x) (hf : StateMatrixUnits P words R f)
  (hne : ∀ i, ∑ p, f i p p ≠ 0) (hdim : k ≤ Fintype.card Blk * (B * B))

include horth hu hfu in
/-- The matrix units lie in the neutral grade. -/
theorem units_comp_neutral (i : Blk) (p r : Fin B) : f i p r ≫ gr t₀ = f i p r := by
  obtain ⟨x, hx⟩ := hfu i p r
  rw [hx, coordPt_comp_pi horth hu]

include HF hgm hl horth hu hfu in
theorem units_lmul_comm (t : Fin D) (i : Blk) (p r : Fin B) :
    lmulA P words R (f i p r) ≫ gr t = gr t ≫ lmulA P words R (f i p r) :=
  lmulA_comm_gr HF hgm hl (f i p r) (units_comp_neutral horth hu hfu i p r) t

include HF hgm hr horth hu hfu in
theorem units_rmul_comm (t : Fin D) (i : Blk) (p r : Fin B) :
    rmulA P words R (f i p r) ≫ gr t = gr t ≫ rmulA P words R (f i p r) :=
  rmulA_comm_gr HF hgm hr (f i p r) (units_comp_neutral horth hu hfu i p r) t

variable (γ γ' : Fin D) (hγ : mulIdx γ γ' = t₀) (hγ' : mulIdx γ' γ = t₀)

include hgm hγ in
/-- The product of the two parts lies in `A_0^l`. -/
theorem prodAt_mem_neutral_left {l b : Lab} (ξ : gradePart Pl (gr γ) l b) (ζ : gradePart Pl (gr γ') b l) :
    prodAt R Pl (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
        (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) ∈ neutralAt Pl
            (gr t₀) l := by
  have h := prodAt_mem_gradePart hgm ξ.2 ζ.2
  rw [hγ] at h
  exact h

include hgm hγ' in
/-- The product of the two parts in the other order lies in `A_0^b`. -/
theorem prodAt_mem_neutral_right {l b : Lab} (ζ : gradePart Pl (gr γ') b l) (ξ : gradePart Pl (gr γ) l b) :
    prodAt R Pl (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
        (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) ∈ neutralAt Pl
            (gr t₀) b := by
  have h := prodAt_mem_gradePart hgm ζ.2 ξ.2
  rw [hγ'] at h
  exact h

include horth hu hfu hf hne hdim hgm hγ in
/-- **The product `μ : P ⊗ P' → A_0^l`** in the matrix coordinates of `A_0^l`. -/
def colourMu (l b : Lab) :
    gradePart Pl (gr γ) l b →ₗ[ℂ] gradePart Pl (gr γ') b l →ₗ[ℂ] Matrix (Blk × Fin B) (Blk × Fin B) ℂ :=
  LinearMap.mk₂ ℂ (fun ξ ζ => neutralCoords horth hu hfu hf hne hdim l
      ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ⟩)
    (fun ξ ξ' ζ => by
      rw [← map_add]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_mk, prodAt_add_left]))
    (fun c ξ ζ => by
      rw [← map_smul]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_smul, Submodule.coe_mk, prodAt_smul_left]))
    (fun ξ ζ ζ' => by
      rw [← map_add]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_mk, prodAt_add_right]))
    (fun c ξ ζ => by
      rw [← map_smul]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_smul, Submodule.coe_mk, prodAt_smul_right]))

include horth hu hfu hf hne hdim hgm hγ' in
/-- **The product `ν : P' ⊗ P → A_0^b`** in the matrix coordinates of `A_0^b`. -/
def colourNu (l b : Lab) :
    gradePart Pl (gr γ') b l →ₗ[ℂ] gradePart Pl (gr γ) l b →ₗ[ℂ] Matrix (Blk × Fin B) (Blk × Fin B) ℂ :=
  LinearMap.mk₂ ℂ (fun ζ ξ => neutralCoords horth hu hfu hf hne hdim b
      ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ⟩)
    (fun ζ ζ' ξ => by
      rw [← map_add]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_mk, prodAt_add_left]))
    (fun c ζ ξ => by
      rw [← map_smul]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_smul, Submodule.coe_mk, prodAt_smul_left]))
    (fun ζ ξ ξ' => by
      rw [← map_add]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_mk, prodAt_add_right]))
    (fun c ζ ξ => by
      rw [← map_smul]
      congr 1
      exact Subtype.ext (by simp only [Submodule.coe_smul, Submodule.coe_mk, prodAt_smul_right]))

variable (l b : Lab)

include HF hl hr in
theorem colourMu_L (a c : Blk × Fin B) (hac : a.1 = c.1) (ξ : gradePart Pl (gr γ) l b)
    (ζ : gradePart Pl (gr γ') b l) :
    colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ((gradeUnitsL Pl f hf
        (units_lmul_comm HF hgm hl horth hu hfu γ) l b).E a c ξ) ζ
            = single a c 1 * colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ξ ζ := by
  change neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ _ ζ⟩ =
    single a c 1 * neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ⟩
  have e : (⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ((gradeUnitsL Pl f hf
      (units_lmul_comm HF hgm hl horth hu hfu γ) l b).E a c ξ) ζ⟩ : neutralAt Pl (gr t₀) l) =
      gradeAct Pl (lmulA P words R (f a.1 a.2 c.2)) (units_lmul_comm HF hgm hl horth hu hfu t₀ _ _ _) l l
        ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ⟩ := by
    apply Subtype.ext
    change prodAt R Pl ((ξ : Pl.obj l ⟶ R.w (Word.letter
        (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
            ≫ (unitLz f a c ▷ Pl.obj b)) (ζ : Pl.obj b ⟶ R.w (Word.letter
                (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) =
      prodAt R Pl (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
          (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) ≫ _
    unfold unitLz
    rw [if_pos hac, prodAt_lmul]
  rw [e]
  exact neutralCoords_lmul horth hu hfu hf hne hdim l a c hac _ _

include HF hl hr in
theorem colourMu_R (a c : Blk × Fin B) (hac : a.1 = c.1) (ξ : gradePart Pl (gr γ) l b)
    (ζ : gradePart Pl (gr γ') b l) :
    colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ξ ((gradeUnitsR Pl f hf
        (units_rmul_comm HF hgm hr horth hu hfu γ') b l).E a c ζ)
            = colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ξ ζ * single c a 1 := by
  change neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ _⟩ =
    neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ⟩ * single c a 1
  have e : (⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ((gradeUnitsR Pl f hf
      (units_rmul_comm HF hgm hr horth hu hfu γ') b l).E a c ζ)⟩ : neutralAt Pl (gr t₀) l) =
      gradeAct Pl (rmulA P words R (f a.1 c.2 a.2)) (units_rmul_comm HF hgm hr horth hu hfu t₀ _ _ _) l l
        ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ⟩ := by
    apply Subtype.ext
    change prodAt R Pl (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
        ((ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
            ≫ (unitRz f a c ▷ Pl.obj l)) =
      prodAt R Pl (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
          (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) ≫ _
    unfold unitRz
    rw [if_pos hac, prodAt_rmul]
  rw [e]
  exact neutralCoords_rmul horth hu hfu hf hne hdim l a c hac _ _

include HF hl hr in
theorem colourNu_L (a c : Blk × Fin B) (hac : a.1 = c.1) (ζ : gradePart Pl (gr γ') b l)
    (ξ : gradePart Pl (gr γ) l b) :
    colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ((gradeUnitsL Pl f hf
        (units_lmul_comm HF hgm hl horth hu hfu γ') b l).E a c ζ) ξ
            = single a c 1 * colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ζ ξ := by
  change neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' _ ξ⟩ =
    single a c 1 * neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ⟩
  have e : (⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ((gradeUnitsL Pl f hf
      (units_lmul_comm HF hgm hl horth hu hfu γ') b l).E a c ζ) ξ⟩ : neutralAt Pl (gr t₀) b) =
      gradeAct Pl (lmulA P words R (f a.1 a.2 c.2)) (units_lmul_comm HF hgm hl horth hu hfu t₀ _ _ _) b b
        ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ⟩ := by
    apply Subtype.ext
    change prodAt R Pl ((ζ : Pl.obj b ⟶ R.w (Word.letter
        (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
            ≫ (unitLz f a c ▷ Pl.obj l)) (ξ : Pl.obj l ⟶ R.w (Word.letter
                (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) =
      prodAt R Pl (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
          (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) ≫ _
    unfold unitLz
    rw [if_pos hac, prodAt_lmul]
  rw [e]
  exact neutralCoords_lmul horth hu hfu hf hne hdim b a c hac _ _

include HF hl hr in
theorem colourNu_R (a c : Blk × Fin B) (hac : a.1 = c.1) (ζ : gradePart Pl (gr γ') b l)
    (ξ : gradePart Pl (gr γ) l b) :
    colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ζ ((gradeUnitsR Pl f hf
        (units_rmul_comm HF hgm hr horth hu hfu γ) l b).E a c ξ)
            = colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ζ ξ * single c a 1 := by
  change neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ _⟩ =
    neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ⟩ * single c a 1
  have e : (⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ((gradeUnitsR Pl f hf
      (units_rmul_comm HF hgm hr horth hu hfu γ) l b).E a c ξ)⟩ : neutralAt Pl (gr t₀) b) =
      gradeAct Pl (rmulA P words R (f a.1 c.2 a.2)) (units_rmul_comm HF hgm hr horth hu hfu t₀ _ _ _) b b
        ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ⟩ := by
    apply Subtype.ext
    change prodAt R Pl (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
        ((ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
            ≫ (unitRz f a c ▷ Pl.obj b)) =
      prodAt R Pl (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
          (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) ≫ _
    unfold unitRz
    rw [if_pos hac, prodAt_rmul]
  rw [e]
  exact neutralCoords_rmul horth hu hfu hf hne hdim b a c hac _ _

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] [NeZero B] in
/-- **A right multiplication on the first factor is the left multiplication on the second**, for the units. -/
theorem prodAt_unitRz_unitLz {l₁ l₂ l₃ : Lab} (a c : Blk × Fin B) (x : Pl.obj l₁ ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l₂)
    (y : Pl.obj l₂ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l₃) :
    prodAt R Pl (x ≫ (unitRz f a c ▷ Pl.obj l₂)) y = prodAt R Pl x (y ≫ (unitLz f c a ▷ Pl.obj l₃)) := by
  unfold unitRz unitLz
  by_cases h : a.1 = c.1
  · rw [if_pos h, if_pos h.symm, h, prodAt_balance]
  · rw [if_neg h, if_neg (Ne.symm h)]
    unfold prodAt
    simp

theorem colourMu_bal (a c : Blk × Fin B) (ξ : gradePart Pl (gr γ) l b) (ζ : gradePart Pl (gr γ') b l) :
    colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ((gradeUnitsR Pl f hf
        (units_rmul_comm HF hgm hr horth hu hfu γ) l b).E a c ξ) ζ
            = colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ξ ((gradeUnitsL Pl f hf
                (units_lmul_comm HF hgm hl horth hu hfu γ') b l).E c a ζ) := by
  change neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ _ ζ⟩ =
    neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ _⟩
  congr 1
  exact Subtype.ext (prodAt_unitRz_unitLz Pl a c _ _)

theorem colourNu_bal (a c : Blk × Fin B) (ζ : gradePart Pl (gr γ') b l) (ξ : gradePart Pl (gr γ) l b) :
    colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ((gradeUnitsR Pl f hf
        (units_rmul_comm HF hgm hr horth hu hfu γ') b l).E a c ζ) ξ
            = colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ζ ((gradeUnitsL Pl f hf
                (units_lmul_comm HF hgm hl horth hu hfu γ) l b).E c a ξ) := by
  change neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' _ ξ⟩ =
    neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ _⟩
  congr 1
  exact Subtype.ext (prodAt_unitRz_unitLz Pl a c _ _)

omit [NeZero B] in
theorem neutralCoords_blk (l' : Lab) (w : neutralAt Pl (gr t₀) l') (a c : Blk × Fin B) (h : a.1 ≠ c.1) :
    neutralCoords horth hu hfu hf hne hdim l' w a c = 0 := by
  change (if a.1 = c.1 then _ else 0) = 0
  rw [if_neg h]

include HF hgm in
/-- Lemma 17.15(a) at face labels, with the intermediate label named. -/
theorem gradePart_sum_at {k' : ℂ} (hco : CoisometryFamily P words R gr k' mulIdx) (a c : Fin D)
    {σ : Lab → Lab} (hσ : Pl.LabelSupport (gr a) σ) (l₁ l₂ l₃ : Lab) (h₂ : σ l₁ = l₂)
    {w : Pl.obj l₁ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l₃}
        (hw : w ∈ gradePart Pl (gr (mulIdx a c)) l₁ l₃) :
    ∃ (n : ℕ) (ξ : Fin n → gradePart Pl (gr a) l₁ l₂) (ζ : Fin n → gradePart Pl (gr c) l₂ l₃),
      w = ∑ i, prodAt R Pl (ξ i : Pl.obj l₁ ⟶ R.w (Word.letter
          (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l₂) (ζ i : Pl.obj l₂ ⟶ R.w (Word.letter
              (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l₃) := by
  subst h₂
  obtain ⟨n, ξ, ζ, hξ, hζ, hs⟩ := gradePart_eq_sum_prodAt hgm HF hco a c hσ l₁ l₃ hw
  exact ⟨n, fun i => ⟨ξ i, hξ i⟩, fun i => ⟨ζ i, hζ i⟩, hs⟩

variable {k' : ℂ} (hco : CoisometryFamily P words R gr k' mulIdx) {σ : Fin D → Lab → Lab}
  (hσ : ∀ t, Pl.LabelSupport (gr t) (σ t))

omit [NeZero B] in
/-- The coordinates of a sum of arrows of `A_0^l`. -/
theorem neutralCoords_sum (l' : Lab) {n : ℕ} (x : Fin n → (Pl.obj l' ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l'))
    (hx : ∀ i, x i ∈ neutralAt Pl (gr t₀) l') (hs : ∑ i, x i ∈ neutralAt Pl (gr t₀) l') :
    neutralCoords horth hu hfu hf hne hdim l' ⟨∑ i, x i, hs⟩ =
      ∑ i, neutralCoords horth hu hfu hf hne hdim l' ⟨x i, hx i⟩ := by
  rw [← map_sum]
  congr 1
  exact Subtype.ext (by rw [Submodule.coe_sum])

include HF hl hr hco hσ in
theorem colourMu_surj (hb₁ : σ γ l = b) (j : Blk) :
    ∃ (m : ℕ) (ξ : Fin m → gradePart Pl (gr γ) l b) (ζ : Fin m → gradePart Pl (gr γ') b l),
      ∑ i, colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b (ξ i) (ζ i) = single (blkBase j) (blkBase j) 1 := by
  set e := neutralBasis Pl horth hu hfu hf hne hdim l (j, 0, 0)
  have he : (e : Pl.obj l ⟶ R.w (Word.letter
      (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) ∈ gradePart Pl (gr (mulIdx γ γ')) l l := by
    rw [hγ]
    exact e.2
  obtain ⟨n, ξ, ζ, hs⟩ := gradePart_sum_at Pl HF hgm hco γ γ' (hσ γ) l b l hb₁ he
  refine ⟨n, ξ, ζ, ?_⟩
  change ∑ i, neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ (ξ i) (ζ i)⟩ = _
  rw [← neutralCoords_sum Pl horth hu hfu hf hne hdim l _ _ (hs ▸ e.2)]
  have : (⟨_, hs ▸ e.2⟩ : neutralAt Pl (gr t₀) l) = e := Subtype.ext hs.symm
  rw [this, neutralCoords_basis]
  rfl

include HF hl hr hco hσ in
theorem colourNu_surj (hb₂ : σ γ' b = l) (j : Blk) :
    ∃ (m : ℕ) (ζ : Fin m → gradePart Pl (gr γ') b l) (ξ : Fin m → gradePart Pl (gr γ) l b),
      ∑ i, colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b (ζ i) (ξ i) = single (blkBase j) (blkBase j) 1 := by
  set e := neutralBasis Pl horth hu hfu hf hne hdim b (j, 0, 0)
  have he : (e : Pl.obj b ⟶ R.w (Word.letter
      (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) ∈ gradePart Pl (gr (mulIdx γ' γ)) b b := by
    rw [hγ']
    exact e.2
  obtain ⟨n, ζ, ξ, hs⟩ := gradePart_sum_at Pl HF hgm hco γ' γ (hσ γ') b l b hb₂ he
  refine ⟨n, ζ, ξ, ?_⟩
  change ∑ i, neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' (ζ i) (ξ i)⟩ = _
  rw [← neutralCoords_sum Pl horth hu hfu hf hne hdim b _ _ (hs ▸ e.2)]
  have : (⟨_, hs ▸ e.2⟩ : neutralAt Pl (gr t₀) b) = e := Subtype.ext hs.symm
  rw [this, neutralCoords_basis]
  rfl

theorem colour_assoc (ξ : gradePart Pl (gr γ) l b) (ζ : gradePart Pl (gr γ') b l) (ξ' : gradePart Pl (gr γ) l b) :
    ∑ a, ∑ c, colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ξ ζ a c
        • (gradeUnitsL Pl f hf (units_lmul_comm HF hgm hl horth hu hfu γ) l b).E a c ξ' = ∑ a, ∑ c
            , colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ζ ξ' a c
                • (gradeUnitsR Pl f hf (units_rmul_comm HF hgm hr horth hu hfu γ) l b).E c a ξ := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  change ∑ a, ∑ c, neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ⟩ a c •
      ((ξ' : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
          ≫ (unitLz f a c ▷ Pl.obj b)) =
    ∑ a, ∑ c, neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ'⟩ a c •
      ((ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
          ≫ (unitRz f c a ▷ Pl.obj b))
  rw [← prodAt_eq_sum_unitL horth hu hfu hf hne hdim l, ← prodAt_eq_sum_unitR horth hu hfu hf hne hdim b]
  exact prodAt_assoc _

theorem colour_assoc' (ζ : gradePart Pl (gr γ') b l) (ξ : gradePart Pl (gr γ) l b) (ζ' : gradePart Pl (gr γ') b l) :
    ∑ a, ∑ c, colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b ζ ξ a c
        • (gradeUnitsL Pl f hf (units_lmul_comm HF hgm hl horth hu hfu γ') b l).E a c ζ' = ∑ a, ∑ c
            , colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b ξ ζ' a c
                • (gradeUnitsR Pl f hf (units_rmul_comm HF hgm hr horth hu hfu γ') b l).E c a ζ := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  change ∑ a, ∑ c, neutralCoords horth hu hfu hf hne hdim b ⟨_, prodAt_mem_neutral_right Pl hgm γ γ' hγ' ζ ξ⟩ a c •
      ((ζ' : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
          ≫ (unitLz f a c ▷ Pl.obj l)) =
    ∑ a, ∑ c, neutralCoords horth hu hfu hf hne hdim l ⟨_, prodAt_mem_neutral_left Pl hgm γ γ' hγ ξ ζ'⟩ a c •
      ((ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l)
          ≫ (unitRz f c a ▷ Pl.obj l))
  rw [← prodAt_eq_sum_unitL horth hu hfu hf hne hdim b, ← prodAt_eq_sum_unitR horth hu hfu hf hne hdim l]
  exact prodAt_assoc _

include HF hl hr hco hσ in
/-- **The two parts of the colour wire with their actions and products satisfy all the laws of `InvertibleSlots`**
(Section 17.6, the step "Slots, and closures as traces", part (ii)), for `b = σ_γ l` and `σ_{γ'} b = l`. -/
def colourSlots (hb₁ : σ γ l = b) (hb₂ : σ γ' b = l) :
    InvertibleSlots blkBase blkBase (gradeUnitsL Pl f hf (units_lmul_comm HF hgm hl horth hu hfu γ) l b)
        (gradeUnitsR Pl f hf (units_rmul_comm HF hgm hr horth hu hfu γ) l b) (gradeUnitsL Pl f hf
            (units_lmul_comm HF hgm hl horth hu hfu γ') b l) (gradeUnitsR Pl f hf
                (units_rmul_comm HF hgm hr horth hu hfu γ') b l) where
  base_blk _ := rfl
  base_blk' _ := rfl
  comm := gradeUnits_comm Pl hf _ _ l b
  comm' := gradeUnits_comm Pl hf _ _ b l
  μ := colourMu Pl hgm horth hu hfu hf hne hdim γ γ' hγ l b
  ν := colourNu Pl hgm horth hu hfu hf hne hdim γ γ' hγ' l b
  μL a c hac ξ ζ := colourMu_L Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ l b a c hac ξ ζ
  μR a c hac ξ ζ := colourMu_R Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ l b a c hac ξ ζ
  μbal a c ξ ζ := colourMu_bal Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ l b a c ξ ζ
  μblk ξ ζ a c h := neutralCoords_blk Pl horth hu hfu hf hne hdim l _ a c h
  μsurj j := colourMu_surj Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ l b hco hσ hb₁ j
  νL a c hac ζ ξ := colourNu_L Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ' l b a c hac ζ ξ
  νR a c hac ζ ξ := colourNu_R Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ' l b a c hac ζ ξ
  νbal a c ζ ξ := colourNu_bal Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ' l b a c ζ ξ
  νblk ζ ξ a c h := neutralCoords_blk Pl horth hu hfu hf hne hdim b _ a c h
  νsurj j := colourNu_surj Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ' l b hco hσ hb₂ j
  assoc := colour_assoc Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ hγ' l b
  assoc' := colour_assoc' Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ hγ' l b

include HF hl hr hco hσ hne hdim hγ hγ' in
/-- **A colour wire has no multiplicity slot** (Section 17.6, the step "Slots, and closures as traces", part (ii)):
for the part `P` of grade `γ` of the colour wire between the face labels `l` and `b = σ_γ l` (with
`σ_{γ'} b = l` for the inverse grade `γ'`), there is a bijection `σ` of the blocks of the algebra of grade zero
such that the multiplicity space `Q_{jj'}` of `P` has dimension `1` for `j' = σ j` and is zero otherwise. -/
theorem colourWire_exists_perm (hb₁ : σ γ l = b) (hb₂ : σ γ' b = l) :
    ∃ τ : Blk ≃ Blk, ∀ j j'
        , finrank ℂ (corner (gradeUnitsL Pl f hf (units_lmul_comm HF hgm hl horth hu hfu γ) l b)
            (gradeUnitsR Pl f hf (units_rmul_comm HF hgm hr horth hu hfu γ) l b) blkBase blkBase j j') = if τ j
                = j' then 1 else 0 :=
  (colourSlots Pl HF hgm hl hr horth hu hfu hf hne hdim γ γ' hγ hγ' l b hco hσ hb₁ hb₂).exists_perm

/-- **The slots of the colour wire** (Section 17.6, the step "Slots, and closures as traces", part (ii)): the part `P`
of grade `γ` between `l` and `b` is the sum, over a row index and a column index, of the multiplicity spaces (row slot
⊗ multiplicity slot ⊗ column slot). -/
def colourWire_slotEquiv :
    gradePart Pl (gr γ) l b ≃ₗ[ℂ] ((p : (Blk × Fin B) × (Blk × Fin B)) →
      corner (gradeUnitsL Pl f hf (units_lmul_comm HF hgm hl horth hu hfu γ) l b) (gradeUnitsR Pl f hf
          (units_rmul_comm HF hgm hr horth hu hfu γ) l b) blkBase blkBase p.1.1 p.2.1) :=
  slotEquiv blkBase_fst blkBase_fst (gradeUnits_comm Pl hf _ _ l b)

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] [NeZero B] in
/-- **The colour wire is zero at the other pairs of face labels** (Section 17.6, the step "Slots, and closures as
traces", part (ii)): the part of grade `γ` between the face label `l` on the left and a face label `b` on the right
vanishes unless `b = σ_γ l`. -/
theorem colourWire_eq_bot {σ : Fin D → Lab → Lab} (hσ : ∀ t, Pl.LabelSupport (gr t) (σ t)) (l b : Lab)
    (hb : b ≠ σ γ l) : gradePart Pl (gr γ) l b = ⊥ :=
  gradePart_eq_bot_of_support (hσ γ) hb

end SymPlGH.Paper.Section17
