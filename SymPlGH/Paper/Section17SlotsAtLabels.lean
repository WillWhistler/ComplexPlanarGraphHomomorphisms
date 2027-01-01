module

public import SymPlGH.Paper.Section17NeutralAtLabel
public import SymPlGH.Paper.Section17Slots

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii): the actions on the parts of a grade

For a reading of the palette with field lines on states and pointed labels, the coordinate space of the colour strand
`A` between face labels `l` and `b` is the space of arrows `l → A ⊗ b`. The part of a grade with projection `π` is the
subspace fixed by `π` (`gradePart`). An endomorphism `g` of the strand commuting with `π` acts on it by postcomposition
(`gradeAct`).

For matrix units `f_{ipq}` of the neutral algebra (`StateMatrixUnits`) whose multiplications commute with `π`, the left
multiplications by `e_{ab}` and the right multiplications by `e_{ba}` are actions of matrix units on the part of the
grade (`gradeUnitsL`, `gradeUnitsR`), indexed by `Blk × Fin B` with the blocks `Prod.fst`, and they commute
(`gradeUnits_comm`).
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
  {Lab : Type} (Pl : PointedLabels d Lab)

/-- **The part of a grade of the coordinate space of the strand between two face labels**: the arrows `l → A ⊗ b`
fixed by the grade projection `π`. -/
def gradePart (π : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (l b : Lab) :
    Submodule ℂ (Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) where
  carrier := {h | h ≫ (π ▷ Pl.obj b) = h}
  add_mem' {h h'} hh hh' := by
    change (h + h') ≫ _ = _
    change h ≫ _ = h at hh
    change h' ≫ _ = h' at hh'
    rw [Preadditive.add_comp, hh, hh']
  zero_mem' := by
    change (0 : Pl.obj l ⟶ _) ≫ _ = 0
    rw [Limits.zero_comp]
  smul_mem' c h hh := by
    change (c • h) ≫ _ = c • h
    change h ≫ _ = h at hh
    rw [Linear.smul_comp, hh]

theorem mem_gradePart {π : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} {l b : Lab}
    {h : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b} :
    h ∈ gradePart Pl π l b ↔ h ≫ (π ▷ Pl.obj b) = h := Iff.rfl

variable {π : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}

/-- **An endomorphism of the strand commuting with a grade projection acts on the part of the grade.** -/
def gradeAct (g : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (hg : g ≫ π = π ≫ g) (l b : Lab) :
    Module.End ℂ (gradePart Pl π l b) where
  toFun h := ⟨(h : Pl.obj l ⟶ _) ≫ (g ▷ Pl.obj b), by
    rw [mem_gradePart, Category.assoc, ← comp_whiskerRight, hg, comp_whiskerRight, ← Category.assoc,
      (mem_gradePart Pl).mp h.2]⟩
  map_add' h h' := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  map_smul' c h := Subtype.ext (Linear.smul_comp _ _ _ _ _ _)

theorem gradeAct_apply {g : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} (hg : g ≫ π = π ≫ g) {l b : Lab}
    (h : gradePart Pl π l b) : ((gradeAct Pl g hg l b h : gradePart Pl π l b) : Pl.obj l ⟶ _) =
      (h : Pl.obj l ⟶ _) ≫ (g ▷ Pl.obj b) := rfl

theorem gradeAct_comp {g g' : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} (hg : g ≫ π = π ≫ g)
    (hg' : g' ≫ π = π ≫ g') (hgg : (g ≫ g') ≫ π = π ≫ (g ≫ g')) {l b : Lab} (h : gradePart Pl π l b) :
    gradeAct Pl g' hg' l b (gradeAct Pl g hg l b h) = gradeAct Pl (g ≫ g') hgg l b h :=
  Subtype.ext (by simp only [gradeAct_apply, comp_whiskerRight, Category.assoc])

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (hf : StateMatrixUnits P words R f)
  (hL : ∀ i p r, lmulA P words R (f i p r) ≫ π = π ≫ lmulA P words R (f i p r))
  (hR : ∀ i p r, rmulA P words R (f i p r) ≫ π = π ≫ rmulA P words R (f i p r))

variable (f) in
/-- **The left multiplication by the matrix unit `e_{ac}`**, zero across blocks. -/
def unitLz (a c : Blk × Fin B) : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶ R.w
    (Word.letter (some CompiledLetter.even : PLetter L.period)) :=
  if a.1 = c.1 then lmulA P words R (f a.1 a.2 c.2) else 0

variable (f) in
/-- **The right multiplication by the matrix unit `e_{ca}`**, zero across blocks. -/
def unitRz (a c : Blk × Fin B) : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶ R.w
    (Word.letter (some CompiledLetter.even : PLetter L.period)) :=
  if a.1 = c.1 then rmulA P words R (f a.1 c.2 a.2) else 0

include hf in
theorem unitLz_mul (a c a' c' : Blk × Fin B) :
    unitLz f a' c' ≫ unitLz f a c =
      if c = a' ∧ a.1 = c.1 then unitLz f a c' else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨i₁, r⟩ := c
  obtain ⟨i₂, s⟩ := a'
  obtain ⟨i₃, t⟩ := c'
  have hm := hf.end_units_a.mulL
  unfold unitLz
  dsimp only
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : i₂ = i₃
    · subst h2
      rw [if_pos rfl, if_pos rfl, hm]
      by_cases e : i = i₂ ∧ r = s
      · obtain ⟨rfl, e2⟩ := e
        subst e2
        simp
      · rw [if_neg e, if_neg]
        rintro ⟨e', -⟩
        rw [Prod.mk.injEq] at e'
        exact e ⟨e'.1, e'.2⟩
    · rw [if_neg h2, Limits.zero_comp]
      split_ifs with e e2
      · rw [Prod.mk.injEq] at e
        exact absurd (e.1.1.symm.trans e2) h2
      · rfl
      · rfl
  · rw [if_neg h1, Limits.comp_zero, if_neg]
    rintro ⟨-, h⟩
    exact h1 h

include hf in
theorem unitRz_mul (a c a' c' : Blk × Fin B) :
    unitRz f a' c' ≫ unitRz f a c =
      if c = a' ∧ a.1 = c.1 then unitRz f a c' else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨i₁, r⟩ := c
  obtain ⟨i₂, s⟩ := a'
  obtain ⟨i₃, t⟩ := c'
  have hm := hf.end_units_a.mulR
  unfold unitRz
  dsimp only
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : i₂ = i₃
    · subst h2
      rw [if_pos rfl, if_pos rfl, hm]
      by_cases e : i = i₂ ∧ s = r
      · obtain ⟨rfl, e2⟩ := e
        subst e2
        simp
      · rw [if_neg e, if_neg]
        rintro ⟨e', -⟩
        rw [Prod.mk.injEq] at e'
        exact e ⟨e'.1, e'.2.symm⟩
    · rw [if_neg h2, Limits.zero_comp]
      split_ifs with e e2
      · rw [Prod.mk.injEq] at e
        exact absurd (e.1.1.symm.trans e2) h2
      · rfl
      · rfl
  · rw [if_neg h1, Limits.comp_zero, if_neg]
    rintro ⟨-, h⟩
    exact h1 h

include hL in
theorem unitLz_comm (a c : Blk × Fin B) : unitLz f a c ≫ π = π ≫ unitLz f a c := by
  unfold unitLz
  split_ifs
  · exact hL _ _ _
  · rw [Limits.zero_comp, Limits.comp_zero]

include hR in
theorem unitRz_comm (a c : Blk × Fin B) : unitRz f a c ≫ π = π ≫ unitRz f a c := by
  unfold unitRz
  split_ifs
  · exact hR _ _ _
  · rw [Limits.zero_comp, Limits.comp_zero]

include hf in
theorem sum_unitLz : ∑ a, unitLz f a a = 𝟙 _ := by
  unfold unitLz
  simp only [if_true]
  rw [Fintype.sum_prod_type]
  exact hf.end_units_a.sumL

include hf in
theorem sum_unitRz : ∑ a, unitRz f a a = 𝟙 _ := by
  unfold unitRz
  simp only [if_true]
  rw [Fintype.sum_prod_type]
  exact hf.end_units_a.sumR

include hf in
theorem unitLz_unitRz_comm (a c a' c' : Blk × Fin B) : unitLz f a c ≫ unitRz f a' c' = unitRz f a' c'
    ≫ unitLz f a c := by
  unfold unitLz unitRz
  split_ifs
  · exact (hf.end_units_a.commLR _ _ _ _ _ _).symm
  all_goals simp

/-- A whiskered sum of endomorphisms acting on an arrow. -/
theorem comp_sum_whiskerRight {X Y : Q} {ι' : Type} (s : Finset ι') (g : ι' → (Y ⟶ Y)) (U : Q) (h : X ⟶ Y ⊗ U) :
    ∑ a ∈ s, h ≫ (g a ▷ U) = h ≫ ((∑ a ∈ s, g a) ▷ U) := by
  rw [CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]

variable (f) in
include hf in
/-- **The left action of the matrix units of the neutral algebra on the part of a grade.** -/
def gradeUnitsL (l b : Lab) : Units (gradePart Pl π l b) (Prod.fst : Blk × Fin B → Blk) where
  E a c := gradeAct Pl (unitLz f a c) (unitLz_comm hL a c) l b
  mul a c a' c' h := by
    apply Subtype.ext
    simp only [gradeAct_apply, Category.assoc, ← comp_whiskerRight, unitLz_mul hf]
    split_ifs
    · rfl
    · simp
  off a c hac := by
    ext h
    simp only [gradeAct_apply, unitLz, if_neg hac, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero,
      LinearMap.zero_apply, Submodule.coe_zero]
  sum h := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [gradeAct_apply]
    rw [comp_sum_whiskerRight, sum_unitLz hf, id_whiskerRight, Category.comp_id]

variable (f) in
include hf in
/-- **The right action of the matrix units of the neutral algebra on the part of a grade.** -/
def gradeUnitsR (l b : Lab) : Units (gradePart Pl π l b) (Prod.fst : Blk × Fin B → Blk) where
  E a c := gradeAct Pl (unitRz f a c) (unitRz_comm hR a c) l b
  mul a c a' c' h := by
    apply Subtype.ext
    simp only [gradeAct_apply, Category.assoc, ← comp_whiskerRight, unitRz_mul hf]
    split_ifs
    · rfl
    · simp
  off a c hac := by
    ext h
    simp only [gradeAct_apply, unitRz, if_neg hac, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero,
      LinearMap.zero_apply, Submodule.coe_zero]
  sum h := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [gradeAct_apply]
    rw [comp_sum_whiskerRight, sum_unitRz hf, id_whiskerRight, Category.comp_id]

include hf in
/-- **The left and the right actions on the part of a grade commute.** -/
theorem gradeUnits_comm (l b : Lab) (a c a' c' : Blk × Fin B) (h : gradePart Pl π l b) :
    (gradeUnitsL Pl f hf hL l b).E a c ((gradeUnitsR Pl f hf hR l b).E a' c' h) =
      (gradeUnitsR Pl f hf hR l b).E a' c' ((gradeUnitsL Pl f hf hL l b).E a c h) := by
  apply Subtype.ext
  change ((h : Pl.obj l ⟶ _) ≫ (unitRz f a' c' ▷ Pl.obj b)) ≫ (unitLz f a c ▷ Pl.obj b) =
    ((h : Pl.obj l ⟶ _) ≫ (unitLz f a c ▷ Pl.obj b)) ≫ (unitRz f a' c' ▷ Pl.obj b)
  rw [Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, unitLz_unitRz_comm hf]

end SymPlGH.Paper.Section17
