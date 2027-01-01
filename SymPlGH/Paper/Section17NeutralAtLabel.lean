module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagFamilies

/-!
# Section 17.6, the step "Slots, and closures as traces", part (i) at a face label

Let the strand `A` of a reading of the palette with field lines on states have orthonormal points `u_1, …, u_k`
whose projection `Σ u_i* u_i` is the grade-zero projection `π₀`, and matrix units `f_{ipq}` of the neutral algebra in
their span (`StateMatrixUnits`), with nonzero blocks and at least `k` of them. At a face label `l` the coordinate
space of the wire `A_0` between `l` and `l` is `A_0^l = {h : l → A ⊗ l | h (π₀ ⊗ 1) = h}` (`neutralAt`).

* `neutralAt_eq_sum_points`, `points_beside_independent`: **the points beside `l` are a basis of `A_0^l`** at every
  face label `l`, so `A_0^l` has the dimension `k` of the neutral algebra at every face label;
* `neutralBasis`: **the matrix units beside `l` are a basis of `A_0^l`**, indexed by the blocks and the two matrix
  indices; in particular every block is live at every face label (`unitsBeside_ne_zero`), and
  `finrank_neutralAt`: `dim A_0^l = |Blk| · B²`.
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

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {Lab : Type} (Pl : PointedLabels d Lab)

/-- **The coordinate space of the wire `A_0` between a face label and itself**: the arrows `l → A ⊗ l` fixed by the
grade-zero projection `π₀` on the strand. -/
def neutralAt (π₀ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (l : Lab) :
    Submodule ℂ (Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) where
  carrier := {h | h ≫ (π₀ ▷ Pl.obj l) = h}
  add_mem' {h h'} hh hh' := by
    simp only [Set.mem_setOf_eq, Preadditive.add_comp] at *
    rw [hh, hh']
  zero_mem' := by simp
  smul_mem' c h hh := by
    simp only [Set.mem_setOf_eq, Linear.smul_comp] at *
    rw [hh]

theorem mem_neutralAt {π₀ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} {l : Lab}
    {h : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l} :
    h ∈ neutralAt Pl π₀ l ↔ h ≫ (π₀ ▷ Pl.obj l) = h := Iff.rfl

/-- A state fixed by `π₀` lies in `A_0^l` beside every label. -/
theorem stateBeside_mem_neutralAt {π₀ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    {s : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} (hs : s ≫ π₀ = s) (l : Lab) :
    stateBeside s (Pl.obj l) ∈ neutralAt Pl π₀ l := by
  rw [mem_neutralAt, stateBeside_comp, hs]

/-- A state beside a label is additive in the state. -/
theorem stateBeside_sum {X : Q} {ι' : Type} (s : Finset ι') (a : ι' → ℂ) (x : ι' → (𝟙_ Q ⟶ X)) (U : Q) :
    stateBeside (∑ i ∈ s, a i • x i) U = ∑ i ∈ s, a i • stateBeside (x i) U := by
  unfold stateBeside
  rw [CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

variable {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {π₀ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}

/-- **Every arrow of `A_0^l` is a combination of the points beside `l`.** -/
theorem neutralAt_eq_sum_points (hu : pointsProj d u = π₀) {l : Lab}
    {h : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l}
    (hh : h ∈ neutralAt Pl π₀ l) :
    h = ∑ i, Pl.coeff l (h ≫ (d.adjoint (u i) ▷ Pl.obj l) ≫ (λ_ (Pl.obj l)).hom) • stateBeside (u i) (Pl.obj l) := by
  conv_lhs => rw [← (mem_neutralAt Pl).mp hh, ← hu, pointsProj, CategoryTheory.sum_whiskerRight,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := Pl.coeff_spec l (h ≫ (d.adjoint (u i) ▷ Pl.obj l) ≫ (λ_ (Pl.obj l)).hom)
  have e' : h ≫ (d.adjoint (u i) ▷ Pl.obj l) =
      (h ≫ (d.adjoint (u i) ▷ Pl.obj l) ≫ (λ_ (Pl.obj l)).hom) ≫ (λ_ (Pl.obj l)).inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [comp_whiskerRight, ← Category.assoc, e']
  nth_rw 1 [e]
  rw [Linear.smul_comp, Category.id_comp, Linear.smul_comp]
  rfl

/-- The pairing of two points beside a label. -/
theorem stateBeside_points (horth : PointsOrth R u) (i j : Fin k) (l : Lab) :
    stateBeside (u i) (Pl.obj l) ≫ (d.adjoint (u j) ▷ Pl.obj l) ≫ (λ_ (Pl.obj l)).hom =
      if j = i then 𝟙 _ else 0 := by
  unfold stateBeside
  rw [Category.assoc, ← comp_whiskerRight_assoc, horth j i]
  split_ifs
  · rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  · rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- **The points beside a label are linearly independent.** -/
theorem points_beside_independent (horth : PointsOrth R u) (l : Lab) :
    LinearIndependent ℂ fun i => stateBeside (u i) (Pl.obj l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have e := congrArg (· ≫ (d.adjoint (u j) ▷ Pl.obj l) ≫ (λ_ (Pl.obj l)).hom) hc
  simp only [Preadditive.sum_comp, Linear.smul_comp, stateBeside_points Pl horth, Limits.zero_comp,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  exact (smul_eq_zero.mp e).resolve_right (Pl.id_ne l)

/-- A point lies under `π₀`. -/
theorem point_comp_pi (horth : PointsOrth R u) (hu : pointsProj d u = π₀) (i : Fin k) : u i ≫ π₀ = u i := by
  rw [← hu, pointsProj, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, horth i i, if_pos rfl, Category.id_comp]
  · intro j _ hj
    rw [← Category.assoc, horth j i, if_neg hj, Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A combination of the points lies under `π₀`. -/
theorem coordPt_comp_pi (horth : PointsOrth R u) (hu : pointsProj d u = π₀) (x : Fin k → ℂ) :
    coordPt u x ≫ π₀ = coordPt u x := by
  rw [coordPt_apply, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp, point_comp_pi horth hu i]

/-- The combination of the points with coefficients `x`, beside a label. -/
theorem stateBeside_coordPt (x : Fin k → ℂ) (l : Lab) :
    stateBeside (coordPt u x) (Pl.obj l) = ∑ i, x i • stateBeside (u i) (Pl.obj l) := by
  rw [coordPt_apply]
  exact stateBeside_sum Finset.univ x u _

/-- **A combination of the points that vanishes beside one label is zero.** -/
theorem coordPt_eq_zero_of_beside (horth : PointsOrth R u) {x : Fin k → ℂ} {l : Lab}
    (h : stateBeside (coordPt u x) (Pl.obj l) = 0) : coordPt u x = 0 := by
  rw [stateBeside_coordPt] at h
  have hx := (Fintype.linearIndependent_iff.mp (points_beside_independent Pl horth l)) x h
  rw [coordPt_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hx i, zero_smul]

/-! ## The matrix units beside a label -/

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}

/-- The matrix units beside a label, in `A_0^l`. -/
def unitBeside (horth : PointsOrth R u) (hu : pointsProj d u = π₀) (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x)
    (l : Lab) (y : Blk × Fin B × Fin B) : neutralAt Pl π₀ l :=
  ⟨stateBeside (f y.1 y.2.1 y.2.2) (Pl.obj l), stateBeside_mem_neutralAt Pl (by
    obtain ⟨x, hx⟩ := hfu y.1 y.2.1 y.2.2
    rw [hx, coordPt_comp_pi horth hu]) l⟩

variable (horth : PointsOrth R u) (hu : pointsProj d u = π₀) (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x)
  (hf : StateMatrixUnits P words R f) (hne : ∀ i, ∑ p, f i p p ≠ 0) (hdim : k ≤ Fintype.card Blk * (B * B))

include hf hne in
/-- **The matrix units beside a label are linearly independent.** -/
theorem unitBeside_independent (l : Lab) : LinearIndependent ℂ (unitBeside Pl horth hu hfu l) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 : stateBeside (∑ y, a y • f y.1 y.2.1 y.2.2) (Pl.obj l) = 0 := by
    rw [stateBeside_sum]
    have := congrArg Subtype.val ha
    simpa [unitBeside] using this
  have hfu' := hfu
  choose x hx using hfu'
  have hs : ∑ y : Blk × Fin B × Fin B, a y • f y.1 y.2.1 y.2.2 =
      coordPt u (∑ y : Blk × Fin B × Fin B, a y • x y.1 y.2.1 y.2.2) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, ← hx]
  rw [hs] at h0
  have h1 := coordPt_eq_zero_of_beside Pl horth h0
  rw [← hs] at h1
  exact (Fintype.linearIndependent_iff.mp (hf.linearIndependent hne)) a h1

include hf hne hdim in
/-- **The matrix units beside a label span `A_0^l`.** -/
theorem unitBeside_span (l : Lab) : ⊤ ≤ Submodule.span ℂ (Set.range (unitBeside Pl horth hu hfu l)) := by
  rintro ⟨h, hh⟩ -
  obtain ⟨a, ha⟩ := hf.exists_coeffs hne u hfu hdim
    (fun i => Pl.coeff l (h ≫ (d.adjoint (u i) ▷ Pl.obj l) ≫ (λ_ (Pl.obj l)).hom))
  have e : (⟨h, hh⟩ : neutralAt Pl π₀ l) = ∑ y, a y • unitBeside Pl horth hu hfu l y := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, unitBeside]
    rw [← stateBeside_sum, ← ha, stateBeside_coordPt]
    exact neutralAt_eq_sum_points Pl hu hh
  rw [e]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

/-- **Part (i) at a face label: the matrix units beside `l` are a basis of `A_0^l`**, indexed by the blocks and the
two matrix indices, at every face label. -/
def neutralBasis (l : Lab) : Module.Basis (Blk × Fin B × Fin B) ℂ (neutralAt Pl π₀ l) :=
  Module.Basis.mk (unitBeside_independent Pl horth hu hfu hf hne l) (unitBeside_span Pl horth hu hfu hf hne hdim l)

theorem neutralBasis_apply (l : Lab) (y : Blk × Fin B × Fin B) :
    (neutralBasis Pl horth hu hfu hf hne hdim l y :
      Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) =
      stateBeside (f y.1 y.2.1 y.2.2) (Pl.obj l) := by
  simp [neutralBasis, unitBeside]

include horth hu hfu hf hne in
/-- **Every block is live at every face label**: each matrix unit beside a label is nonzero. -/
theorem unitsBeside_ne_zero (l : Lab) (i : Blk) (p r : Fin B) : stateBeside (f i p r) (Pl.obj l) ≠ 0 := by
  intro h0
  have := (unitBeside_independent Pl horth hu hfu hf hne l).ne_zero (i, p, r)
  exact this (Subtype.ext h0)

include horth hu hfu hf hne hdim in
/-- **The dimension of `A_0^l` is `|Blk| · B²` at every face label.** -/
theorem finrank_neutralAt (l : Lab) : Module.finrank ℂ (neutralAt Pl π₀ l) = Fintype.card Blk * (B * B) := by
  rw [Module.finrank_eq_card_basis (neutralBasis Pl horth hu hfu hf hne hdim l), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin]

end SymPlGH.Paper.Section17
