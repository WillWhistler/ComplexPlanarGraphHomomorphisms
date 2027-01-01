module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCorner
public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# The corners of the strand over the two labels of a pair

The rank argument on `A` and the blocks of types M and Q (Lemma 17.27); `F'(N)_(b,b) ≅ N_cat`, with both
degrees in `F'(X)_(a,b)` (Lemma 17.16).

Let `gr` be grade factors of the strand (orthogonal self-adjoint idempotents summing to one) grading the product, with
a neutral index `t₀`, and `e`, `f` neutral states with one-dimensional corners beside the labels. A nonzero `x` in the
range of `P_t L_e R_f` at a pair of labels `(a, b)` has a fibre inverse `y` of the inverse grade with
`y ⋆ x = ν f` beside `b`, `ν ≠ 0` (`stateCorner_inverse`: the corner argument with the grade facts stated
separately). Hence:

* at one pair of labels the corner is a line (`stateCorner_eq_smul_of_grades`);
* over the two labels `(a, b)`, `(a, b')` of a pair (`b'` the label of the other degree) the fermion move of `y`
  carries a `z` in the corner at `(a, b')` to the element `z ⋆ move(y)` of the odd corner of `e` at `(a, a')`. When
  these odd corners of `e` vanish (matrix type), `z = 0` (`stateCorner_pair_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

open scoped Notation.αA

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}

section Grades

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
  (htot : ∑ t, gr t = 𝟙 _) {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)

include horthG htot hmul hl hr in
/-- **Multiplications by neutral states commute with the grade factors**, from the grade facts alone Lemma 17.19. -/
theorem comm_neutral_of_grades {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) (t : Fin D) :
    gr t ≫ lmulA P words R z = lmulA P words R z ≫ gr t ∧
      gr t ≫ rmulA P words R z = rmulA P words R z ≫ gr t := by
  have gl : ∀ k, (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr t =
      if k = t then (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R else 0 := by
    intro k
    have h := hmul t₀ k
    rw [hl k] at h
    split_ifs with hk
    · subst hk
      exact h
    · rw [← Category.assoc, ← h, Category.assoc, Category.assoc, horthG k t hk, Limits.comp_zero,
        Limits.comp_zero]
  have gr' : ∀ k, (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr t =
      if k = t then (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R else 0 := by
    intro k
    have h := hmul k t₀
    rw [hr k] at h
    split_ifs with hk
    · subst hk
      exact h
    · rw [← Category.assoc, ← h, Category.assoc, Category.assoc, horthG k t hk, Limits.comp_zero,
        Limits.comp_zero]
  constructor
  · have e1 : lmulA P words R z ≫ gr t =
        ∑ k, (λ_ _).inv ≫ (z ▷ R.w αA) ≫ (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr t := by
      unfold lmulA
      conv_lhs => rw [← hz, ← Category.id_comp (mulReadA P words R), ← MonoidalCategory.whiskerLeft_id, ← htot,
        whiskerLeft_sum]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, comp_whiskerRight, Category.assoc,
        MonoidalCategory.tensorHom_def]
    have e2 : gr t ≫ lmulA P words R z =
        (λ_ _).inv ≫ (z ▷ R.w αA) ≫ (gr t₀ ⊗ₘ gr t) ≫ mulReadA P words R := by
      unfold lmulA
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      conv_lhs => rw [← hz]
      simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
    rw [e1, e2, Finset.sum_eq_single t (fun k _ hk => by rw [gl k]; simp [hk])
      (fun h => absurd (Finset.mem_univ t) h), gl t]
    simp
  · have e1 : rmulA P words R z ≫ gr t =
        ∑ k, (ρ_ _).inv ≫ (R.w αA ◁ z) ≫ (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr t := by
      unfold rmulA
      conv_lhs => rw [← hz, ← Category.id_comp (mulReadA P words R), ← id_whiskerRight, ← htot, sum_whiskerRight]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        MonoidalCategory.tensorHom_def']
    have e2 : gr t ≫ rmulA P words R z =
        (ρ_ _).inv ≫ (R.w αA ◁ z) ≫ (gr t ⊗ₘ gr t₀) ≫ mulReadA P words R := by
      unfold rmulA
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
      conv_lhs => rw [← hz]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.tensorHom_def']
    rw [e1, e2, Finset.sum_eq_single t (fun k _ hk => by rw [gr' k]; simp [hk])
      (fun h => absurd (Finset.mem_univ t) h), gr' t]
    simp

end Grades

section Corner

variable {Lab : Type} {Pl : PointedLabels d Lab}
  {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} (hidem : ∀ t, gr t ≫ gr t = gr t)
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htot : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
  (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R) {inv : Fin D → Fin D}
  (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
  (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t)

include horthG hadj hunit in
/-- **The counit vanishes on the ranges of the grade factors other than the neutral one**, from the grade facts. -/
theorem counit_grade_eq_zero_of {h : Fin D} (hh : h ≠ t₀) {U Z : Q} {u : U ⟶ R.w αA ⊗ Z}
    (hu : u ≫ (gr h ▷ Z) = u) : u ≫ (d.adjoint (unitReadA P words R) ▷ Z) = 0 := by
  have h0 : gr h ≫ d.adjoint (unitReadA P words R) = 0 := by
    rw [← hadj h, ← d.adjoint_comp, ← hunit, Category.assoc, horthG t₀ h (Ne.symm hh), Limits.comp_zero,
      map_zero]
  rw [← hu, Category.assoc, ← comp_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

include hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq in
/-- **A nonzero arrow in a corner has a fibre inverse** (Lemma 17.27, the rank argument on `A`): for `x ≠ 0` in the
range of `P_t L_e R_f` at `(a, b)`, an arrow `y` from `b` to `a` of the inverse grade, absorbing `R_e`, with
`y ⋆ x = ν f` beside `b` and `ν ≠ 0`. -/
theorem stateCorner_inverse
    {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (heR : rmulA P words R e ≫ rmulA P words R e = rmulA P words R e)
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    {t : Fin D} {a b : Lab}
    (hspan : ∀ u : Pl.obj b ⟶ R.w αA ⊗ Pl.obj b, u ≫ (gr t₀ ▷ Pl.obj b) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj b))
    (hfcorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj b) = ν • stateBeside f (Pl.obj b))
    {x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b}
    (hxt : x ≫ (gr t ▷ _) = x) (hxe : x ≫ (lmulA P words R e ▷ _) = x)
    (hxf : x ≫ (rmulA P words R f ▷ _) = x) (hx0 : x ≠ 0) :
    ∃ y : Pl.obj b ⟶ R.w αA ⊗ Pl.obj a, y ≫ (gr (inv t) ▷ _) = y ∧ y ≫ (rmulA P words R e ▷ _) = y ∧
      ∃ ν : ℂ, ν ≠ 0 ∧ fprodA P words R y x = ν • stateBeside f (Pl.obj b) := by
  obtain ⟨y', hy'⟩ : ∃ y', y' = rinvA P words R x ≫ (gr (inv t) ▷ Pl.obj a) := ⟨_, rfl⟩
  have hy't : y' ≫ (gr (inv t) ▷ _) = y' := by
    rw [hy', Category.assoc, ← comp_whiskerRight, hidem]
  have hrf : rinvA P words R x ≫ (lmulA P words R f ▷ _) = rinvA P words R x := by
    rw [← rinvA_rmulA P words R x hfadj, hxf]
  have hy'f : y' ≫ (lmulA P words R f ▷ _) = y' := by
    rw [hy', Category.assoc, ← comp_whiskerRight,
      (comm_neutral_of_grades horthG htot hmul hl hr hf (inv t)).1, comp_whiskerRight, ← Category.assoc,
      hrf]
  obtain ⟨u, hu⟩ : ∃ u, u = fprodA P words R y' x := ⟨_, rfl⟩
  have hut : u ≫ (gr t₀ ▷ _) = u := by
    have := fprodA_grade P words R hmul hy't hxt
    rwa [hinvl, ← hu] at this
  have hul : u ≫ (lmulA P words R f ▷ _) = u := by
    rw [hu, ← fprodA_stateBeside_left, ← fprodA_assoc, fprodA_stateBeside_left, hy'f]
  have hur : u ≫ (rmulA P words R f ▷ _) = u := by
    rw [hu, ← fprodA_stateBeside_right, fprodA_assoc, fprodA_stateBeside_right, hxf]
  obtain ⟨s, hs, hus⟩ := hspan u hut
  obtain ⟨ν, hν⟩ := hfcorner s hs
  have huν : u = ν • stateBeside f (Pl.obj b) := by
    rw [← hur, ← hul, hus, stateBeside_comp, stateBeside_comp, Category.assoc, hν]
  have hsingle : fprodA P words R (rinvA P words R x) x ≫ (d.adjoint (unitReadA P words R) ▷ _) =
      u ≫ (d.adjoint (unitReadA P words R) ▷ _) := by
    have hv : rinvA P words R x = ∑ h, rinvA P words R x ≫ (gr h ▷ Pl.obj a) := by
      rw [← Preadditive.comp_sum, ← sum_whiskerRight, htot, id_whiskerRight, Category.comp_id]
    conv_lhs => rw [hv]
    rw [fprodA_sum_left, Preadditive.sum_comp, Finset.sum_eq_single (inv t), ← hy', ← hu]
    · intro h _ hne
      refine counit_grade_eq_zero_of horthG hadj hunit (h := mulIdx h t) (fun heq => hne (huniq h t heq)) ?_
      exact fprodA_grade P words R hmul (by rw [Category.assoc, ← comp_whiskerRight, hidem]) hxt
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hν0 : ν ≠ 0 := by
    intro h0
    have key := fprodA_rinvA_counit P words R x
    rw [← Category.assoc, hsingle, huν, h0, zero_smul, Limits.zero_comp, Limits.zero_comp] at key
    exact hx0 (eq_zero_of_rinvA P words R (eq_zero_of_comp_adjoint_self Pl key.symm))
  refine ⟨y' ≫ (rmulA P words R e ▷ _), ?_, ?_, ν, hν0, ?_⟩
  · rw [Category.assoc, ← comp_whiskerRight, ← (comm_neutral_of_grades horthG htot hmul hl hr he (inv t)).2,
      comp_whiskerRight, ← Category.assoc, hy't]
  · rw [Category.assoc, ← comp_whiskerRight, heR]
  · rw [← fprodA_stateBeside_right, fprodA_assoc, fprodA_stateBeside_left, hxe, ← hu, huν]

/-- **Arrows spanning the images under an endomorphism of the strand** at a source and a target label. -/
def CornerSpan (Pl : PointedLabels d Lab) (T : R.w αA ⟶ R.w αA) (a b : Lab) (n : ℕ) : Prop :=
  ∃ x₀ : Fin n → (Pl.obj a ⟶ R.w αA ⊗ Pl.obj b), ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b,
    ∃ c : Fin n → ℂ, x ≫ (T ▷ Pl.obj b) = ∑ k, c k • x₀ k

include hidem horthG htot hmul hl hr in
/-- **The range of a corner absorbs its grade factor and its two multiplications.** -/
theorem corner_absorb {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (hee : lmulA P words R e ≫ lmulA P words R e = lmulA P words R e)
    (hff : rmulA P words R f ≫ rmulA P words R f = rmulA P words R f) (t : Fin D) :
    (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ gr t = gr t ≫ lmulA P words R e ≫ rmulA P words R f ∧
    (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ lmulA P words R e =
      gr t ≫ lmulA P words R e ≫ rmulA P words R f ∧
    (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ rmulA P words R f =
      gr t ≫ lmulA P words R e ≫ rmulA P words R f := by
  have cl := comm_neutral_of_grades horthG htot hmul hl hr he t
  have cr := comm_neutral_of_grades horthG htot hmul hl hr hf t
  refine ⟨?_, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← cr.2, ← Category.assoc (lmulA P words R e), ← cl.1, Category.assoc, ← Category.assoc (gr t) (gr t),
      hidem]
  · simp only [Category.assoc]
    rw [← lmulA_comm_rmulA, reassoc_of% hee]
  · simp only [Category.assoc]
    rw [hff]

include hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq in
/-- **The corner at one pair of labels is a line** (Lemma 17.27): every arrow in the range of `P_t L_e R_f` at `(a, b)`
is a multiple of a nonzero one. -/
theorem stateCorner_eq_smul_of_grades
    {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (heR : rmulA P words R e ≫ rmulA P words R e = rmulA P words R e)
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    {t : Fin D} {a b : Lab}
    (hspana : ∀ u : Pl.obj a ⟶ R.w αA ⊗ Pl.obj a, u ≫ (gr t₀ ▷ Pl.obj a) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj a))
    (hecorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R e ≫ rmulA P words R e) (Pl.obj a) = ν • stateBeside e (Pl.obj a))
    (hspan : ∀ u : Pl.obj b ⟶ R.w αA ⊗ Pl.obj b, u ≫ (gr t₀ ▷ Pl.obj b) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj b))
    (hfcorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj b) = ν • stateBeside f (Pl.obj b))
    {x z : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b}
    (hxt : x ≫ (gr t ▷ _) = x) (hxe : x ≫ (lmulA P words R e ▷ _) = x)
    (hxf : x ≫ (rmulA P words R f ▷ _) = x) (hzt : z ≫ (gr t ▷ _) = z)
    (hze : z ≫ (lmulA P words R e ▷ _) = z) (hzf : z ≫ (rmulA P words R f ▷ _) = z) (hx0 : x ≠ 0) :
    ∃ c : ℂ, z = c • x := by
  obtain ⟨y, hyt, hye, ν, hν0, hyx⟩ := stateCorner_inverse hidem horthG hadj htot hmul hl hr hunit hinvl hinvr
    huniq he hf heR hfadj hspan hfcorner hxt hxe hxf hx0
  obtain ⟨w, hw⟩ : ∃ w, w = fprodA P words R z y := ⟨_, rfl⟩
  have hwt : w ≫ (gr t₀ ▷ _) = w := by
    have := fprodA_grade P words R hmul hzt hyt
    rwa [hinvr, ← hw] at this
  have hwl : w ≫ (lmulA P words R e ▷ _) = w := by
    rw [hw, ← fprodA_stateBeside_left, ← fprodA_assoc, fprodA_stateBeside_left, hze]
  have hwr : w ≫ (rmulA P words R e ▷ _) = w := by
    rw [hw, ← fprodA_stateBeside_right, fprodA_assoc, fprodA_stateBeside_right, hye]
  obtain ⟨s', hs', hws⟩ := hspana w hwt
  obtain ⟨cz, hcz⟩ := hecorner s' hs'
  have hw' : w = cz • stateBeside e (Pl.obj a) := by
    rw [← hwr, ← hwl, hws, stateBeside_comp, stateBeside_comp, Category.assoc, hcz]
  have h3 := fprodA_assoc P words R z y x
  rw [← hw, hw', hyx, fprodA_smul_left, fprodA_smul_right, fprodA_stateBeside_left, hxe,
    fprodA_stateBeside_right, hzf] at h3
  refine ⟨ν⁻¹ * cz, ?_⟩
  rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ hν0, one_smul]

include hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq in
/-- **The corner at one pair of labels is spanned by at most one arrow** (Lemma 17.27). -/
theorem stateCorner_span_le_one
    {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (hee : lmulA P words R e ≫ lmulA P words R e = lmulA P words R e)
    (heR : rmulA P words R e ≫ rmulA P words R e = rmulA P words R e)
    (hff : rmulA P words R f ≫ rmulA P words R f = rmulA P words R f)
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    (t : Fin D) {a b : Lab}
    (hspana : ∀ u : Pl.obj a ⟶ R.w αA ⊗ Pl.obj a, u ≫ (gr t₀ ▷ Pl.obj a) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj a))
    (hecorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R e ≫ rmulA P words R e) (Pl.obj a) = ν • stateBeside e (Pl.obj a))
    (hspan : ∀ u : Pl.obj b ⟶ R.w αA ⊗ Pl.obj b, u ≫ (gr t₀ ▷ Pl.obj b) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj b))
    (hfcorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj b) = ν • stateBeside f (Pl.obj b)) :
    ∃ n : ℕ, n ≤ 1 ∧ CornerSpan Pl (gr t ≫ lmulA P words R e ≫ rmulA P words R f) a b n := by
  obtain ⟨gt, ge, gf⟩ := corner_absorb hidem horthG htot hmul hl hr he hf hee hff t
  have memb : ∀ (v : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b) (H : R.w αA ⟶ R.w αA),
      (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ H = gr t ≫ lmulA P words R e ≫ rmulA P words R f →
      (v ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _)) ≫ (H ▷ _) =
        v ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _) := fun v H hH => by
    rw [Category.assoc, ← comp_whiskerRight, hH]
  by_cases hall : ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b,
      x ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _) = 0
  · exact ⟨0, zero_le_one, Fin.elim0, fun x => ⟨Fin.elim0, by rw [hall x, Finset.univ_eq_empty, Finset.sum_empty]⟩⟩
  · push Not at hall
    obtain ⟨x₁, hx₁⟩ := hall
    refine ⟨1, le_rfl, fun _ => x₁ ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _), fun z => ?_⟩
    obtain ⟨c, hc⟩ := stateCorner_eq_smul_of_grades hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq he hf
      heR hfadj hspana hecorner hspan hfcorner (memb x₁ _ gt) (memb x₁ _ ge) (memb x₁ _ gf) (memb z _ gt)
      (memb z _ ge) (memb z _ gf) hx₁
    exact ⟨fun _ => c, by rw [Fin.sum_univ_one, hc]⟩

end Corner

section Pair

variable {J₀ : Type} {Pl : PointedLabels d (J₀ × Bool)} {fo : Q} {ε : fo ⊗ fo ≅ 𝟙_ Q} (Mv : FermionMove Pl fo ε)

/-- **The fermion move carries the fibre product to the fibre product of the moves.** -/
theorem moveHom_fprodA {a b c : J₀ × Bool} (x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b) (y : Pl.obj b ⟶ R.w αA ⊗ Pl.obj c) :
    Mv.moveHom (fprodA P words R x y) = fprodA P words R (Mv.moveHom x) (Mv.moveHom y) := by
  have h := Mv.moveHom_join x y (mulReadA P words R)
  simp only [PointedLabels.joinHom, Category.assoc] at h
  exact h

/-- **The fermion move carries a state beside a label to the state beside the moved label.** -/
theorem moveHom_stateBeside (s : 𝟙_ Q ⟶ R.w αA) (c : J₀ × Bool) :
    Mv.moveHom (stateBeside s (Pl.obj c)) = stateBeside s (Pl.obj (flipLabel c)) := by
  unfold FermionMove.moveHom stateBeside
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
    leftUnitor_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc]

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} (hidem : ∀ t, gr t ≫ gr t = gr t)
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htot : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
  (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R) {inv : Fin D → Fin D}
  (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
  (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t)

include Mv hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq in
/-- **Matrix type: a corner nonzero at one label of a pair vanishes at the other** (Lemmas 17.19 and 17.16):
when the odd corner of `e` at `(a, a')` vanishes, an arrow `z` in the range of `P_t L_e R_f` at `(a, b')` is zero as
soon as the corner at `(a, b)` has a nonzero arrow `x`: `z ⋆ move(y)` lies in the odd corner of `e`, and
`ν z = (z ⋆ move(y)) ⋆ move(x)`. -/
theorem stateCorner_pair_eq_zero
    {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (heR : rmulA P words R e ≫ rmulA P words R e = rmulA P words R e)
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    {t : Fin D} {a b : J₀ × Bool}
    (hspan : ∀ u : Pl.obj b ⟶ R.w αA ⊗ Pl.obj b, u ≫ (gr t₀ ▷ Pl.obj b) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj b))
    (hfcorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj b) = ν • stateBeside f (Pl.obj b))
    (hodd : ∀ w : Pl.obj a ⟶ R.w αA ⊗ Pl.obj (flipLabel a), w ≫ (gr t₀ ▷ _) = w →
      w ≫ (lmulA P words R e ▷ _) = w → w ≫ (rmulA P words R e ▷ _) = w → w = 0)
    {x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b} {z : Pl.obj a ⟶ R.w αA ⊗ Pl.obj (flipLabel b)}
    (hxt : x ≫ (gr t ▷ _) = x) (hxe : x ≫ (lmulA P words R e ▷ _) = x)
    (hxf : x ≫ (rmulA P words R f ▷ _) = x) (hzt : z ≫ (gr t ▷ _) = z)
    (hze : z ≫ (lmulA P words R e ▷ _) = z) (hzf : z ≫ (rmulA P words R f ▷ _) = z) (hx0 : x ≠ 0) :
    z = 0 := by
  obtain ⟨y, hyt, hye, ν, hν0, hyx⟩ := stateCorner_inverse hidem horthG hadj htot hmul hl hr hunit hinvl hinvr
    huniq he hf heR hfadj hspan hfcorner hxt hxe hxf hx0
  obtain ⟨w, hw⟩ : ∃ w, w = fprodA P words R z (Mv.moveHom y) := ⟨_, rfl⟩
  have hmyt : Mv.moveHom y ≫ (gr (inv t) ▷ _) = Mv.moveHom y := by
    rw [← Mv.moveHom_natural, hyt]
  have hmye : Mv.moveHom y ≫ (rmulA P words R e ▷ _) = Mv.moveHom y := by
    rw [← Mv.moveHom_natural, hye]
  have hwt : w ≫ (gr t₀ ▷ _) = w := by
    have := fprodA_grade P words R hmul hzt hmyt
    rwa [hinvr, ← hw] at this
  have hwl : w ≫ (lmulA P words R e ▷ _) = w := by
    rw [hw, ← fprodA_stateBeside_left, ← fprodA_assoc, fprodA_stateBeside_left, hze]
  have hwr : w ≫ (rmulA P words R e ▷ _) = w := by
    rw [hw, ← fprodA_stateBeside_right, fprodA_assoc, fprodA_stateBeside_right, hmye]
  have hw0 := hodd w hwt hwl hwr
  have h3 := fprodA_assoc P words R z (Mv.moveHom y) (Mv.moveHom x)
  rw [← hw, hw0, ← moveHom_fprodA, hyx, Mv.moveHom_smul, moveHom_stateBeside, fprodA_smul_right,
    fprodA_stateBeside_right, hzf] at h3
  have h4 : fprodA P words R (0 : Pl.obj a ⟶ R.w αA ⊗ Pl.obj (flipLabel a)) (Mv.moveHom x) = 0 := by
    unfold fprodA
    rw [Limits.zero_comp]
  rw [h4] at h3
  exact (smul_eq_zero.mp h3.symm).resolve_left hν0

include Mv hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq in
/-- **Matrix type: the corner over the two labels of a pair is spanned by one arrow in total** (Lemma 17.19): when
the odd corner of `e` at `(a, a')` vanishes, the corners at `(a, b)` and `(a, b')` are spanned by families of total
size at most one. -/
theorem stateCorner_pairSpan_le_one
    {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (hee : lmulA P words R e ≫ lmulA P words R e = lmulA P words R e)
    (heR : rmulA P words R e ≫ rmulA P words R e = rmulA P words R e)
    (hff : rmulA P words R f ≫ rmulA P words R f = rmulA P words R f)
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    (t : Fin D) {a b : J₀ × Bool}
    (hspana : ∀ u : Pl.obj a ⟶ R.w αA ⊗ Pl.obj a, u ≫ (gr t₀ ▷ Pl.obj a) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj a))
    (hecorner : ∀ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R e ≫ rmulA P words R e) (Pl.obj a) = ν • stateBeside e (Pl.obj a))
    (hspan : ∀ c : J₀ × Bool, ∀ u : Pl.obj c ⟶ R.w αA ⊗ Pl.obj c, u ≫ (gr t₀ ▷ Pl.obj c) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj c))
    (hfcorner : ∀ (c : J₀ × Bool) (s : 𝟙_ Q ⟶ R.w αA), s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj c) = ν • stateBeside f (Pl.obj c))
    (hodd : ∀ w : Pl.obj a ⟶ R.w αA ⊗ Pl.obj (flipLabel a), w ≫ (gr t₀ ▷ _) = w →
      w ≫ (lmulA P words R e ▷ _) = w → w ≫ (rmulA P words R e ▷ _) = w → w = 0) :
    ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ 1 ∧ CornerSpan Pl (gr t ≫ lmulA P words R e ≫ rmulA P words R f) a b n₀ ∧
      CornerSpan Pl (gr t ≫ lmulA P words R e ≫ rmulA P words R f) a (flipLabel b) n₁ := by
  obtain ⟨gt, ge, gf⟩ := corner_absorb hidem horthG htot hmul hl hr he hf hee hff t
  have memb : ∀ {c : J₀ × Bool} (v : Pl.obj a ⟶ R.w αA ⊗ Pl.obj c) (H : R.w αA ⟶ R.w αA),
      (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ H = gr t ≫ lmulA P words R e ≫ rmulA P words R f →
      (v ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _)) ≫ (H ▷ _) =
        v ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _) := fun v H hH => by
    rw [Category.assoc, ← comp_whiskerRight, hH]
  by_cases hall : ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b,
      x ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _) = 0
  · obtain ⟨n, hn, hsp⟩ := stateCorner_span_le_one hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq he
      hf hee heR hff hfadj t hspana hecorner (hspan _) (hfcorner _) (b := flipLabel b)
    exact ⟨0, n, by omega, ⟨Fin.elim0, fun x => ⟨Fin.elim0, by
      rw [hall x, Finset.univ_eq_empty, Finset.sum_empty]⟩⟩, hsp⟩
  · push Not at hall
    obtain ⟨x₁, hx₁⟩ := hall
    obtain ⟨n, hn, hsp⟩ := stateCorner_span_le_one hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq he
      hf hee heR hff hfadj t hspana hecorner (hspan _) (hfcorner _) (b := b)
    refine ⟨n, 0, by omega, hsp, ⟨Fin.elim0, fun z => ⟨Fin.elim0, ?_⟩⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact stateCorner_pair_eq_zero Mv hidem horthG hadj htot hmul hl hr hunit hinvl hinvr huniq he hf heR hfadj
      (hspan b) (hfcorner b) hodd (memb x₁ _ gt) (memb x₁ _ ge) (memb x₁ _ gf) (memb z _ gt) (memb z _ ge)
      (memb z _ gf) hx₁

end Pair

end SymPlGH.Evaluation.Ordinary.Palette
