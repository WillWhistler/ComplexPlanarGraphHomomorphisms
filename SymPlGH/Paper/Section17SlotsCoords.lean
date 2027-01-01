module

public import SymPlGH.Paper.Section17SlotsGrades

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii): matrix coordinates of `A_0^l`

With the basis of `A_0^l` by the matrix units beside `l` (`neutralBasis`, part (i) at the face label), an arrow of
`A_0^l` has a block-diagonal matrix of coordinates (`neutralCoords`), the matrix unit `e_{ipr}` having the matrix
unit `E_{(i,p),(i,r)}` (`neutralCoords_basis`). The left and the right multiplications by the matrix units act on the
coordinates by the matrix units on the left and on the right (`neutralCoords_lmul`, `neutralCoords_rmul`), and the
product of an arrow of `A_0^l` with an arrow `ξ` is the combination of the actions of the matrix units on `ξ` with the
coordinates as coefficients (`prodAt_eq_sum_unitL`, `prodAt_eq_sum_unitR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Matrix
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
  {Lab : Type} {Pl : PointedLabels d Lab} [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {π₀ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) (hu : pointsProj d u = π₀) (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x)
  (hf : StateMatrixUnits P words R f) (hne : ∀ i, ∑ p, f i p p ≠ 0) (hdim : k ≤ Fintype.card Blk * (B * B))

/-- **The block-diagonal matrix of coordinates of an arrow of `A_0^l`** in the matrix units beside `l`. -/
def neutralCoords (l : Lab) : neutralAt Pl π₀ l →ₗ[ℂ] Matrix (Blk × Fin B) (Blk × Fin B) ℂ where
  toFun w := Matrix.of fun x z => if x.1 = z.1 then (neutralBasis Pl horth hu hfu hf hne hdim l).repr w (x.1, x.2
      , z.2) else 0
  map_add' w w' := by
    ext x z
    by_cases h : x.1 = z.1 <;> simp [h]
  map_smul' c w := by
    ext x z
    by_cases h : x.1 = z.1 <;> simp [h]

/-- **The matrix unit beside `l` has the matrix unit as its coordinates.** -/
theorem neutralCoords_basis (l : Lab) (y : Blk × Fin B × Fin B) :
    neutralCoords horth hu hfu hf hne hdim l (neutralBasis Pl horth hu hfu hf hne hdim l y) =
      single (y.1, y.2.1) (y.1, y.2.2) 1 := by
  ext x z
  change (if x.1 = z.1 then (neutralBasis Pl horth hu hfu hf hne hdim l).repr
    (neutralBasis Pl horth hu hfu hf hne hdim l y) (x.1, x.2, z.2) else 0) = _
  rw [Module.Basis.repr_self]
  obtain ⟨i, p, r⟩ := y
  obtain ⟨i₁, p₁⟩ := x
  obtain ⟨i₂, r₂⟩ := z
  simp only [single, of_apply, Prod.mk.injEq, Finsupp.single_apply]
  by_cases h1 : i₁ = i₂
  · subst h1
    simp only [if_true]
    by_cases e : i = i₁ ∧ p = p₁ ∧ r = r₂
    · obtain ⟨rfl, rfl, rfl⟩ := e
      simp
    · rw [if_neg (by simpa [eq_comm] using e)]
      symm
      rw [if_neg]
      rintro ⟨⟨h2, h3⟩, -, h4⟩
      exact e ⟨h2, h3, h4⟩
  · rw [if_neg h1]
    symm
    rw [if_neg]
    rintro ⟨⟨h2, -⟩, h3, -⟩
    exact h1 (h2.symm.trans h3)

/-- `A_0^l` is the part of the grade-zero projection between `l` and `l`. -/
theorem neutralAt_eq_gradePart (l : Lab) : neutralAt Pl π₀ l = gradePart Pl π₀ l l := rfl

/-- A combination of the matrix units beside `l`. -/
theorem neutral_eq_sum_basis (l : Lab) (w : neutralAt Pl π₀ l) :
    (w : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) = ∑ y
        , (neutralBasis Pl horth hu hfu hf hne hdim l).repr w y •
      stateBeside (f y.1 y.2.1 y.2.2) (Pl.obj l) := by
  conv_lhs => rw [← (neutralBasis Pl horth hu hfu hf hne hdim l).sum_repr w]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Submodule.coe_smul, neutralBasis_apply]

/-- The product with a combination in the first factor. -/
theorem prodAt_sum_left {l b c : Lab} {ι' : Type} (s : Finset ι') (a : ι' → ℂ)
    (x : ι' → (Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b))
        (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj c) :
    prodAt R Pl (∑ i ∈ s, a i • x i) ζ = ∑ i ∈ s, a i • prodAt R Pl (x i) ζ := by
  unfold prodAt
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp]

/-- The product with a combination in the second factor. -/
theorem prodAt_sum_right {l b c : Lab} {ι' : Type} (s : Finset ι') (a : ι' → ℂ)
    (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) (x : ι' →
        (Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj c)) :
    prodAt R Pl ξ (∑ i ∈ s, a i • x i) = ∑ i ∈ s, a i • prodAt R Pl ξ (x i) := by
  unfold prodAt
  rw [CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- Reindexing a sum over two matrix indices of one block by a sum over the block and the two indices. -/
theorem sum_blockPairs {N : Type*} [AddCommMonoid N] (F : Blk × Fin B × Fin B → N) :
    ∑ x : Blk × Fin B, ∑ z : Blk × Fin B, (if x.1 = z.1 then F (x.1, x.2, z.2) else 0) = ∑ y, F y := by
  calc ∑ x : Blk × Fin B, ∑ z : Blk × Fin B, (if x.1 = z.1 then F (x.1, x.2, z.2) else 0) =
      ∑ x : Blk × Fin B, ∑ r : Fin B, F (x.1, x.2, r) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
        · simp
        · intro i' _ h
          exact Finset.sum_eq_zero fun r _ => if_neg (Ne.symm h)
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = ∑ y, F y := by simp only [Fintype.sum_prod_type]

include horth hu hfu hf hne hdim in
/-- **The product of an arrow of `A_0^l` with an arrow `ξ'` is the combination of the left multiplications by the
matrix units with the coordinates as coefficients.** -/
theorem prodAt_eq_sum_unitL {b : Lab} (l : Lab) (w : neutralAt Pl π₀ l) (ξ' : Pl.obj l ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) :
    prodAt R Pl (w : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) ξ' =
      ∑ x, ∑ z, neutralCoords horth hu hfu hf hne hdim l w x z • (ξ' ≫ (unitLz f x z ▷ Pl.obj b)) := by
  rw [neutral_eq_sum_basis horth hu hfu hf hne hdim l w, prodAt_sum_left]
  simp only [stateBeside_prodAt]
  rw [← sum_blockPairs (fun y => (neutralBasis Pl horth hu hfu hf hne hdim l).repr w y •
    (ξ' ≫ (lmulA P words R (f y.1 y.2.1 y.2.2) ▷ Pl.obj b)))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  change _ = (if x.1 = z.1 then _ else 0) • _
  unfold unitLz
  by_cases h : x.1 = z.1
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_smul]

include horth hu hfu hf hne hdim in
/-- **The product of an arrow `ξ` with an arrow of `A_0^b` is the combination of the right multiplications by the
matrix units with the coordinates as coefficients.** -/
theorem prodAt_eq_sum_unitR {l : Lab} (b : Lab) (ξ : Pl.obj l ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) (w : neutralAt Pl π₀ b) :
    prodAt R Pl ξ (w : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) =
      ∑ x, ∑ z, neutralCoords horth hu hfu hf hne hdim b w x z • (ξ ≫ (unitRz f z x ▷ Pl.obj b)) := by
  rw [neutral_eq_sum_basis horth hu hfu hf hne hdim b w, prodAt_sum_right]
  simp only [prodAt_stateBeside]
  rw [← sum_blockPairs (fun y => (neutralBasis Pl horth hu hfu hf hne hdim b).repr w y •
    (ξ ≫ (rmulA P words R (f y.1 y.2.1 y.2.2) ▷ Pl.obj b)))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  change _ = (if x.1 = z.1 then _ else 0) • _
  unfold unitRz
  by_cases h : x.1 = z.1
  · rw [if_pos h, if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg h, zero_smul]

/-- The coordinates of a zero arrow vanish. -/
theorem neutralCoords_eq_zero_of {l : Lab} {w : neutralAt Pl π₀ l} (hw : (w : Pl.obj l ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l) = 0) :
    neutralCoords horth hu hfu hf hne hdim l w = 0 := by
  rw [show w = 0 from Subtype.ext hw, map_zero]

include hf in
/-- **The left multiplication by a matrix unit acts on the coordinates by the matrix unit on the left.** -/
theorem neutralCoords_lmul (l : Lab) (a c : Blk × Fin B) (hac : a.1 = c.1)
    (hg : lmulA P words R (f a.1 a.2 c.2) ≫ π₀ = π₀ ≫ lmulA P words R (f a.1 a.2 c.2)) (w : neutralAt Pl π₀ l) :
    neutralCoords horth hu hfu hf hne hdim l (gradeAct Pl (lmulA P words R (f a.1 a.2 c.2)) hg l l w) =
      single a c 1 * neutralCoords horth hu hfu hf hne hdim l w := by
  have e := (neutralBasis Pl horth hu hfu hf hne hdim l).ext
    (f₁ := neutralCoords horth hu hfu hf hne hdim l ∘ₗ gradeAct Pl (lmulA P words R (f a.1 a.2 c.2)) hg l l)
    (f₂ := LinearMap.mulLeft ℂ (single a c (1 : ℂ)) ∘ₗ neutralCoords horth hu hfu hf hne hdim l) (fun y => by
      obtain ⟨i, p, r⟩ := y
      show neutralCoords horth hu hfu hf hne hdim l (gradeAct Pl (lmulA P words R (f a.1 a.2 c.2)) hg l l
          (neutralBasis Pl horth hu hfu hf hne hdim l (i, p
              , r))) = single a c 1 * neutralCoords horth hu hfu hf hne hdim l
                  (neutralBasis Pl horth hu hfu hf hne hdim l (i, p, r))
      rw [neutralCoords_basis]
      have hy : gradeAct Pl (lmulA P words R (f a.1 a.2 c.2)) hg l l (neutralBasis Pl horth hu hfu hf hne hdim l
          (i, p, r)) =
          if a.1 = i ∧ c.2 = p then neutralBasis Pl horth hu hfu hf hne hdim l (a.1, a.2, r) else 0 := by
        apply Subtype.ext
        show (neutralBasis Pl horth hu hfu hf hne hdim l (i, p, r) : Pl.obj l ⟶ _)
            ≫ ((lmulA P words R (f a.1 a.2 c.2)) ▷ Pl.obj l) = _
        rw [neutralBasis_apply, stateBeside_comp, ← prodStates_eq_comp_lmulA, hf.mul]
        split_ifs <;> simp [neutralBasis_apply, stateBeside]
      rw [hy]
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨c₁, c₂⟩ := c
      dsimp only at hac ⊢
      subst hac
      by_cases h : a₁ = i ∧ c₂ = p
      · obtain ⟨rfl, rfl⟩ := h
        rw [if_pos ⟨rfl, rfl⟩, neutralCoords_basis, single_mul_single_same, one_mul]
      · rw [if_neg h, map_zero, single_mul_single_of_ne]
        intro e'
        rw [Prod.mk.injEq] at e'
        exact h e')
  exact LinearMap.congr_fun e w

include hf in
/-- **The right multiplication by a matrix unit acts on the coordinates by the matrix unit on the right.** -/
theorem neutralCoords_rmul (l : Lab) (a c : Blk × Fin B) (hac : a.1 = c.1)
    (hg : rmulA P words R (f a.1 c.2 a.2) ≫ π₀ = π₀ ≫ rmulA P words R (f a.1 c.2 a.2)) (w : neutralAt Pl π₀ l) :
    neutralCoords horth hu hfu hf hne hdim l (gradeAct Pl (rmulA P words R (f a.1 c.2 a.2)) hg l l w) =
      neutralCoords horth hu hfu hf hne hdim l w * single c a 1 := by
  have e := (neutralBasis Pl horth hu hfu hf hne hdim l).ext
    (f₁ := neutralCoords horth hu hfu hf hne hdim l ∘ₗ gradeAct Pl (rmulA P words R (f a.1 c.2 a.2)) hg l l)
    (f₂ := LinearMap.mulRight ℂ (single c a (1 : ℂ)) ∘ₗ neutralCoords horth hu hfu hf hne hdim l) (fun y => by
      obtain ⟨i, p, r⟩ := y
      show neutralCoords horth hu hfu hf hne hdim l (gradeAct Pl (rmulA P words R (f a.1 c.2 a.2)) hg l l
          (neutralBasis Pl horth hu hfu hf hne hdim l (i, p
              , r))) = neutralCoords horth hu hfu hf hne hdim l (neutralBasis Pl horth hu hfu hf hne hdim l (i, p
                  , r)) * single c a 1
      rw [neutralCoords_basis]
      have hy : gradeAct Pl (rmulA P words R (f a.1 c.2 a.2)) hg l l (neutralBasis Pl horth hu hfu hf hne hdim l
          (i, p, r)) =
          if i = a.1 ∧ r = c.2 then neutralBasis Pl horth hu hfu hf hne hdim l (i, p, a.2) else 0 := by
        apply Subtype.ext
        show (neutralBasis Pl horth hu hfu hf hne hdim l (i, p, r) : Pl.obj l ⟶ _)
            ≫ ((rmulA P words R (f a.1 c.2 a.2)) ▷ Pl.obj l) = _
        rw [neutralBasis_apply, stateBeside_comp, ← prodStates_eq_comp_rmulA, hf.mul]
        split_ifs <;> simp [neutralBasis_apply, stateBeside]
      rw [hy]
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨c₁, c₂⟩ := c
      dsimp only at hac ⊢
      subst hac
      by_cases h : i = a₁ ∧ r = c₂
      · obtain ⟨rfl, rfl⟩ := h
        rw [if_pos ⟨rfl, rfl⟩, neutralCoords_basis, single_mul_single_same, one_mul]
      · rw [if_neg h, map_zero, single_mul_single_of_ne]
        intro e'
        rw [Prod.mk.injEq] at e'
        exact h e')
  exact LinearMap.congr_fun e w

end SymPlGH.Paper.Section17
