module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperStar
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# The spans of the corners of the strand over the pairs by the type of the blocks

Theorem 17.23 (the rank argument on `A`), Lemma 17.19 (types M and Q: in a common component the dimension
equality excludes a mixture of M and Q), Lemma 17.16.

At super points of the neutral projection, with the diagonal units of the graded blocks by their type
(`exists_typedDiagonalUnits`), every corner `P_t L_e R_f` of the points of two diagonal units is spanned at the two
labels `(c, false)`, `(c, true)` of a pair by families of total size at most the multiplicity `μ`
(`superCorner_pairSpans`): at `μ = 1` (matrix type) by `stateCorner_pairSpan_le_one` with the vanishing odd corners
(`superOddCorner_eq_zero`), at `μ = 2` by one arrow at each label (`stateCorner_span_le_one`). This is the hypothesis
`hcorner` of the rank of the tags of `A` over the pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

open scoped Notation.αA

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {J₀ : Type} {Pl : PointedLabels d (J₀ × Bool)} {fo : Q} {ε : fo ⊗ fo ≅ 𝟙_ Q} {Mv : FermionMove Pl fo ε}
  (Lc : LeftFermion Mv) {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w αA)} {V : Fin m' → (fo ⟶ R.w αA)}
  {Pr : R.w αA ⟶ R.w αA} (htot : Pr = ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j)
  (h₁f : ∀ g : 𝟙_ Q ⟶ fo, g = 0)
  (horthU : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ mulReadA P words R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ mulReadA P words R = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ mulReadA P words R = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hη : unitReadA P words R = ∑ k, e (.inl k) • U k)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hst : ∀ x a, A.sstar x (eqv a) =
    (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)))
  {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} (hidem : ∀ t, gr t ≫ gr t = gr t)
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htotG : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
  (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R) {inv : Fin D → Fin D}
  (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
  (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t)
  (hgt : gr t₀ = Pr) (hU : ∀ i, U i ≫ Pr = U i)

include hee hmulA hγ in
/-- **The left multiplication by the point of an even idempotent is idempotent.** -/
theorem lmulA_superEvenPt_idem {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) (hyy : A.mul y y = y) :
    lmulA P words R (superEvenPt U eqv s y) ≫ lmulA P words R (superEvenPt U eqv s y) =
      lmulA P words R (superEvenPt U eqv s y) := by
  rw [lmulA_comp, prodStates, ← point_comp_lmulA, superEvenPt_comp_lmulA hee eqv s hmulA hγ hy hy, hyy]

include hee hmulA hγ in
/-- **The right multiplication by the point of an even idempotent is idempotent.** -/
theorem rmulA_superEvenPt_idem {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) (hyy : A.mul y y = y) :
    rmulA P words R (superEvenPt U eqv s y) ≫ rmulA P words R (superEvenPt U eqv s y) =
      rmulA P words R (superEvenPt U eqv s y) := by
  rw [rmulA_comp, prodStates, unitors_inv_equal, ← point_comp_rmulA,
    superEvenPt_comp_rmulA hee eqv s hmulA hγ hy hy, hyy]

include Lc htot h₁f horthU hee heo hoe hη hmulA hγ hst hidem horthG hadj htotG hmul hl hr hunit hinvl hinvr huniq
  hgt hU in
/-- **The corners of the points of two diagonal units are spanned over the pairs by the
multiplicity** (Lemmas 17.27 and 17.16): with the diagonal units of the blocks by their type
(`exists_typedDiagonalUnits`), at every grade
`t` and labels `a`, `c` the corner `P_t L_e R_f` is spanned at `(a, false) → (c, false)` and `(a, false) → (c, true)`
by families of total size at most `μ`. -/
theorem superCorner_pairSpans (hs : s ≠ 0) {Z : A.EvenBlocks} {B μ : ℕ}
    (Du : FinSuperStarAlgebra.SuperDiagonalUnits A Z B) (hμ : μ = 1 ∨ μ = 2)
    (hodd : μ = 1 → ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (Du.y l p) x) (Du.y l p) = 0)
    (t : Fin D) (l l' : Fin Z.r) (p p' : Fin B) (a c : J₀) :
    ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ μ ∧
      CornerSpan Pl (gr t ≫ lmulA P words R (superEvenPt U eqv s (Du.y l p)) ≫
        rmulA P words R (superEvenPt U eqv s (Du.y l' p'))) (a, false) (c, false) n₀ ∧
      CornerSpan Pl (gr t ≫ lmulA P words R (superEvenPt U eqv s (Du.y l p)) ≫
        rmulA P words R (superEvenPt U eqv s (Du.y l' p'))) (a, false) (c, true) n₁ := by
  have hyy : ∀ l p, A.mul (Du.y l p) (Du.y l p) = Du.y l p := fun l p => by rw [Du.mul, ite_eq_left ⟨rfl, rfl⟩]
  have hpt : ∀ l p, superEvenPt U eqv s (Du.y l p) ≫ gr t₀ = superEvenPt U eqv s (Du.y l p) := fun l p => by
    rw [hgt, superEvenPt_comp_proj eqv s hU]
  have hspan : ∀ (b : J₀ × Bool) (u : Pl.obj b ⟶ R.w αA ⊗ Pl.obj b), u ≫ (gr t₀ ▷ Pl.obj b) = u →
      ∃ s' : 𝟙_ Q ⟶ R.w αA, s' ≫ gr t₀ = s' ∧ u = stateBeside s' (Pl.obj b) := fun b u hu => by
    rw [hgt] at hu ⊢
    exact neutral_span Lc htot hU b u hu
  have hcorner : ∀ (l : Fin Z.r) (p : Fin B) (b : J₀ × Bool) (s' : 𝟙_ Q ⟶ R.w αA), s' ≫ gr t₀ = s' →
      ∃ ν : ℂ, stateBeside (s' ≫ lmulA P words R (superEvenPt U eqv s (Du.y l p)) ≫
        rmulA P words R (superEvenPt U eqv s (Du.y l p))) (Pl.obj b) =
          ν • stateBeside (superEvenPt U eqv s (Du.y l p)) (Pl.obj b) := fun l p b s' hs' => by
    rw [hgt] at hs'
    exact superCorner_beside Lc htot hee eqv s hmulA hγ hs Du l p b s' hs'
  have hfadj := rmulA_adjoint_superEvenPt htot h₁f horthU hee hη eqv s hγ hst horthG hadj htotG hmul hr hunit hgt hU
    hs (Du.even l' p') (Du.star l' p')
  have hee' := lmulA_superEvenPt_idem hee eqv s hmulA hγ (Du.even l p) (hyy l p)
  have heR := rmulA_superEvenPt_idem hee eqv s hmulA hγ (Du.even l p) (hyy l p)
  have hff := rmulA_superEvenPt_idem hee eqv s hmulA hγ (Du.even l' p') (hyy l' p')
  rcases hμ with h1 | h2
  · subst h1
    have hoddw : ∀ w : Pl.obj (a, false) ⟶ R.w αA ⊗ Pl.obj (flipLabel (a, false)), w ≫ (gr t₀ ▷ _) = w →
        w ≫ (lmulA P words R (superEvenPt U eqv s (Du.y l p)) ▷ _) = w →
        w ≫ (rmulA P words R (superEvenPt U eqv s (Du.y l p)) ▷ _) = w → w = 0 := fun w hw hwl hwr => by
      rw [hgt] at hw
      exact superOddCorner_eq_zero Lc htot heo hoe eqv s hmulA hγ hs (Du.even l p) (hodd rfl l p) a w hw hwl hwr
    exact stateCorner_pairSpan_le_one Mv hidem horthG hadj htotG hmul hl hr hunit hinvl hinvr huniq (hpt l p)
      (hpt l' p') hee' heR hff hfadj t (hspan _) (hcorner l p _) hspan (hcorner l' p') hoddw (b := (c, false))
  · subst h2
    obtain ⟨n₀, hn₀, h₀⟩ := stateCorner_span_le_one hidem horthG hadj htotG hmul hl hr hunit hinvl hinvr huniq
      (hpt l p) (hpt l' p') hee' heR hff hfadj t (hspan _) (hcorner l p _) (hspan (c, false))
      (hcorner l' p' (c, false)) (a := (a, false)) (b := (c, false))
    obtain ⟨n₁, hn₁, h₁⟩ := stateCorner_span_le_one hidem horthG hadj htotG hmul hl hr hunit hinvl hinvr huniq
      (hpt l p) (hpt l' p') hee' heR hff hfadj t (hspan _) (hcorner l p _) (hspan (c, true))
      (hcorner l' p' (c, true)) (a := (a, false)) (b := (c, true))
    exact ⟨n₀, n₁, by omega, h₀, h₁⟩

end SymPlGH.Evaluation.Ordinary.Palette
