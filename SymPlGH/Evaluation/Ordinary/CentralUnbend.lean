module

public import SymPlGH.Evaluation.Ordinary.GradeZeroPassage
public import SymPlGH.Evaluation.Ordinary.SumReorder

/-!
# Passage of grade-zero words through states and bent states

Lemmas 17.7 and 17.16 (the central functor from the zero-grade part). On the code alphabet, a matrix `E` on a
word `W` passes a map `g : X → Y` centrally when

    c_(W, Y) (E ⊗ g) = (g ⊗ 1) c_(W, X) (E ⊗ 1)                                  (hZ)

(`CentralPasses`). For a state (`X = ∅`) this is `c_(W, Y) (E ⊗ t) = t ⊗ E`
(`centralPasses_state`), which is `Shifts.passes`. A map obtained from a state `σ` of `Z` by
bending its input to the left with a generated map `κ : Z X → Y`, `g = κ (σ ⊗ 1)`, passes `E`
centrally when `σ` does (`centralPasses_unbend`): the crossing is natural for `κ`, it crosses
`Z X` by crossing `Z` and then `X` (the cabling in the second variable), and `E` passes `σ`.

The COPY naturality of the cable, the input of the grade shift, follows from the naturality of the
crossing in the first variable for the COPY product (`copyCable_of_naturalLeft`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- **COPY naturality of the cable** from the naturality of the crossing in the first variable for
the COPY product `m = COPY*`. -/
theorem copyCable_of_naturalLeft {Z : Word Unit}
    (h : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := .letter ())
      (copyMatrix (Fin n))ᴴ Z) :
    CopyCable (wordCable D PK Z) := by
  intro z e' e₁ e₂ z₀
  have := h z e' (e₁, e₂) z₀
  have lhs : ∑ x : Fin n, crossing (codeAlphabet D PK) (codeCross D PK) (.letter ()) Z (z, e') (x, z₀) *
      (copyMatrix (Fin n))ᴴ x (e₁, e₂) = if e₁ = e₂ then wordCable D PK Z (z, e') (e₁, z₀) else 0 := by
    simp only [copyMatrix, Matrix.conjTranspose_apply, star_ite_odd, star_one, star_zero, mul_ite,
      mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single e₁]
    · by_cases h12 : e₁ = e₂
      · subst h12; simp; rfl
      · simp [h12, Ne.symm h12]
    · intro x _ hx; simp [hx, Ne.symm hx]
    · simp
  have rhs : ∑ x : Fin n × Fin n, (copyMatrix (Fin n))ᴴ e' x *
      crossing (codeAlphabet D PK) (codeCross D PK) pair Z (z, x) ((e₁, e₂), z₀) =
      ∑ z'', wordCable D PK Z (z, e') (e₁, z'') * wordCable D PK Z (z'', e') (e₂, z₀) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single e']
    · rw [Finset.sum_eq_single e']
      · simp only [copyMatrix, Matrix.conjTranspose_apply, and_self, ite_true, star_one, one_mul]
        rfl
      · intro x _ hx; simp [copyMatrix, Matrix.conjTranspose_apply, hx, Ne.symm hx]
      · simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by
        simp [copyMatrix, Matrix.conjTranspose_apply, hx, Ne.symm hx]
    · simp
  exact lhs.symm.trans (this.trans rhs)

/-- **Central passage** of a map `g : X → Y` by a matrix `E` on a word `W`:
`c_(W, Y) (E ⊗ g) = (g ⊗ 1) c_(W, X) (E ⊗ 1)`. -/
def CentralPasses (W : Word Unit) (E : Matrix (cI D PK W) (cI D PK W) ℂ) {X Y : Word Unit}
    (g : Matrix (cI D PK Y) (cI D PK X) ℂ) : Prop :=
  crossing (codeAlphabet D PK) (codeCross D PK) W Y * (E ⊗ₖ g) =
    (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) *
      (crossing (codeAlphabet D PK) (codeCross D PK) W X *
        (E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)))

/-- `CentralPasses` in coordinates. -/
theorem centralPasses_iff (W : Word Unit) (E : Matrix (cI D PK W) (cI D PK W) ℂ) {X Y : Word Unit}
    (g : Matrix (cI D PK Y) (cI D PK X) ℂ) :
    CentralPasses W E g ↔ ∀ (y : cI D PK Y) (w' w : cI D PK W) (x₀ : cI D PK X),
      ∑ v, ∑ y₁, crossing (codeAlphabet D PK) (codeCross D PK) W Y (y, w') (v, y₁) * E v w *
          g y₁ x₀ =
        ∑ x₁, g y x₁ * ∑ w'', crossing (codeAlphabet D PK) (codeCross D PK) W X (x₁, w') (w'', x₀) *
          E w'' w := by
  have lhs : ∀ y w' w x₀, (crossing (codeAlphabet D PK) (codeCross D PK) W Y * (E ⊗ₖ g))
      (y, w') (w, x₀) = ∑ v, ∑ y₁, crossing (codeAlphabet D PK) (codeCross D PK) W Y (y, w') (v, y₁) *
        E v w * g y₁ x₀ := by
    intro y w' w x₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, mul_assoc]
  have rhs : ∀ y w' w x₀, ((g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) *
      (crossing (codeAlphabet D PK) (codeCross D PK) W X *
        (E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)))) (y, w') (w, x₀) =
      ∑ x₁, g y x₁ * ∑ w'', crossing (codeAlphabet D PK) (codeCross D PK) W X (x₁, w') (w'', x₀) *
        E w'' w := by
    intro y w' w x₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single w']
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun w'' _ => ?_
      simp
    · intro b _ hb; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · simp
  constructor
  · intro h y w' w x₀
    rw [← lhs, ← rhs, h]
  · intro h
    ext ⟨y, w'⟩ ⟨w, x₀⟩
    rw [lhs, rhs, h]

/-- **A state passes centrally** when `c_(W, Z) (E ⊗ t) = t ⊗ E` in coordinates. -/
theorem centralPasses_state {W Z : Word Unit} {E : Matrix (cI D PK W) (cI D PK W) ℂ}
    {t : cI D PK Z → ℂ}
    (h : ∀ (z : cI D PK Z) (w' w : cI D PK W),
      ∑ v, ∑ x, crossing (codeAlphabet D PK) (codeCross D PK) W Z (z, w') (v, x) * E v w * t x =
        t z * E w' w) :
    CentralPasses W E (X := .empty) (Y := Z) (Matrix.of fun x (_ : Unit) => t x) := by
  rw [centralPasses_iff]
  intro z w' w u
  simp only [Matrix.of_apply]
  rw [h z w' w, Fintype.sum_unique]
  congr 1
  rw [Finset.sum_eq_single w']
  · rw [crossing_right_empty_apply]; simp
  · intro b _ hb; rw [crossing_right_empty_apply]; simp [Ne.symm hb]
  · simp

/-- **Unbending**: if `E` passes the state `σ` of `Z` and `g = κ (σ ⊗ 1)` for a map `κ : Z X → Y`
for which the crossing of `W` is natural, then `E` passes `g` centrally. -/
theorem centralPasses_unbend {W X Y Z : Word Unit} {E : Matrix (cI D PK W) (cI D PK W) ℂ}
    {σ : cI D PK Z → ℂ} {κ : Matrix (cI D PK Y) (cI D PK Z × cI D PK X) ℂ}
    {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hσ : ∀ (z : cI D PK Z) (w' w : cI D PK W),
      ∑ v, ∑ x, crossing (codeAlphabet D PK) (codeCross D PK) W Z (z, w') (v, x) * E v w * σ x =
        σ z * E w' w)
    (hκ : NaturalRight (codeAlphabet D PK) (codeCross D PK) W (Y := .tensor Z X) (Z := Y) κ)
    (hg : ∀ y x₀, g y x₀ = ∑ z, κ y (z, x₀) * σ z) :
    CentralPasses W E g := by
  rw [centralPasses_iff]
  intro y w' w x₀
  -- naturality of the crossing for `κ`
  have nat : ∀ v (q : cI D PK Z × cI D PK X),
      ∑ y₁, crossing (codeAlphabet D PK) (codeCross D PK) W Y (y, w') (v, y₁) * κ y₁ q =
        ∑ p : cI D PK Z × cI D PK X, κ y p *
          crossing (codeAlphabet D PK) (codeCross D PK) W (.tensor Z X) (p, w') (v, q) :=
    fun v q => (hκ y w' v q).symm
  calc ∑ v, ∑ y₁, crossing (codeAlphabet D PK) (codeCross D PK) W Y (y, w') (v, y₁) * E v w *
          g y₁ x₀
      = ∑ v, ∑ z, (∑ y₁, crossing (codeAlphabet D PK) (codeCross D PK) W Y (y, w') (v, y₁) *
          κ y₁ (z, x₀)) * (E v w * σ z) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [hg, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ v, ∑ z, (∑ p : cI D PK Z × cI D PK X, κ y p *
          ∑ w'', crossing (codeAlphabet D PK) (codeCross D PK) W Z (p.1, w'') (v, z) *
            crossing (codeAlphabet D PK) (codeCross D PK) W X (p.2, w') (w'', x₀)) *
          (E v w * σ z) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
        rw [nat v (z, x₀)]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [crossing_tensor_right]
    _ = ∑ p : cI D PK Z × cI D PK X, κ y p * ∑ w'',
          (∑ v, ∑ z, crossing (codeAlphabet D PK) (codeCross D PK) W Z (p.1, w'') (v, z) * E v w *
            σ z) * crossing (codeAlphabet D PK) (codeCross D PK) W X (p.2, w') (w'', x₀) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_perm4]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p : cI D PK Z × cI D PK X, κ y p * ∑ w'', σ p.1 * E w'' w *
          crossing (codeAlphabet D PK) (codeCross D PK) W X (p.2, w') (w'', x₀) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        refine Finset.sum_congr rfl fun w'' _ => ?_
        rw [hσ]
    _ = ∑ x₁, g y x₁ * ∑ w'', crossing (codeAlphabet D PK) (codeCross D PK) W X (x₁, w') (w'', x₀) *
          E w'' w := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [hg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Ordinary
