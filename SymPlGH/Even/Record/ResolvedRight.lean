module

public import SymPlGH.Even.Record.ActionReaderCoaction

/-!
# The right linearity of the opened readers on a resolved frame

Section 13 (the opening `Θ_i` of a natural action at the copy `i` is a bimodule
projection), Lemma 13.19 (the images of the points pass the reference through the line of the
code, and crossings extend to words by cabling).

The opened reader `Θ = ∑ₓ R(h_x) ⊗ ρₓ` of the images `h` of the points of a code at a slot and the projections `ρ` of a
reader of a letter commutes with the right action of the reference through the inverse passage `c'` of the letter,
`Θ (k · c'(y ⊗ w)) = (Θ (k ⊗ y)) · w` (`actionReader_right_of_line`), when

* the images pass the reference through the line of the code: `m (γ ⊗ 1) = m (1 ⊗ γ) c_Dᴴ` (`ImagesPass`), and
* the reader is natural for the passages through the letter and through the line (`PassReaderNatural`).

By associativity it is enough to show `∑ₓ (R(h_x) ⊗ ρₓ) c' = ∑ₓ (L(h_x) ⊗ 1) c' (ρₓ ⊗ 1)`
(`actionReader_right_of_star`): by naturality the reader moves across the passage, turning the right
multiplications by the images into the passage of the reference through the line, and the images carry the
reference from their right to their left by precisely this passage. Neither a point of the code nor a point
flip is needed. On a resolved frame this is the right linearity
of the opened readers of the points of the letters (`pointReaders`, `PointReadersRight`,
`pointReadersRight_of_lines`), on the datum of any inputs (`PointReadersRight.resolved`,
`resolvedReadersRight_of_lines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Generic

variable {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X]

/-- **The right action of the regular range on `K ⊗ Y` through an inverse passage `c'`**:
`k ⊗ y ⊗ w ↦ k · c'(y ⊗ w)` (Lemma 13.19; the `rightAct` of the record datum). -/
def rightActThrough (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) :
    Matrix (G × Y) ((G × Y) × G) ℂ :=
  Matrix.of fun p q => ∑ s, m p.1 (q.1.1, s) * c' (s, p.2) (q.1.2, q.2)

/-- **The reduction of the right law to `(∗)`**: by associativity, an action reader commutes with
the right action through `c'` once `∑ₓ (R(h_x) ⊗ ρₓ) c' = ∑ₓ (L(h_x) ⊗ 1) c' (ρₓ ⊗ 1)` entrywise. -/
theorem actionReader_right_of_star (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (star : ∀ t y y' w, ∑ x, ∑ s, ∑ y₁, rightMulM m (h x) t s * ρ x y y₁ * c' (s, y₁) (y', w) =
      ∑ x, ∑ s, ∑ y₂, leftMulM m (h x) t s * c' (s, y) (y₂, w) * ρ x y₂ y') :
    actionReader m h ρ * rightActThrough m c' =
      rightActThrough m c' * (actionReader m h ρ ⊗ₖ (1 : Matrix G G ℂ)) := by
  ext ⟨k', y'⟩ ⟨⟨k, y⟩, w⟩
  have L : (actionReader m h ρ * rightActThrough m c') (k', y') ((k, y), w) =
      ∑ t, m k' (k, t) * ∑ x, ∑ s, ∑ y₁, rightMulM m (h x) t s * ρ x y' y₁ * c' (s, y₁) (y, w) := by
    calc (actionReader m h ρ * rightActThrough m c') (k', y') ((k, y), w)
        = ∑ x, ∑ y₁, ∑ s, ∑ r, (∑ k₁, m k' (k₁, r) * m k₁ (k, s)) *
            (h x r * ρ x y' y₁ * c' (s, y₁) (y, w)) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, actionReader_apply, rightActThrough,
            Matrix.of_apply]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.2, p.1),
            fun q => (q.2.2.2.2, q.2.1, q.2.2.1, q.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
            (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ x, ∑ y₁, ∑ s, ∑ r, (∑ t, m k' (k, t) * m t (s, r)) *
            (h x r * ρ x y' y₁ * c' (s, y₁) (y, w)) := by simp only [hm]
      _ = _ := by
          simp only [rightMulM, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.2, p.1, p.2.2.1, p.2.1, p.2.2.2.1),
            fun q => (q.2.1, q.2.2.2.1, q.2.2.1, q.2.2.2.2, q.1), fun _ => rfl, fun _ => rfl⟩ _ _
            (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  have R : (rightActThrough m c' * (actionReader m h ρ ⊗ₖ (1 : Matrix G G ℂ))) (k', y') ((k, y), w) =
      ∑ t, m k' (k, t) * ∑ x, ∑ s, ∑ y₂, leftMulM m (h x) t s * c' (s, y') (y₂, w) * ρ x y₂ y := by
    calc (rightActThrough m c' * (actionReader m h ρ ⊗ₖ (1 : Matrix G G ℂ))) (k', y') ((k, y), w)
        = ∑ x, ∑ y₂, ∑ s, ∑ r, (∑ k₂, m k' (k₂, s) * m k₂ (k, r)) *
            (h x r * c' (s, y') (y₂, w) * ρ x y₂ y) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, actionReader_apply, rightActThrough,
            Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.1.1, p.2.1, p.2.2.2, p.2.2.1.2, p.1),
            fun q => (q.2.2.2.2, q.2.1, (q.1, q.2.2.2.1), q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
            (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ x, ∑ y₂, ∑ s, ∑ r, (∑ t, m k' (k, t) * m t (r, s)) *
            (h x r * c' (s, y') (y₂, w) * ρ x y₂ y) := by simp only [hm]
      _ = _ := by
          simp only [leftMulM, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.2, p.1, p.2.2.1, p.2.1, p.2.2.2.1),
            fun q => (q.2.1, q.2.2.2.1, q.2.2.1, q.2.2.2.2, q.1), fun _ => rfl, fun _ => rfl⟩ _ _
            (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  rw [L, R]
  exact Finset.sum_congr rfl fun t _ => by rw [star t y' y w]

/-- **The images of the points of a code at a slot pass the reference through the line of the code**
(Lemmas 13.19 and 13.23): `m (γ ⊗ 1) = m (1 ⊗ γ) c_Dᴴ`, for the matrix `γ` whose column `x` is the
image `h x` of the point `x` and
the passage `c_D` of the reference through the line of the code. -/
def ImagesPass (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (line : Matrix (X × G) (G × X) ℂ) : Prop :=
  m * (Matrix.of (fun t x => h x t) ⊗ₖ (1 : Matrix G G ℂ)) =
    m * ((1 : Matrix G G ℂ) ⊗ₖ Matrix.of (fun t x => h x t)) * lineᴴ

/-- **The images move the reference through the line** (entrywise form of `ImagesPass`):
`L(h_x) = ∑_(u,x') R(h_x')(·, u) c_Dᴴ((u, x'), (x, ·))`. -/
theorem ImagesPass.leftMul_apply {m : Matrix G (G × G) ℂ} {h : X → G → ℂ} {line : Matrix (X × G) (G × X) ℂ}
    (hp : ImagesPass m h line) (x : X) (t w : G) :
    leftMulM m (h x) t w = ∑ u, ∑ x', rightMulM m (h x') t u * lineᴴ (u, x') (x, w) := by
  have e := congrFun (congrFun hp t) (x, w)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul] at e
  simp only [leftMulM, rightMulM, Matrix.of_apply]
  rw [e]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single u (fun i _ hi => by simp [hi]) (by simp)]
  simp only [↓reduceIte, one_mul]

variable [DecidableEq X]

/-- **The coaction of a natural reader passes the reference** (entrywise form of `PassReaderNatural` through the
inverse passages, for a Hermitian reader). -/
theorem PassReaderNatural.coaction_apply {ρ : X → Matrix Y Y ℂ} (hρ : ∀ x, (ρ x).IsHermitian)
    {pass : Matrix (Y × G) (G × Y) ℂ} {line : Matrix (X × G) (G × X) ℂ} (nat : PassReaderNatural pass line ρ)
    (u : G) (x : X) (y y' : Y) (w : G) :
    ∑ y₁, ρ x y y₁ * passᴴ (u, y₁) (y', w) =
      ∑ w₂, ∑ x₁, ∑ y₂, lineᴴ (u, x) (x₁, w₂) * passᴴ (w₂, y) (y₂, w) * ρ x₁ y₂ y' := by
  have n := congrFun (congrFun (nat w u x) y') y
  have herm : ∀ x (i j : Y), star (ρ x i j) = ρ x j i := fun x i j => by
    have := congrFun (congrFun (hρ x).eq j) i
    rwa [Matrix.conjTranspose_apply] at this
  have n' := congrArg star n
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock,
    star_sum, star_mul', herm, Finset.mul_sum] at n'
  simp only [Matrix.conjTranspose_apply]
  rw [show (∑ y₁, ρ x y y₁ * star (pass (y', w) (u, y₁))) = ∑ y₁, star (pass (y', w) (u, y₁)) * ρ x y y₁ from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, n']
  refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun y₂ _ => by ring

/-- **The opened reader of a natural action is a map of right modules** (Lemmas 13.23 and 13.19): when the images of
the points pass the reference through the line of the code and the reader is natural for the passages through the
letter and through the line, `∑ₓ R(h_x) ⊗ ρₓ` commutes with the right action through the inverse passage. -/
theorem actionReader_right_of_line (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (h : X → G → ℂ) (line : Matrix (X × G) (G × X) ℂ) (hp : ImagesPass m h line)
    (ρ : X → Matrix Y Y ℂ) (hρ : ∀ x, (ρ x).IsHermitian) (pass : Matrix (Y × G) (G × Y) ℂ)
    (nat : PassReaderNatural pass line ρ) :
    actionReader m h ρ * rightActThrough m passᴴ =
      rightActThrough m passᴴ * (actionReader m h ρ ⊗ₖ (1 : Matrix G G ℂ)) := by
  refine actionReader_right_of_star m hm h ρ _ fun t y y' w => ?_
  calc ∑ x, ∑ u, ∑ y₁, rightMulM m (h x) t u * ρ x y y₁ * passᴴ (u, y₁) (y', w)
      = ∑ x, ∑ u, rightMulM m (h x) t u *
          ∑ w₂, ∑ x₁, ∑ y₂, lineᴴ (u, x) (x₁, w₂) * passᴴ (w₂, y) (y₂, w) * ρ x₁ y₂ y' := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        rw [← nat.coaction_apply hρ u x y y' w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w₂, ∑ x₁, ∑ y₂, (∑ u, ∑ x, rightMulM m (h x) t u * lineᴴ (u, x) (x₁, w₂)) *
          (passᴴ (w₂, y) (y₂, w) * ρ x₁ y₂ y') := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1),
          fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← hp.leftMul_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k letters : ℕ} {dim : Fin letters → ℕ}
  {dual : Fin letters → Fin letters} {Fr : ResolvedFrame (SlotPerm slots) k}

/-- **The opened readers of the points** (Lemmas 13.23 and 13.19): the reader of the letter `a` at the slot `i` of its
sort is `∑ₓ R(h_(i,x)) ⊗ ρₓ`, for the points `pts a` of the code of its sort and the projections `rd a` of its
reader. -/
abbrev pointReaders (Fr : ResolvedFrame (SlotPerm slots) k) {letterSort : Fin letters → σ}
    (pts : ∀ a, SortPoints Fr (letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))) :
    (a : Fin letters) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin (dim a)) (Fin k × Fin (dim a)) ℂ :=
  fun a i => actionReader Fr.mul ((pts a).h i) (rd a).proj

/-- **The opened readers of the points are right linear** (Lemmas 13.23 and 13.19): for each letter `a` and each slot
`i` of its sort, `∑ₓ R(h_(i,x)) ⊗ ρₓ` commutes with the right action of the reference through the inverse passage of
`a`. -/
def PointReadersRight (Lt : ResolvedLetters Fr letters dim) {letterSort : Fin letters → σ}
    (pts : ∀ a, SortPoints Fr (letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))) : Prop :=
  ∀ a i, pointReaders Fr pts rd a i * rightActThrough Fr.mul (Lt.pass a)ᴴ =
    rightActThrough Fr.mul (Lt.pass a)ᴴ * (pointReaders Fr pts rd a i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))

/-- **The opened readers of the points are right linear on the datum of any inputs** (the right linearity
`ResolvedReadersRight` of the inputs with these readers). -/
theorem PointReadersRight.resolved {Lt : ResolvedLetters Fr letters dim}
    {I : ResolvedRecordInputs slots k letters dim dual} {pts : ∀ a, SortPoints Fr (I.letterSort a)}
    {rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))} (right : PointReadersRight Lt pts rd) :
    ResolvedReadersRight Lt I pts rd :=
  right

end SymPlGH.Even.Record
