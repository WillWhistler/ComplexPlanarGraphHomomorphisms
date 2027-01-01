module

public import SymPlGH.Paper.Section15StepsLiftsBentWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, the step "a letter shifts the index", before the numbering is adjoined

Let `R` be a passage of the fine wire `D` of a side through a wire, natural for the product `μ` (its blocks are
projections with `B_{a x} B_{a z} = [x = z] B_{a x}`), and let the reader (15.reader) hold for a vector `E` of
the wire: `R (x ⊗ E) = Σ_γ Z_γ ⊗ P_γ x` for every `x`. Then passing a letter `x` through `Z_c` gives
`R (x ⊗ Z_c) = Σ_e Z_e ⊗ S_{c,e} x` with the matrices `S_{c,e} = n (P_e ⊙ P_cᵀ)`, `(S_{c,e})_{a j} =
n (P_e)_{a j} (P_c)_{j a}` (`shiftMat`), `n` the number with `(P_c)_{a a} = 1 / n` (the exposed rows).

* `pass_hadamard`: the passage of a product `x ⊙ y` is the passage of `y` followed by that of `x`, read at the
  same point of the letter;
* `pass_shift`: **the shift of the index by a letter**, `R (x ⊗ Z_c) = Σ_e Z_e ⊗ S_{c,e} x`;
* `matPass_shift`: the same for the passage `R` of the fine classes through the matrices of a wire that the fine
  classes pass, for every family `Z` of (15.reader).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

section Generic

variable {E D ι : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

/-- **The shift matrix** `S_{c,e} = n (P_e ⊙ P_cᵀ)`. -/
def shiftMat (P : ι → Matrix D D ℂ) (n : ℂ) (c e : ι) : Matrix D D ℂ :=
  Matrix.of fun a j => n * P e a j * P c j a

/-- **The passage of a product**: for a passage whose blocks satisfy `B_{a x} B_{a z} = [x = z] B_{a x}`,
`R (x ⊙ y ⊗ Y)` at the point `a` of the letter is `R (x ⊗ R (y ⊗ Y)(·, a))` there. -/
theorem pass_hadamard {R : Matrix (E × D) (D × E) ℂ}
    (hrow : ∀ a x z, passageBlock R a x * passageBlock R a z = if x = z then passageBlock R a x else 0)
    (x y : D → ℂ) (Y : E → ℂ) (p : E × D) :
    (R *ᵥ fun r => x r.1 * y r.1 * Y r.2) p =
      ∑ b, ∑ t, R p (b, t) * x b * (R *ᵥ fun r => y r.1 * Y r.2) (t, p.2) := by
  obtain ⟨t', a⟩ := p
  have hb : ∀ b b' t s, R (t', a) (b, t) * R (t, a) (b', s) =
      passageBlock R a b t' t * passageBlock R a b' t s := fun _ _ _ _ => rfl
  have key : ∀ b b' s, ∑ t, R (t', a) (b, t) * R (t, a) (b', s) =
      if b = b' then R (t', a) (b, s) else 0 := by
    intro b b' s
    have h := congrFun (congrFun (hrow a b b') t') s
    simp only [Matrix.mul_apply] at h
    simp only [hb, h]
    split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  symm
  calc ∑ b, ∑ t, R (t', a) (b, t) * x b * ∑ b', ∑ s, R (t, a) (b', s) * (y b' * Y s)
      = ∑ b, ∑ b', ∑ s, (∑ t, R (t', a) (b, t) * R (t, a) (b', s)) * (x b * y b' * Y s) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ b, ∑ s, R (t', a) (b, s) * (x b * y b * Y s) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [key, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
        ring

theorem pass_sum_aux (R : Matrix (E × D) (D × E) ℂ) (x : D → ℂ) (Z : ι → E → ℂ) (w : ι → ℂ) (t' : E) (a : D) :
    ∑ b, ∑ t, R (t', a) (b, t) * x b * (∑ γ, Z γ t * w γ) =
      ∑ γ, w γ * (R *ᵥ fun r => x r.1 * Z γ r.2) (t', a) := by
  calc ∑ b, ∑ t, R (t', a) (b, t) * x b * (∑ γ, Z γ t * w γ)
      = ∑ b, ∑ t, ∑ γ, R (t', a) (b, t) * x b * (Z γ t * w γ) := by simp only [Finset.mul_sum]
    _ = ∑ b, ∑ γ, ∑ t, R (t', a) (b, t) * x b * (Z γ t * w γ) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ γ, ∑ b, ∑ t, R (t', a) (b, t) * x b * (Z γ t * w γ) := Finset.sum_comm
    _ = _ := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
        ring

/-- **A letter shifts the index** (proof of Lemma 15.31): if `R (x ⊗ E) = Σ_γ Z_γ ⊗ P_γ x` for every `x`, with
self-adjoint orthogonal projections `P_γ` of diagonal `1 / n`, then `R (x ⊗ Z_c) = Σ_e Z_e ⊗ S_{c,e} x`. -/
theorem pass_shift {R : Matrix (E × D) (D × E) ℂ}
    (hrow : ∀ a x z, passageBlock R a x * passageBlock R a z = if x = z then passageBlock R a x else 0)
    {P : ι → Matrix D D ℂ} (herm : ∀ c, (P c)ᴴ = P c) (orth : ∀ c c', P c * P c' = if c = c' then P c else 0)
    {n : ℂ} (hn : n ≠ 0) (diag : ∀ c a, P c a a = n⁻¹)
    {Z : ι → E → ℂ} {Ev : E → ℂ}
    (reader : ∀ x : D → ℂ, R *ᵥ (fun r => x r.1 * Ev r.2) = fun p => ∑ γ, Z γ p.1 * (P γ *ᵥ x) p.2)
    (c : ι) (x : D → ℂ) :
    R *ᵥ (fun r => x r.1 * Z c r.2) = fun p => ∑ e, Z e p.1 * (shiftMat P n c e *ᵥ x) p.2 := by
  funext ⟨t', a⟩
  set A : ι → E × D → ℂ := fun γ => R *ᵥ (fun r => x r.1 * Z γ r.2) with hA
  -- the product law at `y`, read at `(t', a)`
  have prod : ∀ y : D → ℂ, ∑ e, Z e t' * (P e *ᵥ fun j => x j * y j) a = ∑ γ, (P γ *ᵥ y) a * A γ (t', a) := by
    intro y
    calc ∑ e, Z e t' * (P e *ᵥ fun j => x j * y j) a
        = (R *ᵥ fun r => x r.1 * y r.1 * Ev r.2) (t', a) := (congrFun (reader (fun j => x j * y j)) (t', a)).symm
      _ = ∑ b, ∑ t, R (t', a) (b, t) * x b * (R *ᵥ fun r => y r.1 * Ev r.2) (t, a) := pass_hadamard hrow x y Ev (t', a)
      _ = _ := by
        rw [reader y]
        exact pass_sum_aux R x Z (fun γ => (P γ *ᵥ y) a) t' a
  -- at the columns of `P_c`
  have col : ∀ k, ∑ e, Z e t' * (P e *ᵥ fun j => x j * P c j k) a = P c a k * A c (t', a) := by
    intro k
    rw [prod (fun j => P c j k)]
    have hPy : ∀ γ, (P γ *ᵥ fun j => P c j k) a = if γ = c then P c a k else 0 := by
      intro γ
      have := congrFun (congrFun (orth γ c) a) k
      rw [Matrix.mul_apply] at this
      simp only [Matrix.mulVec, dotProduct]
      rw [this]
      split_ifs with h
      · subst h; rfl
      · rfl
    simp only [hPy, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have gram : ∀ j, ∑ k, P c j k * star (P c a k) = P c j a := by
    intro j
    have h1 := congrFun (congrFun (orth c c) j) a
    rw [if_pos rfl] at h1
    rw [← h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := congrFun (congrFun (herm c) k) a
    rw [Matrix.conjTranspose_apply] at h2
    rw [h2]
  have gram_a : ∑ k, P c a k * star (P c a k) = n⁻¹ := by rw [gram a, diag]
  have main : n⁻¹ * A c (t', a) = ∑ e, Z e t' * ∑ j, P e a j * x j * P c j a := by
    calc n⁻¹ * A c (t', a) = ∑ k, star (P c a k) * (P c a k * A c (t', a)) := by
          rw [← gram_a, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, star (P c a k) * ∑ e, Z e t' * (P e *ᵥ fun j => x j * P c j k) a := by
          simp only [col]
      _ = ∑ e, Z e t' * ∑ j, P e a j * x j * ∑ k, P c j k * star (P c a k) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = _ := by simp only [gram]
  have e1 : A c (t', a) = n * (n⁻¹ * A c (t', a)) := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  change A c (t', a) = _
  rw [e1, main, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [shiftMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The diagonal of `Δ^* (M ⊗ 1) Δ` is the diagonal of `M`. -/
theorem copy_conj_kron_diag (M : Matrix D D ℂ) (a : D) :
    ((copyMatrix D)ᴴ * (M ⊗ₖ (1 : Matrix D D ℂ)) * copyMatrix D) a a = M a a := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyMatrix, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [ite_and]

end Generic

/-! ### The passage of the fine classes through the matrices of a wire -/

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

/-- **A letter shifts the index**, for the passage `R` of the fine classes through the matrices of a wire that
the fine classes pass: for every family `Z` with (15.reader) for `E_v`,
`R (x ⊗ Z_c) = Σ_e Z_e ⊗ S_{c,e} x`, `S_{c,e} = s (P_e ⊙ P_cᵀ)`, `s` the number of the labels. -/
theorem matPass_shift (W : FinePassedWire d) (b : Bool) {v : W.Tw → ℂ}
    {Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ)}
    (reader : ∀ x : fineWire d b → ℂ, W.matPass b *ᵥ (fun r => x r.1 * W.lineProj v r.2.1 r.2.2) =
      fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2)
    (c : Fin (fineCount d b)) (x : fineWire d b → ℂ) :
    W.matPass b *ᵥ (fun r => x r.1 * Z c r.2) =
      fun p => ∑ e, Z e p.1 * (shiftMat (fineLabel d b) (fineCount d b : ℂ) c e *ᵥ x) p.2 := by
  have blocks := SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (W.matPass_isPassage b)
  have phys := d.physicalFusionInputs b
  have hn : (fineCount d b : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos (d.root b)).ne'
  have herm : ∀ c, (fineLabel d b c)ᴴ = fineLabel d b c := fun c => phys.herm c
  have orth : ∀ c c', fineLabel d b c * fineLabel d b c' = if c = c' then fineLabel d b c else 0 :=
    fun c c' => phys.mul c c'
  have diag : ∀ c a, fineLabel d b c a a = (fineCount d b : ℂ)⁻¹ := by
    intro c a
    have h := congrFun (congrFun (phys.exposedL c) a) a
    rw [copy_conj_kron_diag] at h
    show (d.D b).codeAtom c a a = _
    rw [h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact pass_shift (Ev := fun p => W.lineProj v p.1 p.2) blocks.rowProduct herm orth hn diag reader c x

end SymPlGH.Paper.Section15Steps
