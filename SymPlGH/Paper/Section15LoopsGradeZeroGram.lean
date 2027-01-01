module

public import SymPlGH.Paper.Section15LoopsDoubledProduct
public import SymPlGH.Paper.Section15GradeZeroNumberedProj
public import SymPlGH.Paper.Section15GradeZeroBentPasses
public import SymPlGH.Paper.Section15GradeZeroSortedStrings
public import SymPlGH.Paper.Section15GradeZeroProjection

@[expose] public section

/-!
# Section 15.12, Lemma 15.63 (Step 3): the Gram of the product on the grade-zero algebra

On the doubled wire, the string `[(b, false), (!b, false)]` with the product `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)`, the part of
grade zero `Q` of the string is `P₀ ⊗ P₀`, the product of the projections `P₀` of the two letters
(`gradeZeroProj_single`, `gradeZeroProj_loopWord`). With `s = s_b s_{!b}` the product of the numbers of the labels of
the two sides, `|Γ| = s`,

  `m (Q ⊗ 1) m* = s⁻¹ · 1`,   `m (Q ⊗ Q) m* = s⁻¹ Q`

(`loopMul_gram_left`, `loopMul_gram`): the passage `τ` carries `P₀` of either letter across
(`finePass_slide_passing`, `finePass_slide_passed`), and on the remaining letters the two identities are those of
Lemma 15.26. Hence the cup `𝔴 = (Q ⊗ 1) m* 𝟙` of the grade-zero algebra lies in `𝔅 ⊗ 𝔅`,
`𝔴 = (Q ⊗ Q) m* 𝟙`, and `m 𝔴 = s⁻¹ 𝟙` (`loopMul_cup_both`, `loopMul_cup`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The part of grade zero of one letter and of the doubled wire -/

/-- **The part of grade zero of one letter is `P₀`.** -/
theorem gradeZeroProj_single (b : Bool) (x y : stringWire d [(b, false)]) :
    gradeZeroProj d [(b, false)] x y = fineLabel d b (fineZero d b) x.1 y.1 := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hu := cutU_magic c b
  have h0 := cutU_zero c b
  have hcol : ∀ g, cutU c b g (d.root b) = if g = 0 then 1 else 0 := by
    intro g
    by_cases hg : g = 0
    · subst hg; rw [if_pos rfl]; exact h0
    · rw [if_neg hg]
      have e := hu.col_mul g 0 (d.root b)
      rw [h0, Matrix.mul_one, if_neg hg] at e
      exact e
  have hrow : ∀ x : Fin (fineCount d b), cutU c b 0 x = if x = d.root b then 1 else 0 := by
    intro x
    by_cases hx : x = d.root b
    · subst hx; rw [if_pos rfl]; exact h0
    · rw [if_neg hx]
      have e := hu.row_mul 0 x (d.root b)
      rw [h0, Matrix.mul_one] at e
      simpa [hx] using e
  have e := numbered_gradeZeroProj c b [false]
  have hL : sideString b [false] = [(b, false)] := rfl
  simp only [sideReadWord, gradeSumM, numLetter, Bool.false_eq_true, ↓reduceIte] at e
  have e2 : (∑ h : CutNum c b, (∑ x : Fin (fineCount d b), cutU c b h x ⊗ₖ placeRead d (sideString b [false]) 0 b x) *
      (cutU c b (0 - h) (d.root b) ⊗ₖ (1 : Matrix (stringWire d (sideString b [false]))
        (stringWire d (sideString b [false])) ℂ))) =
      (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ placeRead d (sideString b [false]) 0 b (d.root b) := by
    rw [Finset.sum_eq_single (0 : CutNum c b)]
    · rw [sub_zero, hcol 0, if_pos rfl, Matrix.one_kronecker_one, Matrix.mul_one]
      rw [Finset.sum_eq_single (d.root b)]
      · rw [h0]
      · intro x _ hx; rw [hrow x, if_neg hx, Matrix.zero_kronecker]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h _ hh
      rw [hcol (0 - h), if_neg (by intro h'; apply hh; rw [zero_sub, neg_eq_zero] at h'; exact h'),
        Matrix.zero_kronecker, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e2] at e
  have e3 := kron_one_cancel (cut_r_pos c) e
  have e4 : gradeZeroProj d [(b, false)] = placeRead d [(b, false)] 0 b (d.root b) := e3.symm
  rw [e4]
  show (letterRead d (b, false) b (d.root b) ⊗ₖ (1 : Matrix (stringWire d []) (stringWire d []) ℂ)) x y = _
  have hl : letterRead d (b, false) b (d.root b) = fineLabel d b (d.root b) := by cases b <;> rfl
  rw [hl]
  show fineLabel d b (d.root b) x.1 y.1 * (1 : Matrix (stringWire d []) (stringWire d []) ℂ) x.2 y.2 = _
  rw [Subsingleton.elim x.2 y.2, Matrix.one_apply_eq, mul_one]

/-- **The part of grade zero of the doubled wire is the product of the parts of its two letters.** -/
theorem gradeZeroProj_loopWord_split (b : Bool) :
    gradeZeroProj d (loopWord b) = (gradeZeroProj d [(b, false)] ⊗ₖ gradeZeroProj d [(!b, false)]).submatrix
      (appendSplit d [(b, false)] [(!b, false)]) (appendSplit d [(b, false)] [(!b, false)]) := by
  cases b
  · have hA : ∀ l ∈ [((false : Bool), false)], l.1 ≠ true := by simp
    have hB : ∀ l ∈ [((true : Bool), false)], l.1 ≠ false := by simp
    have hA' : ∀ l ∈ [((false : Bool), false)], l.1 ≠ !false := by simp
    show gradeZeroProj d ([(false, false)] ++ [(true, false)]) =
      (gradeZeroProj d [(false, false)] ⊗ₖ gradeZeroProj d [(true, false)]).submatrix
        (appendSplit d [(false, false)] [(true, false)]) (appendSplit d [(false, false)] [(true, false)])
    unfold gradeZeroProj
    rw [sideZeroProj_append_right false [(false, false)] [(true, false)] hB,
      sideZeroProj_append_left true [(true, false)] [(false, false)] hA,
      sideZeroProj_of_none true [(false, false)] hA, sideZeroProj_of_none false [(true, false)] hB,
      Matrix.mul_one, Matrix.one_mul]
    unfold leftMap
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · exact gradeZeroProj_sorted [(true, false)] [(false, false)] (by simp) (by simp)

/-- **The part of grade zero of the doubled wire is `P₀ ⊗ P₀`.** -/
theorem gradeZeroProj_loopWord (b : Bool) (z z' : stringWire d (loopWord b)) :
    gradeZeroProj d (loopWord b) z z' =
      fineLabel d b (fineZero d b) (loopPair d b z).1 (loopPair d b z').1 *
        fineLabel d (!b) (fineZero d (!b)) (loopPair d b z).2 (loopPair d b z').2 := by
  rw [gradeZeroProj_loopWord_split, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, gradeZeroProj_single,
    gradeZeroProj_single]
  rfl

/-! ### The passage carries `P₀` across -/

theorem secondLabel_root (p' p : Bool) :
    secondLabel d p' p (fineZero d p) = (1 : Matrix (fineWire d p') (fineWire d p') ℂ) ⊗ₖ fineLabel d p (fineZero d p) := by
  unfold secondLabel
  rw [Finset.sum_eq_single (fineZero d p)]
  · rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.strand_pass_root d p p' (fineZero d p), if_pos rfl,
      Matrix.conjTranspose_one]
  · intro y _ hy
    rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.strand_pass_root d p p' y, if_neg hy,
      Matrix.conjTranspose_zero, Matrix.zero_kronecker]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `τ (P₀ ⊗ 1) = (1 ⊗ P₀) τ`: the passing letter keeps `P₀`. -/
theorem finePass_slide_passing (b : Bool) :
    finePass d (!b) b * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ fineLabel d (!b) (fineZero d (!b))) * finePass d (!b) b := by
  rw [finePass_passing, secondLabel_root]

/-- `τ (1 ⊗ P₀) = (P₀ ⊗ 1) τ`: the passed letter keeps `P₀`. -/
theorem finePass_slide_passed (b : Bool) :
    finePass d (!b) b * ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ fineLabel d b (fineZero d b)) =
      (fineLabel d b (fineZero d b) ⊗ₖ (1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ)) * finePass d (!b) b := by
  rw [← secondLabel_root, finePass_passed]

/-! ### The Gram of the product -/

/-- The entries of `m M m*`. -/
theorem loopMul_sandwich (b : Bool)
    (M : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
      (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ) (z z' : stringWire d (loopWord b)) :
    (loopMul d b * M * (loopMul d b)ᴴ) z z' =
      ∑ a' : fineWire d (!b), ∑ c' : fineWire d b, ∑ a : fineWire d (!b), ∑ c : fineWire d b,
        finePass d (!b) b (loopPair d b z) (a, c) *
          M ((loopPair d b).symm ((loopPair d b z).1, a), (loopPair d b).symm (c, (loopPair d b z).2))
            ((loopPair d b).symm ((loopPair d b z').1, a'), (loopPair d b).symm (c', (loopPair d b z').2)) *
          starRingEnd ℂ (finePass d (!b) b (loopPair d b z') (a', c')) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Fintype.sum_prod_type, loopWire_sum,
    loopMul_apply, Equiv.apply_symm_apply, ite_and]
  simp [Finset.sum_ite_eq, mul_ite, ite_mul, star_ite]

theorem loopMul_sandwich_factor (b : Bool)
    (M : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
      (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ) (z z' : stringWire d (loopWord b)) (f : ℂ)
    (N : Matrix (fineWire d (!b) × fineWire d b) (fineWire d (!b) × fineWire d b) ℂ)
    (hM : ∀ a c a' c', M ((loopPair d b).symm ((loopPair d b z).1, a), (loopPair d b).symm (c, (loopPair d b z).2))
      ((loopPair d b).symm ((loopPair d b z').1, a'), (loopPair d b).symm (c', (loopPair d b z').2)) =
        f * N (a, c) (a', c')) :
    (loopMul d b * M * (loopMul d b)ᴴ) z z' =
      f * (finePass d (!b) b * N * (finePass d (!b) b)ᴴ) (loopPair d b z) (loopPair d b z') := by
  rw [loopMul_sandwich]
  simp only [hM]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [Complex.star_def]
  ring

theorem gradeZeroProj_isOrth' (L : List FineLetter) :
    gradeZeroProj d L * gradeZeroProj d L = gradeZeroProj d L ∧ (gradeZeroProj d L)ᴴ = gradeZeroProj d L :=
  ⟨gradeZeroProj_idem d L, gradeZeroProj_herm d L⟩

theorem fineLabel_root_sq (b : Bool) (x y : fineWire d b) :
    fineLabel d b (fineZero d b) x y * fineLabel d b (fineZero d b) x y =
      ((fineCount d b : ℕ) : ℂ)⁻¹ * fineLabel d b (fineZero d b) x y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hB, -, -, -, -⟩ := fine_projection d b
  have h := congrFun (congrFun hB x) y
  simp only [fineMul, Matrix.conjTranspose_conjTranspose, copy_sandwich_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  exact h

theorem finePass_unitary_right (b : Bool) : finePass d (!b) b * (finePass d (!b) b)ᴴ = 1 :=
  ((fine_passages d).1 (!b) b).2.2.1

/-- **`m (Q ⊗ 1) m* = s⁻¹`** on the doubled wire, `s = s_b s_{!b}`. -/
theorem loopMul_gram_left (b : Bool) :
    loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
        (loopMul d b)ᴴ = (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹ • 1 := by
  ext z z'
  have hslide : finePass d (!b) b * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      (finePass d (!b) b)ᴴ = (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ fineLabel d (!b) (fineZero d (!b)) := by
    rw [finePass_slide_passing, Matrix.mul_assoc, finePass_unitary_right, Matrix.mul_one]
  rw [loopMul_sandwich_factor d b _ z z'
    (fineLabel d b (fineZero d b) (loopPair d b z).1 (loopPair d b z').1 *
      (if (loopPair d b z).2 = (loopPair d b z').2 then 1 else 0))
    (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ))]
  · rw [hslide]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
    have hz : (z = z') ↔ loopPair d b z = loopPair d b z' := (loopPair d b).apply_eq_iff_eq.symm
    simp only [hz]
    generalize loopPair d b z = zp
    generalize loopPair d b z' = zp'
    obtain ⟨z₁, z₂⟩ := zp
    obtain ⟨z₁', z₂'⟩ := zp'
    dsimp only
    by_cases h1 : z₁ = z₁'
    · subst h1
      by_cases h2 : z₂ = z₂'
      · subst h2
        simp only [if_true, mul_one, fineLabel_diag']
        push_cast
        rw [mul_inv]
        ring
      · simp [h2]
    · simp [h1]
  · intro a c a' c'
    simp only [Matrix.kroneckerMap_apply, gradeZeroProj_loopWord, Equiv.apply_symm_apply, Matrix.one_apply]
    have hz : ((loopPair d b).symm (c, (loopPair d b z).2) = (loopPair d b).symm (c', (loopPair d b z').2)) ↔
        (c = c' ∧ (loopPair d b z).2 = (loopPair d b z').2) := by
      rw [(loopPair d b).symm.apply_eq_iff_eq, Prod.mk.injEq]
    simp only [hz, ite_and]
    split_ifs <;> ring

/-- **`m (Q ⊗ Q) m* = s⁻¹ Q`** on the doubled wire. -/
theorem loopMul_gram (b : Bool) :
    loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ =
      (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹ • gradeZeroProj d (loopWord b) := by
  ext z z'
  have hslide : finePass d (!b) b * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ fineLabel d b (fineZero d b)) *
      (finePass d (!b) b)ᴴ = fineLabel d b (fineZero d b) ⊗ₖ fineLabel d (!b) (fineZero d (!b)) := by
    have e : fineLabel d (!b) (fineZero d (!b)) ⊗ₖ fineLabel d b (fineZero d b) =
        (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ fineLabel d b (fineZero d b)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc finePass d (!b) b * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ fineLabel d b (fineZero d b)) * (finePass d (!b) b)ᴴ
        = (finePass d (!b) b * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ))) *
            ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ fineLabel d b (fineZero d b)) * (finePass d (!b) b)ᴴ := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ fineLabel d (!b) (fineZero d (!b))) *
            (finePass d (!b) b * ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ fineLabel d b (fineZero d b))) * (finePass d (!b) b)ᴴ := by
          rw [finePass_slide_passing]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ fineLabel d (!b) (fineZero d (!b))) *
            (fineLabel d b (fineZero d b) ⊗ₖ (1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ)) * (finePass d (!b) b * (finePass d (!b) b)ᴴ) := by
          rw [finePass_slide_passed]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [finePass_unitary_right, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [loopMul_sandwich_factor d b _ z z'
    (fineLabel d b (fineZero d b) (loopPair d b z).1 (loopPair d b z').1 *
      fineLabel d (!b) (fineZero d (!b)) (loopPair d b z).2 (loopPair d b z').2)
    (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ fineLabel d b (fineZero d b))]
  · rw [hslide]
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, gradeZeroProj_loopWord]
    have e1 := fineLabel_root_sq d b (loopPair d b z).1 (loopPair d b z').1
    have e2 := fineLabel_root_sq d (!b) (loopPair d b z).2 (loopPair d b z').2
    calc _ = (fineLabel d b (fineZero d b) (loopPair d b z).1 (loopPair d b z').1 *
          fineLabel d b (fineZero d b) (loopPair d b z).1 (loopPair d b z').1) *
        (fineLabel d (!b) (fineZero d (!b)) (loopPair d b z).2 (loopPair d b z').2 *
          fineLabel d (!b) (fineZero d (!b)) (loopPair d b z).2 (loopPair d b z').2) := by ring
      _ = _ := by rw [e1, e2]; push_cast; rw [mul_inv]; ring
  · intro a c a' c'
    simp only [Matrix.kroneckerMap_apply, gradeZeroProj_loopWord, Equiv.apply_symm_apply]
    ring

/-! ### The cup of the grade-zero algebra -/

/-- The vector `𝟙` of the doubled wire, as a column. -/
abbrev loopOnes (b : Bool) : Matrix (stringWire d (loopWord b)) Unit ℂ := Matrix.of fun _ _ => 1

theorem gradeZeroProj_loopOnes (b : Bool) : gradeZeroProj d (loopWord b) * loopOnes d b = loopOnes d b := by
  ext z ⟨⟩
  have h := congrFun (gradeZeroProj_ones d (loopWord b)) z
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

theorem loopKron_sub_right {A B : Type} [Fintype A] [Fintype B] (P : Matrix A A ℂ) (M N : Matrix B B ℂ) :
    P ⊗ₖ (M - N) = P ⊗ₖ M - P ⊗ₖ N := by
  ext x y
  simp [Matrix.kroneckerMap_apply, mul_sub]

/-- **The cup of the grade-zero algebra lies in `𝔅 ⊗ 𝔅`**: `(Q ⊗ Q) m* 𝟙 = (Q ⊗ 1) m* 𝟙`. -/
theorem loopMul_cup_both (b : Bool) :
    (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ * loopOnes d b =
      (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
        (loopMul d b)ᴴ * loopOnes d b := by
  set Q := gradeZeroProj d (loopWord b)
  set I1 := (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)
  have hQ := gradeZeroProj_isOrth' d (loopWord b)
  set E := Q ⊗ₖ (I1 - Q)
  have hE : Eᴴ * E = E := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.2, ←
      Matrix.mul_kronecker_mul, hQ.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.1, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
    congr 1
    abel
  have hmE : loopMul d b * E * (loopMul d b)ᴴ = (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹ • (I1 - Q) := by
    have e : E = Q ⊗ₖ I1 - Q ⊗ₖ Q := loopKron_sub_right Q I1 Q
    rw [e, Matrix.mul_sub, Matrix.sub_mul, loopMul_gram_left, loopMul_gram, smul_sub]
  set K := E * (loopMul d b)ᴴ * loopOnes d b
  have hK : Kᴴ * K = 0 := by
    have e1 : Kᴴ * K = (loopOnes d b)ᴴ * (loopMul d b * (Eᴴ * E) * (loopMul d b)ᴴ) * loopOnes d b := by
      simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e1, hE, hmE, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      gradeZeroProj_loopOnes, sub_self, Matrix.mul_zero, smul_zero]
  have hK0 : K = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hK
  have e2 : K = (Q ⊗ₖ I1) * (loopMul d b)ᴴ * loopOnes d b - (Q ⊗ₖ Q) * (loopMul d b)ᴴ * loopOnes d b := by
    simp only [K, E, loopKron_sub_right, Matrix.sub_mul]
  rw [e2, sub_eq_zero] at hK0
  exact hK0.symm

/-- **`m 𝔴 = s⁻¹ 𝟙`** for the cup `𝔴 = (Q ⊗ 1) m* 𝟙`. -/
theorem loopMul_cup (b : Bool) :
    loopMul d b * ((gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
        (loopMul d b)ᴴ * loopOnes d b) = (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹ • loopOnes d b := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, loopMul_gram_left, Matrix.smul_mul, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
