module

public import SymPlGH.Paper.Section15ConjWays
public import SymPlGH.Paper.Section15LoopsGradeZeroGram
public import SymPlGH.Paper.Section15LoopsEndCutForm

/-!
# Conjugation fixes the passages of `P₀` and the projection of the loops

From (15.conjpass) for strings of one letter: the passage `u` of Step 1 of a fine class through a fine wire, with
the projection `P₀` of grade zero on the passing letter, is fixed by conjugation, `ū (P₀ ⊗ 1) = u (P₀ ⊗ 1)`;
for two different sides also with `P₀` on the passed letter, `ū (1 ⊗ P₀) = u (1 ⊗ P₀)`. Hence the maps `λ`,
`𝔴` and `B` of Step 4 (Lemma 15.66) agree with those built from the conjugate passages, and the projection `Λ`
of the loops is fixed by conjugation: the conjugate of the loop space is the loop space of the conjugate
product, which is the same.

* `stringCrossOf_single`: the passage of a one-letter string through a one-letter string;
* **`finePass_conj_zero_left`**, **`finePass_conj_zero_right`**;
* `loopLamOf_conj`, `loopRightOf_conj`, **`loopProj_entryConj`**: `entryConj (loopProj d b) = loopProj d b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- The passage of a one-letter string through a one-letter string is the passage of the two letters. -/
theorem stringCrossOf_single (fp : PassFamily d) (c b : Bool) (t t' : stringWire d [(b, false)])
    (x x' : stringWire d [(c, false)]) :
    stringCrossOf d fp [(c, false)] [(b, false)] (t, x) (x', t') = fp c b (t.1, x.1) (x'.1, t'.1) := by
  show ∑ w, passageBlock (carrierString d (fun j => fp c j) [(b, false)]) x.1 x'.1 t w *
      passageBlock (stringPass d (fun b' => carrierString d (fun j => fp b' j) [(b, false)]) []) x.2 x'.2 w t' =
    _
  simp only [passageBlock, stringPass, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single t' (fun w _ hw => ite_eq_right hw) (fun h => absurd (Finset.mem_univ _) h),
    ite_eq_left rfl]
  show successiveCarrierPassage (fp c b) (emptyStrandPass (fineWire d c)) ((t.1, t.2), x.1) (x'.1, (t'.1, t'.2)) = _
  refine (SymPlGH.CopyPartition.successiveCarrierPassage_apply (fp c b) (emptyStrandPass (fineWire d c))
    t.1 t.2 x.1 x'.1 t'.1 t'.2).trans ?_
  simp [emptyStrandPass]

theorem sum_single_wire (c : Bool) (f : fineWire d c → ℂ) :
    ∑ p : stringWire d [(c, false)], f p.1 = ∑ a, f a := by
  show ∑ p : fineWire d c × Unit, f p.1 = _
  simp [Fintype.sum_prod_type]

/-- The entries of `M (P ⊗ 1)` on a one-letter string. -/
theorem single_mul_gradeZero_apply (c b : Bool)
    (M : Matrix (stringWire d [(b, false)] × stringWire d [(c, false)]) (stringWire d [(c, false)] × stringWire d [(b, false)]) ℂ)
    (t t' : stringWire d [(b, false)]) (x y : stringWire d [(c, false)]) :
    (M * (gradeZeroProj d [(c, false)] ⊗ₖ (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)))
        (t, x) (y, t') = ∑ p : stringWire d [(c, false)], M (t, x) (p, t') * fineLabel d c (fineZero d c) p.1 y.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single t' (fun w _ hw => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  exact congrArg _ (gradeZeroProj_single d c p y)

/-- **The passage of Step 1 with `P₀` on the passing letter is fixed by conjugation**: `ū (P₀ ⊗ 1) = u (P₀ ⊗ 1)`
for the passage `u` of the fine class `c` through the fine wire `F_b` ((15.conjpass) for one letter). -/
theorem finePass_conj_zero_left (c b : Bool) :
    (finePass d c b).map (starRingEnd ℂ) *
        (fineLabel d c (fineZero d c) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
      finePass d c b * (fineLabel d c (fineZero d c) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) := by
  ext ⟨t, x⟩ ⟨y, t'⟩
  have h0 := congrFun (congrFun (stringCrossOf_conj_gradeZero d [(c, false)] [(b, false)])
    (((t, ()) : stringWire d [(b, false)]), ((x, ()) : stringWire d [(c, false)])))
    (((y, ()) : stringWire d [(c, false)]), ((t', ()) : stringWire d [(b, false)]))
  have h := (single_mul_gradeZero_apply d c b _ ((t, ()) : stringWire d [(b, false)])
    ((t', ()) : stringWire d [(b, false)]) ((x, ()) : stringWire d [(c, false)])
    ((y, ()) : stringWire d [(c, false)])).symm.trans (h0.trans (single_mul_gradeZero_apply d c b _ _ _ _ _))
  have h' : ∑ a, star (finePass d c b (t, x) (a, t')) * fineLabel d c (fineZero d c) a y =
      ∑ a, finePass d c b (t, x) (a, t') * fineLabel d c (fineZero d c) a y := by
    rw [← sum_single_wire d c (fun a => star (finePass d c b (t, x) (a, t')) * fineLabel d c (fineZero d c) a y),
      ← sum_single_wire d c (fun a => finePass d c b (t, x) (a, t') * fineLabel d c (fineZero d c) a y)]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (h.trans (Finset.sum_congr rfl fun p _ => ?_))
    · exact congrArg (· * _) (stringCrossOf_single d (PassFamily.conj d fun i j => finePass d i j) c b
        ((t, ()) : stringWire d [(b, false)]) ((t', ()) : stringWire d [(b, false)])
        ((x, ()) : stringWire d [(c, false)]) p).symm
    · exact congrArg (· * _) (stringCrossOf_single d (fun i j => finePass d i j) c b
        ((t, ()) : stringWire d [(b, false)]) ((t', ()) : stringWire d [(b, false)])
        ((x, ()) : stringWire d [(c, false)]) p)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.map_apply, starRingEnd_apply]
  exact h'

theorem fineLabel_zero_map_conj (b : Bool) :
    (fineLabel d b (fineZero d b)).map χ = fineLabel d b (fineZero d b) := by
  rw [fineLabel_map_conj, gσ_zero]

theorem fineLabel_zero_herm (b : Bool) : (fineLabel d b (fineZero d b))ᴴ = fineLabel d b (fineZero d b) :=
  ((d.D b).codeAtom_hermitian _).eq

/-- For two different sides the passage of Step 1 is the adjoint of the opposite one. -/
theorem finePass_eq_adj (i j : Bool) (h : i ≠ j) : finePass d i j = (finePass d j i)ᴴ := by
  have hA : (finePass d j i)ᴴ * finePass d j i = 1 := ((fine_passages d).1 j i).2.1
  have hAB : finePass d j i * finePass d i j = 1 := by
    cases i <;> cases j
    · exact absurd rfl h
    · exact (fine_passages d).2.2.1
    · exact (fine_passages d).2.2.2
    · exact absurd rfl h
  calc finePass d i j = (finePass d j i)ᴴ * finePass d j i * finePass d i j := by rw [hA, Matrix.one_mul]
    _ = (finePass d j i)ᴴ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]

/-- **The passage of Step 1 between two different sides with `P₀` on the passed letter is fixed by conjugation**:
`ū (1 ⊗ P₀) = u (1 ⊗ P₀)`. -/
theorem finePass_conj_zero_right (i j : Bool) (h : i ≠ j) :
    (finePass d i j).map (starRingEnd ℂ) *
        ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ fineLabel d j (fineZero d j)) =
      finePass d i j * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ fineLabel d j (fineZero d j)) := by
  set P := (1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ fineLabel d j (fineZero d j) with hP
  have hPh : Pᴴ = P := by rw [hP, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, fineLabel_zero_herm]
  have hPr : P.map χ = P := by rw [hP, kron_map_conj, one_map_conj, fineLabel_zero_map_conj]
  have pass : P * finePass d j i = finePass d j i *
      (fineLabel d j (fineZero d j) ⊗ₖ (1 : Matrix (fineWire d i) (fineWire d i) ℂ)) := by
    rw [finePass_passing, secondLabel_root]
  have hz := finePass_conj_zero_left d j i
  rw [finePass_eq_adj d i j h, conjTranspose_map_conj]
  calc ((finePass d j i).map χ)ᴴ * P = (Pᴴ * (finePass d j i).map χ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = ((P * finePass d j i).map χ)ᴴ := by rw [hPh, Matrix.map_mul, hPr]
    _ = (P * finePass d j i)ᴴ := by rw [pass, Matrix.map_mul, kron_map_conj, one_map_conj,
          fineLabel_zero_map_conj, hz]
    _ = (finePass d j i)ᴴ * P := by rw [Matrix.conjTranspose_mul, hPh]

/-! ### The maps of Step 4 under conjugation -/

section Loops

variable (b : Bool)

local notation "Q" => gradeZeroProj d (loopWord b)
local notation "I1" => (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)
local notation "lp" => loopPair d b

/-- The entries of `m (Q ⊗ 1)`, for the product built from a passage `τ`. -/
theorem loopMulOf_mul_left_apply
    (τ : Matrix (fineWire d b × fineWire d (!b)) (fineWire d (!b) × fineWire d b) ℂ)
    (z p₁ p₂ : stringWire d (loopWord b)) :
    (loopMulOf d b τ * (Q ⊗ₖ I1)) z (p₁, p₂) =
      if (lp z).2 = (lp p₂).2 then fineLabel d b (fineZero d b) (lp z).1 (lp p₁).1 *
        (τ * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)))
          (lp z) ((lp p₁).2, (lp p₂).1) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have e1 : ∀ p : stringWire d (loopWord b), ∑ p' : stringWire d (loopWord b),
      loopMulOf d b τ z (p, p') * (Q ⊗ₖ I1) (p, p') (p₁, p₂) = loopMulOf d b τ z (p, p₂) * Q p p₁ := by
    intro p
    rw [Finset.sum_eq_single p₂ (fun w _ hw => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  simp only [e1]
  rw [loopWire_sum]
  simp only [gradeZeroProj_loopWord, loopMulOf, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  generalize lp z = zp
  generalize lp p₁ = pp₁
  generalize lp p₂ = pp₂
  obtain ⟨z₁, z₂⟩ := zp
  obtain ⟨i, j⟩ := pp₁
  obtain ⟨k, l⟩ := pp₂
  dsimp only
  simp only [ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single z₁ (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
  simp only [ite_true]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  · simp

/-- The entries of `m (1 ⊗ Q)`, for the product built from a passage `τ`. -/
theorem loopMulOf_mul_right_apply
    (τ : Matrix (fineWire d b × fineWire d (!b)) (fineWire d (!b) × fineWire d b) ℂ)
    (z p₁ p₂ : stringWire d (loopWord b)) :
    (loopMulOf d b τ * (I1 ⊗ₖ Q)) z (p₁, p₂) =
      if (lp z).1 = (lp p₁).1 then fineLabel d (!b) (fineZero d (!b)) (lp z).2 (lp p₂).2 *
        (τ * ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ fineLabel d b (fineZero d b)))
          (lp z) ((lp p₁).2, (lp p₂).1) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p₁
    (fun w _ hw => Finset.sum_eq_zero fun p' _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  rw [loopWire_sum]
  simp only [gradeZeroProj_loopWord, loopMulOf, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  generalize lp z = zp
  generalize lp p₁ = pp₁
  generalize lp p₂ = pp₂
  obtain ⟨z₁, z₂⟩ := zp
  obtain ⟨i, j⟩ := pp₁
  obtain ⟨k, l⟩ := pp₂
  dsimp only
  simp only [ite_and, ite_mul, zero_mul]
  split_ifs with h
  · simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp

theorem loopLamOf_conj :
    loopLamOf d (PassFamily.conj d fun i j => finePass d i j) b Q = loopLamOf d (fun i j => finePass d i j) b Q := by
  ext z ⟨p₁, p₂⟩
  simp only [loopLamOf]
  rw [loopMulOf_mul_left_apply, loopMulOf_mul_left_apply]
  have h := finePass_conj_zero_left d (!b) b
  simp only [PassFamily.conj]
  change _ = if (lp z).2 = (lp p₂).2 then fineLabel d b (fineZero d b) (lp z).1 (lp p₁).1 *
    (finePass d (!b) b * (fineLabel d (!b) (fineZero d (!b)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)))
      (lp z) ((lp p₁).2, (lp p₂).1) else 0
  rw [← h]
  rfl

theorem loopMulOf_conj_mul_right :
    loopMulOf d b (entryConj (finePass d (!b) b)) * (I1 ⊗ₖ Q) = loopMulOf d b (finePass d (!b) b) * (I1 ⊗ₖ Q) := by
  ext z ⟨p₁, p₂⟩
  rw [loopMulOf_mul_right_apply, loopMulOf_mul_right_apply]
  have h := finePass_conj_zero_right d (!b) b (Bool.not_ne_self b)
  change (if (lp z).1 = (lp p₁).1 then fineLabel d (!b) (fineZero d (!b)) (lp z).2 (lp p₂).2 *
    ((finePass d (!b) b).map (starRingEnd ℂ) *
      ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ fineLabel d b (fineZero d b)))
        (lp z) ((lp p₁).2, (lp p₂).1) else 0) = _
  rw [h]

/-- The second leg of the cup of the grade-zero algebra is of grade zero. -/
theorem loopCup_right (k₁ k₂ : stringWire d (loopWord b)) :
    ∑ y, Q k₂ y * loopCup d b (k₁, y) = loopCup d b (k₁, k₂) := by
  have hQ := gradeZeroProj_isOrth' d (loopWord b)
  simp only [loopCup_eq]
  have e : (I1 ⊗ₖ Q) * ((Q ⊗ₖ Q) * (loopMul d b)ᴴ * loopOnes d b) = (Q ⊗ₖ Q) * (loopMul d b)ᴴ * loopOnes d b := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ.1, Matrix.one_mul]
  have e2 := congrFun (congrFun e (k₁, k₂)) ()
  rw [← e2, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k₁
    (fun w _ hw => Finset.sum_eq_zero fun y _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw)])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

theorem loopRightMulOf_conj_gradeZero :
    loopRightMulOf d (PassFamily.conj d fun i j => finePass d i j) b * (Q ⊗ₖ I1) =
      loopRightMulOf d (fun i j => finePass d i j) b * (Q ⊗ₖ I1) := by
  have hK : KeepsPart Q (stringCrossOf d (fun i j => finePass d i j) (loopWord b) (loopWord b)) :=
    keeps_gradeZero (stringWireA d (loopWord b)) (loopWord b) (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _))
      (stringOnes_ne d (loopWord b)) (fun l _ => stringWireA_ones d (loopWord b) l.1)
  have hc := stringCrossOf_conj_gradeZero d (loopWord b) (loopWord b)
  unfold loopRightMulOf
  rw [Matrix.mul_assoc, hc, hK, ← Matrix.mul_assoc]
  change loopMulOf d b (entryConj (finePass d (!b) b)) * (I1 ⊗ₖ Q) * _ = _
  rw [loopMulOf_conj_mul_right, Matrix.mul_assoc, ← hK, ← Matrix.mul_assoc]

theorem loopRightOf_conj :
    loopRightOf d (PassFamily.conj d fun i j => finePass d i j) b Q = loopRightOf d (fun i j => finePass d i j) b Q := by
  have hcup : loopCupOf d (PassFamily.conj d fun i j => finePass d i j) b Q = loopCup d b := by
    unfold loopCupOf
    rw [loopLamOf_conj]
    rfl
  have hR := loopRightMulOf_conj_gradeZero d b
  have red : ∀ (fp : PassFamily d) (k : stringWire d (loopWord b) × stringWire d (loopWord b))
      (x : stringWire d (loopWord b)),
      ∑ y, loopCup d b (k.1, y) * loopRightMulOf d fp b k.2 (y, x) =
        ∑ y', loopCup d b (k.1, y') * (loopRightMulOf d fp b * (Q ⊗ₖ I1)) k.2 (y', x) := by
    intro fp k x
    calc ∑ y, loopCup d b (k.1, y) * loopRightMulOf d fp b k.2 (y, x)
        = ∑ y, (∑ y', Q y y' * loopCup d b (k.1, y')) * loopRightMulOf d fp b k.2 (y, x) := by
          simp only [loopCup_right]
      _ = ∑ y', loopCup d b (k.1, y') * ∑ y, loopRightMulOf d fp b k.2 (y, x) * Q y y' := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun y' _ => ?_
          congr 1
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single x (fun w _ hw => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw])
            (fun h => absurd (Finset.mem_univ _) h)]
          rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  ext k x
  simp only [loopRightOf, Matrix.of_apply, hcup]
  change ∑ y, loopCup d b (k.1, y) * loopRightMulOf d (PassFamily.conj d fun i j => finePass d i j) b k.2 (y, x) =
    ∑ y, loopCup d b (k.1, y) * loopRightMulOf d (fun i j => finePass d i j) b k.2 (y, x)
  rw [red, red, hR]

/-- **Conjugation fixes the projection `Λ` of the loops** (Lemma 15.66): the conjugate of the loop space is the
loop space of the conjugate product, which is the same. -/
theorem loopProj_entryConj : entryConj (loopProj d b) = loopProj d b := by
  rw [loopProj_eq_loopProjOf, entryConj_loopProjOf]
  have hQ : entryConj (gradeZeroProj d (loopWord b)) = gradeZeroProj d (loopWord b) := gradeZeroProj_map_conj d _
  rw [hQ]
  unfold loopProjOf
  rw [loopLamOf_conj, loopRightOf_conj]

end Loops

end SymPlGH.Paper.Section15Steps
