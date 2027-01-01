module

public import SymPlGH.Evaluation.Structural.FlatAtoms

/-!
# Labels read modulo two: the separation argument

Let the colours of a wire be numbered by `ℤ/4` (`e : ι ≃ ZMod 4`), and let `P_a` be the minimal
projections of the commutant of the least expectation of the wire (`CodeAtoms`), flat in the sense
of the step "Absolute values" of Section 13.4 (`CodeAtoms.FlatInput`). Their adjacent four-leg
tensor is `t(u₀, u₁, u₂, u₃) = ∑_a P_a(u₀, u₁) P_a(u₂, u₃)` (`adjacentTensor`).

Call a four-leg tensor *bit-free* when it does not change if `2` is added to the colour of one leg
(`BitsFree`), and say that the colours modulo `2` at which it is not zero *separate* any two legs
(`SupportSeparates`). The parity property of a tensor is: if the colours modulo `2` of its support
separate any two legs, then it is bit-free (`ParityProperty`).

If the adjacent tensor of the atoms has the parity property, then
* `t(p, p, q, q) = 1 / s` and `t(p + 2, p, q, q) = 0`, so `t` is not bit-free and its support
  fails to separate two legs;
* hence the vacuum atom vanishes between colours of different parity (`vac_eq_zero_of_bit_ne`);
* so either there is one atom, the identity, or there are two, `(1 ± X²) / 2` for the translation
  `X` by one (`vac_eq_one_or_half`);
* and the span of the atoms lies in the span of the identity and of the translation by two
  (`code_le_span_translationTwo`): at most two labels, and if two, the cosets of `{0, 2}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EvenWeights

open Matrix SymPlGH.Evaluation.Structural
open scoped BigOperators

/-- The colour modulo `2`. -/
def colourBit (x : ZMod 4) : ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) x

/-- Two colours with the same bit modulo `2` are equal or differ by `2`. -/
theorem eq_or_eq_add_two_of_colourBit_eq (x y : ZMod 4) (h : colourBit x = colourBit y) :
    y = x ∨ y = x + 2 := by
  revert x y; decide

theorem add_two_ne (x : ZMod 4) : x + 2 ≠ x := by revert x; decide

theorem colourBit_add_two (x : ZMod 4) : colourBit (x + 2) = colourBit x := by revert x; decide

variable {ι : Type} (e : ι ≃ ZMod 4) {k : ℕ}

/-- The colours modulo `2` at which `f` is not zero separate any two of its legs. -/
def SupportSeparates (f : (Fin k → ι) → ℂ) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∃ u, f u ≠ 0 ∧ colourBit (e (u i)) ≠ colourBit (e (u j))

/-- Add `2` to the colour at the leg `i`. -/
def shiftLeg (u : Fin k → ι) (i : Fin k) : Fin k → ι :=
  Function.update u i (e.symm (e (u i) + 2))

/-- A tensor that does not depend on the bits `x₁` of its legs, writing each colour as
`x₀ + 2 x₁`. -/
def BitsFree (f : (Fin k → ι) → ℂ) : Prop := ∀ u i, f (shiftLeg e u i) = f u

/-- **The parity property** of a tensor: if the colours modulo `2` at which it is not zero
separate any two legs, it does not depend on the bits `x₁` of its legs. -/
def ParityProperty (f : (Fin k → ι) → ℂ) : Prop := SupportSeparates e f → BitsFree e f

/-- The translation by `2` on the colours: `X²` for the translation `X` by one. -/
def translationTwo : Matrix ι ι ℂ := Matrix.of fun x y => if e y = e x + 2 then 1 else 0

variable [Fintype ι] [DecidableEq ι]

/-- The adjacent four-leg tensor `∑_a P_a(u₀, u₁) P_a(u₂, u₃)` of a family of atoms. -/
def adjacentTensor (C : CodeAtoms ι) (u : Fin 4 → ι) : ℂ :=
  ∑ a, C.P a (u 0) (u 1) * C.P a (u 2) (u 3)

namespace Separation

variable {e} (C : CodeAtoms ι) (h : C.FlatInput)

/-- The colour `p + 2`. -/
abbrev up (p : ι) : ι := e.symm (e p + 2)

theorem up_ne (p : ι) : up (e := e) p ≠ p := by
  intro hp
  have := congrArg e hp
  rw [Equiv.apply_symm_apply] at this
  exact add_two_ne _ this

theorem s_ne_zero : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'

include h in
theorem tensor_pair (p q : ι) : adjacentTensor C ![p, p, q, q] = 1 / C.s := by
  unfold adjacentTensor
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [C.diag_eq h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := s_ne_zero C
  field_simp

include h in
theorem tensor_shift (p q : ι) : adjacentTensor C (shiftLeg e ![p, p, q, q] 0) = 0 := by
  unfold adjacentTensor shiftLeg
  simp only [Function.update_self, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne, Fin.reduceEq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, C.diag_eq h]
  rw [← Finset.sum_mul]
  have hsum : ∑ a, C.P a (up (e := e) p) p = 0 := by
    have t := congrFun (congrFun C.total (up (e := e) p)) p
    rw [Matrix.sum_apply] at t
    rw [t, Matrix.one_apply_ne (up_ne p)]
  rw [hsum, zero_mul]

include h in
/-- The adjacent tensor of flat atoms depends on the bit of its first leg. -/
theorem not_bitsFree [Nonempty ι] : ¬ BitsFree e (adjacentTensor C) := by
  intro free
  obtain ⟨p⟩ := ‹Nonempty ι›
  have t := free ![p, p, p, p] 0
  rw [tensor_shift C h, tensor_pair C h] at t
  exact one_div_ne_zero (s_ne_zero C) t.symm

theorem tensor_cross_ne_zero {p q : ι} (hpq : C.P C.vac p q ≠ 0) :
    adjacentTensor C ![p, q, q, p] ≠ 0 := by
  unfold adjacentTensor
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have term : ∀ a, C.P a p q * C.P a q p = ((Complex.normSq (C.P a p q) : ℝ) : ℂ) := by
    intro a
    have hq : C.P a q p = star (C.P a p q) := by
      have := congrFun (congrFun (C.herm a) q) p
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    rw [hq, Complex.star_def, Complex.mul_conj]
  simp only [term]
  rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  apply ne_of_gt
  calc (0 : ℝ) < Complex.normSq (C.P C.vac p q) := Complex.normSq_pos.mpr hpq
    _ ≤ ∑ a, Complex.normSq (C.P a p q) :=
      Finset.single_le_sum (f := fun a => Complex.normSq (C.P a p q))
        (fun a _ => Complex.normSq_nonneg _) (Finset.mem_univ C.vac)

include h in
/-- **The vacuum atom vanishes between colours of different parity**, if the adjacent tensor of
the atoms has the parity property. -/
theorem vac_eq_zero_of_bit_ne (par : ParityProperty e (adjacentTensor C)) {p q : ι}
    (hb : colourBit (e p) ≠ colourBit (e q)) : C.P C.vac p q = 0 := by
  have : Nonempty ι := ⟨p⟩
  by_contra hpq
  apply not_bitsFree C h
  apply par
  have h1 : adjacentTensor C ![p, p, q, q] ≠ 0 := by
    rw [tensor_pair C h]; exact one_div_ne_zero (s_ne_zero C)
  have h2 := tensor_cross_ne_zero C hpq
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨_, h1, by simpa using hb⟩
    | exact ⟨_, h1, by simpa using hb.symm⟩
    | exact ⟨_, h2, by simpa using hb⟩
    | exact ⟨_, h2, by simpa using hb.symm⟩

include h in
theorem vac_entry_cases (x y : ι) : C.P C.vac x y = 0 ∨ C.P C.vac x y = 1 / C.s := by
  have t := congrFun (congrFun (C.vacuum_schur h C.vac) x) y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul] at t
  have : C.P C.vac x y * (C.P C.vac x y - 1 / C.s) = 0 := by rw [mul_sub, t]; ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h0)

include h in
theorem vac_row (par : ParityProperty e (adjacentTensor C)) (x : ι) :
    1 / (C.s : ℂ) + C.P C.vac x (up (e := e) x) = 1 := by
  have u := congrFun C.unit x
  simp only [Matrix.mulVec, dotProduct, mul_one] at u
  rw [Fintype.sum_eq_add x (up (e := e) x) (up_ne x).symm] at u
  · rw [C.diag_eq h] at u; exact u
  · rintro y ⟨hx, hu⟩
    apply vac_eq_zero_of_bit_ne C h par
    intro hb
    rcases eq_or_eq_add_two_of_colourBit_eq _ _ hb with hy | hy
    · exact hx (e.injective hy)
    · exact hu (e.injective (by rw [hy, Equiv.apply_symm_apply]))

/-- The entries of the translation by two. -/
theorem translationTwo_apply (x y : ι) :
    translationTwo e x y = if y = up (e := e) x then 1 else 0 := by
  unfold translationTwo
  simp only [Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro hy; exact e.injective (by rw [hy, Equiv.apply_symm_apply])
  · intro hy; rw [hy, Equiv.apply_symm_apply]

include h in
/-- **One label or two cosets of `{0, 2}`**: the vacuum atom is the identity, or it is
`(1 + X²) / 2` and there are two atoms. -/
theorem vac_eq_one_or_half (par : ParityProperty e (adjacentTensor C)) :
    (C.s = 1 ∧ C.P C.vac = 1) ∨ (C.s = 2 ∧ C.P C.vac = (1 / 2 : ℂ) • (1 + translationTwo e)) := by
  have hs := s_ne_zero C
  have off : ∀ x y, y ≠ x → y ≠ up (e := e) x → C.P C.vac x y = 0 := by
    intro x y hx hu
    apply vac_eq_zero_of_bit_ne C h par
    intro hb
    rcases eq_or_eq_add_two_of_colourBit_eq _ _ hb with hy | hy
    · exact hx (e.injective hy)
    · exact hu (e.injective (by rw [hy, Equiv.apply_symm_apply]))
  let x₀ : ι := e.symm 0
  rcases vac_entry_cases C h x₀ (up (e := e) x₀) with c | c
  · -- one atom
    have r := vac_row C h par x₀
    rw [c, add_zero] at r
    have s1 : (C.s : ℂ) = 1 := by
      field_simp at r; exact r.symm
    have s1' : C.s = 1 := by exact_mod_cast s1
    refine Or.inl ⟨s1', ?_⟩
    ext x y
    by_cases hxy : y = x
    · subst hxy; rw [C.diag_eq h, s1, Matrix.one_apply_eq]; norm_num
    · rw [Matrix.one_apply_ne (Ne.symm hxy)]
      by_cases hu : y = up (e := e) x
      · have rx := vac_row C h par x
        rcases vac_entry_cases C h x (up (e := e) x) with c' | c'
        · rw [hu, c']
        · rw [c', s1] at rx; norm_num at rx
      · exact off x y hxy hu
  · -- two atoms
    have r := vac_row C h par x₀
    rw [c] at r
    have s2 : (C.s : ℂ) = 2 := by
      field_simp at r; linear_combination r.symm
    have s2' : C.s = 2 := by exact_mod_cast s2
    refine Or.inr ⟨s2', ?_⟩
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, translationTwo_apply, smul_eq_mul]
    by_cases hxy : y = x
    · subst hxy
      rw [C.diag_eq h, s2, Matrix.one_apply_eq, ite_eq_right (up_ne y).symm]; norm_num
    · rw [Matrix.one_apply_ne (Ne.symm hxy)]
      by_cases hu : y = up (e := e) x
      · rw [ite_eq_left hu, hu]
        have rx := vac_row C h par x
        rcases vac_entry_cases C h x (up (e := e) x) with c' | c'
        · rw [c', s2] at rx; norm_num at rx
        · rw [c', s2]; norm_num
      · rw [ite_eq_right hu, off x y hxy hu]; norm_num

include h in
/-- **Every atom is a combination of the identity and the translation by two.** -/
theorem atom_mem_span (par : ParityProperty e (adjacentTensor C)) (a : C.A) :
    ∃ c d : ℂ, C.P a = c • (1 : Matrix ι ι ℂ) + d • translationTwo e := by
  rcases vac_eq_one_or_half C h par with ⟨s1, v⟩ | ⟨s2, v⟩
  · have : a = C.vac := by
      have : Fintype.card C.A = 1 := s1
      exact Fintype.card_le_one_iff.mp this.le a C.vac
    subst this
    exact ⟨1, 0, by rw [v]; simp⟩
  · by_cases ha : a = C.vac
    · subst ha
      exact ⟨1 / 2, 1 / 2, by rw [v, smul_add]⟩
    · have third : ∀ b, b ≠ a ∧ b ≠ C.vac → C.P b = 0 := by
        rintro b ⟨hba, hbv⟩
        exfalso
        have hcard : ({a, C.vac, b} : Finset C.A).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ha, Ne.symm hba]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hbv]), Finset.card_singleton]
        have := Finset.card_le_univ ({a, C.vac, b} : Finset C.A)
        have hs : Fintype.card C.A = 2 := s2
        omega
      have t := C.total
      rw [Fintype.sum_eq_add a C.vac ha third, v] at t
      refine ⟨1 / 2, -(1 / 2), ?_⟩
      rw [eq_sub_of_add_eq t, smul_add]
      module

include h in
/-- **At most two labels, and if two, the cosets of `{0, 2}`** (Section 13.4,
Lemma 13.7): if the adjacent tensor of flat atoms has the parity property, their span lies in the
span of the identity and of the translation by two. -/
theorem code_le_span_translationTwo (par : ParityProperty e (adjacentTensor C)) :
    C.code ≤ Submodule.span ℂ {(1 : Matrix ι ι ℂ), translationTwo e} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, d, hcd⟩ := atom_mem_span C h par a
  rw [SetLike.mem_coe, hcd]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end Separation

end SymPlGH.Paper.EvenWeights
