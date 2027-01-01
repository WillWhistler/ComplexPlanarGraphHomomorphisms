module

public import SymPlGH.Even.Record.ResolvedDatum

/-!
# The genuine cups and caps of letters whose duals are the mates

Theorem 14.1 (the genuine mate of a passage is the passage through the dual
letter that makes the cups natural), Lemma 14.24, (cups and caps of the record datum, Section 15),
Lemma 13.19 (the passages are unitary).

For passages `c_a` of a resolved frame through letters whose duals are the mates (`ResolvedLetters.Mates`: the
passage through the dual letter is the conjugate of the passage through the letter, input and output exchanged),
unitarity of the passage through the dual letter is the identity of the passage through the letter read with its
input and output letters crossed (`ResolvedLetters.sum_pass_mate`, `sum_pass_mate_cap`). The genuine cups and caps of
the letters (the identity of each letter with its dual) are then natural for the passages
(`ResolvedLetters.cup_natural_apply`, `cap_natural_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

/-- The word cup of a two-letter word, as a sum over the middle index. -/
theorem wordC_pair_apply {m : ℕ} {dim : Fin m → ℕ} {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
    (c : ∀ a, Matrix (Fin (dim a) × Λ') (Λ' × Fin (dim a)) ℂ) (a b : Fin m) (y₁ : Fin (dim a))
    (y₂ : Fin (dim b)) (v u : Λ') (z₁ : Fin (dim a)) (z₂ : Fin (dim b)) :
    wordC c [a, b] ((y₁, (y₂, ())), v) (u, (z₁, (z₂, ()))) = ∑ t, c a (y₁, t) (u, z₁) * c b (y₂, v) (t, z₂) := by
  show (∑ t, c a (y₁, t) (u, z₁) * ∑ t', c b (y₂, t') (t, z₂) * (if v = t' then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {letters : ℕ} {dim : Fin letters → ℕ} (dual : Fin letters → Fin letters)
  (hdim : ∀ a, dim (dual a) = dim a)

/-- **The genuine cups** of the letters with their duals (Section 15): the identity of each letter with its dual. -/
def GenuineCupsOf (cup : (a : Fin letters) → Matrix (WordIdx dim [a, dual a]) (WordIdx dim []) ℂ) : Prop :=
  ∀ a (y₁ : Fin (dim a)) (y₂ : Fin (dim (dual a))),
    cup a (y₁, (y₂, ())) () = if finCongr (hdim a) y₂ = y₁ then 1 else 0

/-- **The genuine caps** of the duals with the letters (Section 15). -/
def GenuineCapsOf (cap : (a : Fin letters) → Matrix (WordIdx dim []) (WordIdx dim [dual a, a]) ℂ) : Prop :=
  ∀ a (z' : Fin (dim (dual a))) (z : Fin (dim a)),
    cap a () (z', (z, ())) = if finCongr (hdim a) z' = z then 1 else 0

end SymPlGH.Even.Record

namespace SymPlGH.Evaluation.Frames.ResolvedLetters

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open scoped Matrix Kronecker

variable {letters : ℕ} {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters}
  {hdim : ∀ a, dim (dual a) = dim a}
variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} {Fr : ResolvedFrame Γ k}
  (Lt : ResolvedLetters Fr letters dim)

/-- **The passage through a letter read from the passage through its dual** (Theorem 14.1), when the duals are the
mates. -/
theorem Mates.pass_eq (mates : Lt.Mates dual hdim) (a : Fin letters) (w : Fin (dim a)) (t u : Fin k)
    (z : Fin (dim a)) :
    Lt.pass a (w, t) (u, z) =
      starRingEnd ℂ (Lt.pass (dual a) ((finCongr (hdim a)).symm w, u) (t, (finCongr (hdim a)).symm z)) := by
  rw [mates a, Equiv.apply_symm_apply, Equiv.apply_symm_apply, starRingEnd_self_apply]

/-- **The passage through a letter with its input letter and its output letter crossed is unitary on columns**, when
the duals are the mates: this is unitarity of the passage through the dual letter. -/
theorem sum_pass_mate (mates : Lt.Mates dual hdim) (a : Fin letters) (y₁ : Fin (dim a))
    (y₂ : Fin (dim (dual a))) (u v : Fin k) :
    ∑ y, ∑ t, Lt.pass a (y₁, t) (u, y) * Lt.pass (dual a) (y₂, v) (t, (finCongr (hdim a)).symm y) =
      if y₁ = finCongr (hdim a) y₂ ∧ u = v then 1 else 0 := by
  have hU := congrFun (congrFun (Lt.unitary_right (dual a)) (y₂, v)) ((finCongr (hdim a)).symm y₁, u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at hU
  simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at hU
  have step : ∀ (y : Fin (dim a)) (t : Fin k),
      Lt.pass a (y₁, t) (u, y) * Lt.pass (dual a) (y₂, v) (t, (finCongr (hdim a)).symm y) =
        Lt.pass (dual a) (y₂, v) (t, (finCongr (hdim a)).symm y) *
          star (Lt.pass (dual a) ((finCongr (hdim a)).symm y₁, u) (t, (finCongr (hdim a)).symm y)) := by
    intro y t
    have h := Mates.pass_eq Lt mates a y₁ t u y
    simp only [h, RCLike.star_def]
    ring
  have e : ∑ y, ∑ t, Lt.pass a (y₁, t) (u, y) * Lt.pass (dual a) (y₂, v) (t, (finCongr (hdim a)).symm y) =
      ∑ y, ∑ t, Lt.pass (dual a) (y₂, v) (t, y) *
        star (Lt.pass (dual a) ((finCongr (hdim a)).symm y₁, u) (t, y)) := by
    simp only [step]
    exact Fintype.sum_equiv (finCongr (hdim a)).symm _ _ fun _ => rfl
  rw [e, hU]
  have iff : (y₂ = (finCongr (hdim a)).symm y₁ ∧ v = u) ↔ (y₁ = finCongr (hdim a) y₂ ∧ u = v) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, Equiv.apply_symm_apply], h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, Equiv.symm_apply_apply], h2.symm⟩
  exact if_congr iff rfl rfl

/-- **The passage through a letter with its input letter and its output letter crossed is unitary on rows**, when the
duals are the mates: this is unitarity of the passage through the dual letter. -/
theorem sum_pass_mate_cap (mates : Lt.Mates dual hdim) (a : Fin letters) (u v : Fin k) (z' : Fin (dim (dual a)))
    (z : Fin (dim a)) :
    ∑ w, ∑ t, Lt.pass (dual a) ((finCongr (hdim a)).symm w, t) (u, z') * Lt.pass a (w, v) (t, z) =
      if u = v ∧ finCongr (hdim a) z' = z then 1 else 0 := by
  have hU := congrFun (congrFun (Lt.unitary_left (dual a)) (u, z')) (v, (finCongr (hdim a)).symm z)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU
  simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at hU
  have step : ∀ (w : Fin (dim a)) (t : Fin k),
      Lt.pass (dual a) ((finCongr (hdim a)).symm w, t) (u, z') * Lt.pass a (w, v) (t, z) =
        starRingEnd ℂ (star (Lt.pass (dual a) ((finCongr (hdim a)).symm w, t) (u, z')) *
          Lt.pass (dual a) ((finCongr (hdim a)).symm w, t) (v, (finCongr (hdim a)).symm z)) := by
    intro w t
    have h := Mates.pass_eq Lt mates a w v t z
    simp only [h, map_mul, RCLike.star_def, starRingEnd_self_apply]
  have e : ∑ w, ∑ t, Lt.pass (dual a) ((finCongr (hdim a)).symm w, t) (u, z') * Lt.pass a (w, v) (t, z) =
      starRingEnd ℂ (∑ w, ∑ t, star (Lt.pass (dual a) (w, t) (u, z')) *
        Lt.pass (dual a) (w, t) (v, (finCongr (hdim a)).symm z)) := by
    simp only [step, ← map_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Fintype.sum_equiv (finCongr (hdim a)).symm _ _ fun _ => rfl
  rw [e, hU]
  have iff : (u = v ∧ z' = (finCongr (hdim a)).symm z) ↔ (u = v ∧ finCongr (hdim a) z' = z) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2, Equiv.apply_symm_apply]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [← h2, Equiv.symm_apply_apply]⟩
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (iff.mp h1) h2
  · exact absurd (iff.mpr h2) h1
  · simp

/-- **The genuine cups are natural for the passages** (Sections 15 and 14), in coordinates, when the duals are the
mates. -/
theorem cup_natural_apply (mates : Lt.Mates dual hdim)
    (cup : (a : Fin letters) → Matrix (WordIdx dim [a, dual a]) (WordIdx dim []) ℂ)
    (cups : GenuineCupsOf dual hdim cup) (a : Fin letters) (u : Fin k) (y₁ : Fin (dim a))
    (y₂ : Fin (dim (dual a))) (v : Fin k) :
    ∑ x : Fin (dim a), ∑ x₁ : Fin (dim (dual a)),
        wordC (Λ := Fin k) Lt.pass [a, dual a] ((y₁, (y₂, ())), v) (u, (x, (x₁, ()))) * cup a (x, (x₁, ())) () =
      cup a (y₁, (y₂, ())) () * (if v = u then 1 else 0) := by
  have hp : ∀ (z₁ : Fin (dim a)) (z₂ : Fin (dim (dual a))),
      wordC (Λ := Fin k) Lt.pass [a, dual a] ((y₁, (y₂, ())), v) (u, (z₁, (z₂, ()))) =
        ∑ t, Lt.pass a (y₁, t) (u, z₁) * Lt.pass (dual a) (y₂, v) (t, z₂) :=
    fun z₁ z₂ => wordC_pair_apply Lt.pass a (dual a) y₁ y₂ v u z₁ z₂
  simp only [hp, cups a]
  have collapse : ∀ x : Fin (dim a), ∑ x₁ : Fin (dim (dual a)),
      (∑ t, Lt.pass a (y₁, t) (u, x) * Lt.pass (dual a) (y₂, v) (t, x₁)) *
        (if finCongr (hdim a) x₁ = x then 1 else 0) =
      ∑ t, Lt.pass a (y₁, t) (u, x) * Lt.pass (dual a) (y₂, v) (t, (finCongr (hdim a)).symm x) := by
    intro x
    rw [Fintype.sum_eq_single ((finCongr (hdim a)).symm x)]
    · simp
    · intro x₁ hx
      have : finCongr (hdim a) x₁ ≠ x := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
      simp only [this, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => collapse x, sum_pass_mate Lt mates a y₁ y₂ u v]
  simp only [finCongr_apply]
  by_cases hP : y₁ = Fin.cast (hdim a) y₂ <;> by_cases h2 : u = v
  · subst h2; simp [hP]
  · have : v ≠ u := fun h => h2 h.symm
    simp [hP, h2, this]
  · have : Fin.cast (hdim a) y₂ ≠ y₁ := fun h => hP h.symm
    simp [hP, this]
  · have : Fin.cast (hdim a) y₂ ≠ y₁ := fun h => hP h.symm
    simp [hP, this]

/-- **The genuine caps are natural for the passages** (Sections 15 and 14), in coordinates, when the duals are the
mates. -/
theorem cap_natural_apply (mates : Lt.Mates dual hdim)
    (cap : (a : Fin letters) → Matrix (WordIdx dim []) (WordIdx dim [dual a, a]) ℂ)
    (caps : GenuineCapsOf dual hdim cap) (a : Fin letters) (u : Fin k) (z' : Fin (dim (dual a)))
    (z : Fin (dim a)) (v : Fin k) :
    (if v = u then 1 else 0) * cap a () (z', (z, ())) =
      ∑ w' : Fin (dim (dual a)), ∑ w : Fin (dim a), cap a () (w', (w, ())) *
        wordC (Λ := Fin k) Lt.pass [dual a, a] ((w', (w, ())), v) (u, (z', (z, ()))) := by
  have hp : ∀ (w' : Fin (dim (dual a))) (w : Fin (dim a)),
      wordC (Λ := Fin k) Lt.pass [dual a, a] ((w', (w, ())), v) (u, (z', (z, ()))) =
        ∑ t, Lt.pass (dual a) (w', t) (u, z') * Lt.pass a (w, v) (t, z) :=
    fun w' w => wordC_pair_apply Lt.pass (dual a) a w' w v u z' z
  simp only [hp, caps a]
  have collapse : ∀ w' : Fin (dim (dual a)), ∑ w : Fin (dim a),
      (if finCongr (hdim a) w' = w then (1 : ℂ) else 0) *
        ∑ t, Lt.pass (dual a) (w', t) (u, z') * Lt.pass a (w, v) (t, z) =
      ∑ t, Lt.pass (dual a) (w', t) (u, z') * Lt.pass a (finCongr (hdim a) w', v) (t, z) := by
    intro w'
    rw [Fintype.sum_eq_single (finCongr (hdim a) w')]
    · simp
    · intro w hw
      have : finCongr (hdim a) w' ≠ w := fun h => hw h.symm
      simp only [this, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl fun w' _ => collapse w']
  rw [← Equiv.sum_comp (finCongr (hdim a)).symm]
  simp only [Equiv.apply_symm_apply]
  rw [sum_pass_mate_cap Lt mates a u v z' z]
  simp only [finCongr_apply]
  by_cases hP : Fin.cast (hdim a) z' = z <;> by_cases h2 : u = v
  · subst h2; simp [hP]
  · have : v ≠ u := fun h => h2 h.symm
    simp [hP, h2, this]
  · simp [hP]
  · simp [hP]

end SymPlGH.Evaluation.Frames.ResolvedLetters
