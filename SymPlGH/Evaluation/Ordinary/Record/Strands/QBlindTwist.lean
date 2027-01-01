module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindParts

/-!
# The matrix parts at a twist from the letters of the sector-blind matrix part

At the blocks of type Q, in coordinates $(\sigma,c,u)$, $l$ toggles $c$ and $r$ toggles it with sign
$(-1)^\sigma$; $\sigma=t+\sigma_0$ with one independent $t$ per path, a multiplicity product is computed for both
choices, and all remaining $t$ factors can be included in the two separate multiplicity traces on each path
(Lemma 17.27).

The matrix part of an atom at a twist is its sector-blind matrix part restricted to the pairs of matrix parts of that
twist (`ofBlocks_M₀_eq_blind`). When the twist of a nonzero entry is read off the positions of the carrier letter (the
sector of the multiplicity strand), the letters of the matrix part at the twist are those of the sector-blind matrix
part with the carrier letter restricted to the positions of that twist (`twistLetters`, `secRestrict`): their value is
the value of the letters restricted to the twist (`posVal_twistLetters`), and letters read off from the sector-blind
matrix part give letters read off from the matrix part at every twist (`readOff_twist`). The restricted carrier
letters sum over the twist to the carrier letter (`sum_secRestrict`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

section Twist

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)

open Classical in
/-- **A letter restricted to the positions of a twist.** -/
def secRestrict (f : Fin n × Fin n → Fin 2) (τ : Fin 2) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun μ ν => if f (μ, ν) = τ then M μ ν else 0

open Classical in
/-- **The letters at a twist**: the carrier letter restricted to the positions of the twist, the other letters kept. -/
def twistLetters (c : Fin m) (f : Fin n × Fin n → Fin 2) (τ : Fin 2) (M : Fin m → Matrix (Fin n) (Fin n) K) :
    Fin m → Matrix (Fin n) (Fin n) K :=
  fun j => if j = c then secRestrict f τ (M j) else M j

/-- **The value of the letters at a twist** is the value of the letters where the carrier sits at that twist, and zero
elsewhere. -/
theorem posVal_twistLetters (cond : S → S → Prop) (pos : Fin m → S → S → Fin n × Fin n) (c : Fin m)
    (f : Fin n × Fin n → Fin 2) (τ : Fin 2) (M : Fin m → Matrix (Fin n) (Fin n) K) (ys xs : S) :
    posVal cond pos (twistLetters c f τ M) ys xs = if f (pos c ys xs) = τ then posVal cond pos M ys xs else 0 := by
  classical
  unfold posVal
  by_cases hc : cond ys xs
  · simp only [hc, ite_true]
    by_cases hf : f (pos c ys xs) = τ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = c
      · subst hj
        simp [twistLetters, secRestrict, hf]
      · simp [twistLetters, hj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      simp [twistLetters, secRestrict, hf]
  · simp [hc]

variable {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {M : Fin m → Matrix (Fin n) (Fin n) K}
  {B : O → I → ℂ} {sO : O → S} {sI : I → S}

open Classical in
/-- **Letters read off from the sector-blind matrix part give letters read off from the matrix part at a twist**
(Lemma 17.27, type Q), when the twist of every nonzero entry is read off the positions of the carrier letter. -/
theorem readOff_twist (h : ReadOff κ cond pos M B sO sI) (c : Fin m) (f : Fin n × Fin n → Fin 2)
    (τOf : O → I → Fin 2) (hsec : ∀ o i, B o i ≠ 0 → τOf o i = f (pos c (sO o) (sI i))) (τ : Fin 2) :
    ReadOff κ cond pos (twistLetters c f τ M) (fun o i => if τOf o i = τ then B o i else 0) sO sI where
  ex ys xs hv := by
    rw [posVal_twistLetters] at hv
    by_cases hf : f (pos c ys xs) = τ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)] at hv
      obtain ⟨o, i, hne, hy, hx⟩ := h.ex ys xs hv
      refine ⟨o, i, ?_, hy, hx⟩
      rw [hsec o i hne, hy, hx, ite_eq_left_of_eq_true _ _ (eq_true hf)]
      exact hne
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at hv
      exact absurd rfl hv
  val o i hne huniq := by
    have hτ : τOf o i = τ := by
      by_contra hn
      exact hne (by simp [hn])
    have hB : B o i ≠ 0 := by
      intro h0
      exact hne (by simp [hτ, h0])
    have hf : f (pos c (sO o) (sI i)) = τ := (hsec o i hB).symm.trans hτ
    rw [posVal_twistLetters, ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hτ)]
    refine h.val o i hB fun o' i' hne' hy hx => huniq o' i' ?_ hy hx
    have hτ' : τOf o' i' = τ := by rw [hsec o' i' hne', hy, hx, hf]
    simp [hτ', hne']

end Twist

end SymPlGH.Evaluation.Ordinary.TypedRecord
