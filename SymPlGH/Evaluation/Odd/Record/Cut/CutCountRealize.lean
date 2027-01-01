module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsRealized

@[expose] public section

attribute [local simp] Function.swap

/-!
# Realized cut traces from the counts of the readers (Lemma 15.17)

Lemma 15.17 (the reader of a slot is the action `∑_x R(h_x) ⊗ ρ_x` of the points of `J`),
Lemma 15.17 (the counts of the selected pieces).

A reader of the form `∑_x r_x ⊗ l_x` is the balancing projection over the commutative algebra of its points, whose
separability element is `∑_x δ_x ⊗ δ_x`. So a cut trace carried to such a reader is realized
(`LeftCutRealization`, `RightCutRealization`) exactly when its count holds at every block of the reference:
`∑_x tr (e_α r_x) tr l_x = d_B p_α d_α²` on the left (`leftCutRealization_of_count`) and
`∑_x tr r_x tr (l_x e_α) = d_B q_α d_α²` on the right (`rightCutRealization_of_count`). The multiplicities are read
off the traces, `U = 1` and `ρ = d_B`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Count

variable {K : Type} [Field K]

/-- A sum against a point indicator. -/
theorem sum_mul_pointDelta {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ℂ) (k : κ) :
    ∑ β, f β * (if k = β then (1 : ℂ) else 0) = f k := by
  simp

/-- **A left cut trace from its count** (Lemma 15.17): a cut trace `T` carried to
`tr ((∑ c_α e_α ⊗ 1) ∑_x r_x ⊗ l_x)`, with `T'` carried to `tr (L_P L_z)`, is realized as soon as the count
`∑_x tr (e_α r_x) tr l_x = d_B p_α d_α²` holds at every block. The coefficient algebra is that of the points `x`,
with the separability element `∑_x δ_x ⊗ δ_x` (`t = t' = δ`), `U = 1`, `ρ = d_B`, `M_i[x, α] = tr (e_α r_x) / d_α`,
the sizes `tr l_x` and `M_j` read at one block `α₀`. -/
theorem leftCutRealization_of_count (dB : ℕ) (hB : (dB : ℂ) ≠ 0) {T T' : K} (emb : K →+* ℂ)
    (inj : Function.Injective emb) {α κ X Y Λ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]
    (RX : κ → Matrix X X ℂ) (LY : κ → Matrix Y Y ℂ) (e : α → Matrix X X ℂ) (E : α → Matrix Λ Λ ℂ) (d : α → ℂ)
    (hd : ∀ a, d a ≠ 0) (a₀ : α) (hE : ∀ a b, E a * E b = if a = b then E a else 0)
    (htr : ∀ a, (E a).trace = d a * d a) (p c : α → ℂ)
    (hcount : ∀ a, ∑ x, (e a * RX x).trace * (LY x).trace = (dB : ℂ) * p a * d a * d a)
    (hT : emb T = ((∑ a, c a • (e a ⊗ₖ (1 : Matrix Y Y ℂ))) * ∑ k, RX k ⊗ₖ LY k).trace)
    (hT' : emb T' = ((∑ a, p a • E a) * ∑ a, c a • E a).trace) :
    Nonempty (LeftCutRealization dB T T') :=
  ⟨{ emb := emb, inj := inj, α := α, ℓ := κ, ℓ' := κ, κ := κ, X := X, Y := Y, Λ := Λ
     RX := RX, LY := LY, e := e, E := E, d := d, hE := hE, htr := htr
     t := fun k β => if k = β then 1 else 0, t' := fun k β => if k = β then 1 else 0
     hsep := fun β β' => by
       by_cases h : β = β'
       · subst h; simp
       · rw [ite_eq_right h]
         refine Finset.sum_eq_zero fun k _ => ?_
         by_cases h1 : k = β
         · subst h1; simp [h]
         · simp [h1]
     Mi := Matrix.of fun x a => (e a * RX x).trace / d a
     Mj := Matrix.of fun x a => if a = a₀ then (LY x).trace / d a₀ else 0
     U := 1, di := fun x => (LY x).trace, dj := fun x => (LY x).trace, p := p, ρ := (dB : ℂ), hρ := hB
     hj := by
       funext x
       simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, div_self hB, one_mul]
       rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [ite_eq_right hb, zero_mul]) (by simp), ite_eq_left rfl,
         div_mul_cancel₀ _ (hd a₀)]
     hU := by rw [Matrix.one_mulVec]
     hi := by
       funext a
       simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply,
         Pi.mul_apply, smul_eq_mul]
       have h := hcount a
       have e1 : ∀ x, (e a * RX x).trace / d a * (LY x).trace = ((e a * RX x).trace * (LY x).trace) / d a :=
         fun x => by ring
       simp only [e1]
       rw [← Finset.sum_div, h]
       field_simp [hd a]
     hX := fun a k => by
       simp only [Matrix.of_apply, sum_mul_pointDelta]
       field_simp [hd a]
     hY := fun k => by
       simp only [Matrix.one_mul, sum_mul_pointDelta, Matrix.mulVec, dotProduct, Matrix.of_apply]
       rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [ite_eq_right hb, zero_mul]) (by simp), ite_eq_left rfl,
         div_mul_cancel₀ _ (hd a₀)]
     c := c, hT := hT, hT' := hT' }⟩

/-- **A right cut trace from its count** (Lemma 15.17): a cut trace `T` carried to
`tr ((∑_x r_x ⊗ l_x) ∑ c_α (1 ⊗ e_α))`, with `T'` carried to `tr (L_Q L_z)`, is realized as soon as the count
`∑_x tr r_x tr (l_x e_α) = d_B q_α d_α²` holds at every block: the mirror of `leftCutRealization_of_count`. -/
theorem rightCutRealization_of_count (dB : ℕ) (hB : (dB : ℂ) ≠ 0) {T T' : K} (emb : K →+* ℂ)
    (inj : Function.Injective emb) {α κ X Y Λ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]
    (RX : κ → Matrix X X ℂ) (LY : κ → Matrix Y Y ℂ) (e : α → Matrix Y Y ℂ) (E : α → Matrix Λ Λ ℂ) (d : α → ℂ)
    (hd : ∀ a, d a ≠ 0) (a₀ : α) (hE : ∀ a b, E a * E b = if a = b then E a else 0)
    (htr : ∀ a, (E a).trace = d a * d a) (q c : α → ℂ)
    (hcount : ∀ a, ∑ x, (RX x).trace * (LY x * e a).trace = (dB : ℂ) * q a * d a * d a)
    (hT : emb T = ((∑ k, RX k ⊗ₖ LY k) * ∑ a, c a • ((1 : Matrix X X ℂ) ⊗ₖ e a)).trace)
    (hT' : emb T' = ((∑ a, q a • E a) * ∑ a, c a • E a).trace) :
    Nonempty (RightCutRealization dB T T') :=
  ⟨{ emb := emb, inj := inj, α := α, ℓ := κ, ℓ' := κ, κ := κ, X := X, Y := Y, Λ := Λ
     RX := RX, LY := LY, e := e, E := E, d := d, hE := hE, htr := htr
     t := fun k β => if k = β then 1 else 0, t' := fun k β => if k = β then 1 else 0
     hsep := fun β β' => by
       by_cases h : β = β'
       · subst h; simp
       · rw [ite_eq_right h]
         refine Finset.sum_eq_zero fun k _ => ?_
         by_cases h1 : k = β
         · subst h1; simp [h]
         · simp [h1]
     Mi := Matrix.of fun x a => if a = a₀ then (RX x).trace / d a₀ else 0
     Mj := Matrix.of fun x a => (LY x * e a).trace / d a
     U := 1, di := fun x => (RX x).trace, dj := fun x => (RX x).trace, q := q, ρ := (dB : ℂ), hρ := hB
     hi := by
       funext x
       simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, div_self hB, one_mul]
       rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [ite_eq_right hb, zero_mul]) (by simp), ite_eq_left rfl,
         div_mul_cancel₀ _ (hd a₀)]
     hU := by rw [Matrix.transpose_one, Matrix.one_mulVec]
     hj := by
       funext a
       simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply,
         Pi.mul_apply, smul_eq_mul]
       have h := hcount a
       have e1 : ∀ x, (LY x * e a).trace / d a * (RX x).trace = ((RX x).trace * (LY x * e a).trace) / d a :=
         fun x => by ring
       simp only [e1]
       rw [← Finset.sum_div, h]
       field_simp [hd a]
     hX := fun k => by
       simp only [sum_mul_pointDelta, Matrix.mulVec, dotProduct, Matrix.of_apply]
       rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [ite_eq_right hb, zero_mul]) (by simp), ite_eq_left rfl,
         div_mul_cancel₀ _ (hd a₀)]
     hY := fun a k => by
       simp only [Matrix.one_mul, Matrix.of_apply, sum_mul_pointDelta]
       field_simp [hd a]
     c := c, hT := hT, hT' := hT' }⟩

end Count

end SymPlGH.Evaluation.Odd.Record
