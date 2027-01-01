module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.PinCentreCopyCentral

/-!
# Pins and centre images commute on a piece read at its own copy (Lemma 15.17)

Lemma 15.17 (the `c` copy of the input goes to the `c` summand of the output, where `e` is the central cut `z_c`,
zero on the other middle positions).

Let the pins `F_t` cross the centre images `R_h` with carried coefficients,
`F_t R_h = Σ_(x, s') d(t, h, x, s') R_x F_(s')`. Let `Θ` lie under one pin `u` (`F_t Θ = [t = u] Θ`, P1) and read
one centre point `h_u` (`R_h Θ = [h = h_u] R_(h_u) Θ`, P2), all beside the identity of a second factor. If the
coefficients into the own pair `(h_u, u)` from the inputs `(t, h_u)` are `[t = u]` (P3, the own point crossing the pin
literally), then `F_t` and `R_h` commute on `Θ` for all `t, h` (`pin_centre_comm_on_ownPoint`); on the piece the
own point acts by `F_t R_(h_u) Θ = [t = u] R_(h_u) Θ` (`pin_ownPoint_on`). `OwnCopyRead` packages P1–P3 with the
carried crossing, the form of the commutation field `hFRL` of the unit pin data (`OwnCopyRead.comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y T H Z : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  [Fintype H] [DecidableEq H]

/-- Products beside the identity of a second factor act one after the other. -/
private alias kron_one_act := SymPlGH.Evaluation.Odd.Record.kron_one_mul_act

/-- A sum beside the identity of a second factor acts as the sum of the actions. -/
private theorem kron_one_sum_act {ι : Type} [Fintype ι] (M : ι → Matrix r r ℂ) (Θ : Matrix (r × Y) Z ℂ) :
    ((∑ i, M i) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = ∑ i, (M i ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ := by
  classical
  have h : ∀ s : Finset ι, ((∑ i ∈ s, M i) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ =
      ∑ i ∈ s, (M i ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, Matrix.add_mul, ih]
  exact h Finset.univ

/-- **The own-point action of a pin on a piece**: under P1, P2 and P3, `F_t R_(h_u) Θ = [t = u] R_(h_u) Θ`. -/
theorem pin_ownPoint_on (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ) (d : T → H → H → T → ℂ)
    (hcar : ∀ t h, F t * R h = ∑ x, ∑ s', d t h x s' • (R x * F s')) (Θ : Matrix (r × Y) Z ℂ) (u : T) (hu : H)
    (hP1 : ∀ t, (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if t = u then Θ else 0)
    (hP2 : ∀ h, (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if h = hu then (R hu ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ else 0)
    (hP3 : ∀ t, d t hu hu u = if t = u then 1 else 0) (t : T) :
    (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R hu ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) =
      if t = u then (R hu ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ else 0 := by
  have hterm : ∀ x s', (d t hu x s' • (R x * F s')) ⊗ₖ (1 : Matrix Y Y ℂ) * Θ =
      if x = hu ∧ s' = u then d t hu hu u • ((R hu ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) else 0 := by
    intro x s'
    rw [Matrix.smul_kronecker, Matrix.smul_mul, kron_one_act, hP1 s']
    by_cases hs : s' = u
    · subst hs
      simp only [↓reduceIte]
      rw [hP2 x]
      by_cases hx : x = hu
      · subst hx; simp
      · simp [hx]
    · simp [hs]
  rw [← kron_one_act, hcar t hu, kron_one_sum_act]
  simp_rw [kron_one_sum_act, hterm]
  rw [Fintype.sum_eq_single hu fun x hx => Finset.sum_eq_zero fun s' _ => by simp [hx]]
  rw [Fintype.sum_eq_single u fun s' hs => by simp [hs]]
  simp only [and_self, ite_true, hP3 t]
  by_cases ht : t = u <;> simp [ht]

/-- **Pins and centre images commute on a piece read at its own copy** (Lemma 15.17): under P1 (one
pin `u`), P2 (one centre point `h_u`) and P3 (the own point crosses the pin literally), `F_t R_h Θ = R_h F_t Θ` beside
the identity of a second factor, for all `t, h`. -/
theorem pin_centre_comm_on_ownPoint (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ) (d : T → H → H → T → ℂ)
    (hcar : ∀ t h, F t * R h = ∑ x, ∑ s', d t h x s' • (R x * F s')) (Θ : Matrix (r × Y) Z ℂ) (u : T) (hu : H)
    (hP1 : ∀ t, (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if t = u then Θ else 0)
    (hP2 : ∀ h, (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if h = hu then (R hu ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ else 0)
    (hP3 : ∀ t, d t hu hu u = if t = u then 1 else 0) (t : T) (h : H) :
    (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) =
      (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * ((F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) := by
  rw [hP2 h, hP1 t]
  by_cases hh : h = hu
  · subst hh
    simp only [↓reduceIte]
    rw [pin_ownPoint_on F R d hcar Θ u h hP1 hP2 hP3 t]
    by_cases ht : t = u <;> simp [ht]
  · by_cases ht : t = u
    · subst ht; simp [hh, hP2 h]
    · simp [hh, ht]

/-- **A piece read at its own copy** (Lemma 15.17): the pins `F` cross the centre images `R` with carried
coefficients `d`, the piece lies under one pin `u`, reads one centre point `h_u`, and the own point crosses
the pin literally. -/
def OwnCopyRead (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ) (Θ : Matrix (r × Y) Z ℂ) : Prop :=
  ∃ (d : T → H → H → T → ℂ) (u : T) (hu : H),
    (∀ t h, F t * R h = ∑ x, ∑ s', d t h x s' • (R x * F s')) ∧
    (∀ t, (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if t = u then Θ else 0) ∧
    (∀ h, (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if h = hu then (R hu ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ else 0) ∧
    ∀ t, d t hu hu u = if t = u then 1 else 0

/-- **On a piece read at its own copy the pins and the centre images commute** (Lemma 15.17). -/
theorem OwnCopyRead.comm {F : T → Matrix r r ℂ} {R : H → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ}
    (hO : OwnCopyRead F R Θ) (t : T) (h : H) :
    (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) =
      (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * ((F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) := by
  obtain ⟨d, u, hu, hcar, hP1, hP2, hP3⟩ := hO
  exact pin_centre_comm_on_ownPoint F R d hcar Θ u hu hP1 hP2 hP3 t h

end SymPlGH.Evaluation.Odd.Record
