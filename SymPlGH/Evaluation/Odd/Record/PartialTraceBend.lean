module

public import SymPlGH.Evaluation.Odd.Record.WordCapNatural

/-!
# The partial trace over the outer words as a bending by caps

Lemma 15.23 (the kernel of the reduced operators). An operator `G` on `l ⊗ (R ⊗ u₀) ⊗ r`, its
reference passed across `l`, traced over the outer words `l` and `r`, is the operator bent by the caps of `l^v l` and
of `r r^v` placed around `G` with the reference passed across `l^v` (`partialTrace_eq_bend_abstract`): the passage of
`l^v` bent by the cap is the passage of `l` (`capMat_cinv_bend`), and the caps are isometries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

section Abstract

variable {K : Type} [Field K] {Λ A Ab B C Cb : Type} [Fintype Λ] [Fintype A] [Fintype Ab]
  [Fintype C] [Fintype Cb] [DecidableEq A] [DecidableEq C]
variable (conj : K →+* K)

/-- An isometric bend: `Σ_{y₁} (Σ_y cap(y₁, y) F y) conj(Σ_{y'} cap(y₁, y') H y') = Σ_a F a conj (H a)`. -/
theorem sum_bend_iso (cap : Matrix Ab A K)
    (hcap : ∀ a a', ∑ yb, cap yb a * conj (cap yb a') = if a = a' then 1 else 0) (F H : A → K) :
    ∑ y₁, (∑ y, cap y₁ y * F y) * conj (∑ y', cap y₁ y' * H y') = ∑ a, F a * conj (H a) := by
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ y', ∑ y₁, cap y₁ y * F y * (conj (cap y₁ y') * conj (H y')) =
      F y * conj (H y') * ∑ y₁, cap y₁ y * conj (cap y₁ y') := by
    intro y'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, hcap, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The partial trace by bending, abstractly.** `cl` is the passage of the reference across `l`, `ci` the inverse
passage across `l^v` and `c` its passage, `cap` the cap of `l^v l`, `cup` the cup of `r r^v`. -/
theorem partialTrace_eq_bend_abstract
    (cl : Matrix (A × Λ) (Λ × A) K) (ci : Matrix (Λ × Ab) (Ab × Λ) K) (c : Matrix (Ab × Λ) (Λ × Ab) K)
    (hc : ∀ p q, c p q = conj (ci q p))
    (cap : Matrix Ab A K) (cup : Matrix C Cb K)
    (hP : ∀ x g yb h, ∑ xb, cap xb x * ci (g, xb) (yb, h) = ∑ y, cap yb y * cl (y, g) (h, x))
    (hcap : ∀ a a', ∑ yb, cap yb a * conj (cap yb a') = if a = a' then 1 else 0)
    (hcup : ∀ z z', ∑ zb, cup z zb * conj (cup z' zb) = if z = z' then 1 else 0)
    (G : Λ → A → B → C → Λ → A → B → C → K) (g g' : Λ) (y y' : B) :
    (∑ x, ∑ x', ∑ z, ∑ z', ∑ s, ∑ s', ∑ y₁,
        (∑ xb, cap xb x * ci (g, xb) (y₁, s)) * (∑ zb, cup z zb * conj (cup z' zb)) * G s x y z s' x' y' z' *
          (∑ xb', c (y₁, s') (g', xb') * conj (cap xb' x'))) =
      ∑ x, ∑ x', ∑ z, ∑ s, ∑ s', ∑ a, cl (a, g) (s, x) * G s x y z s' x' y' z * conj (cl (a, g') (s', x')) := by
  have hQ : ∀ x' s' y₁, ∑ xb', c (y₁, s') (g', xb') * conj (cap xb' x') =
      conj (∑ y', cap y₁ y' * cl (y', g') (s', x')) := by
    intro x' s' y₁
    rw [← hP x' g' y₁ s', map_sum]
    exact Finset.sum_congr rfl fun xb' _ => by rw [hc, map_mul]; ring
  simp only [hP, hcup, hQ, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  have := sum_bend_iso conj cap hcap (fun a => cl (a, g) (s, x)) (fun a => cl (a, g') (s', x'))
  calc _ = G s x y z s' x' y' z * ∑ y₁, (∑ y, cap y₁ y * cl (y, g) (s, x)) *
        conj (∑ y', cap y₁ y' * cl (y', g') (s', x')) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
          rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The partial trace by bending, in the order of the coordinates of the bent word.** -/
theorem partialTrace_eq_bend_natural
    (cl : Matrix (A × Λ) (Λ × A) K) (ci : Matrix (Λ × Ab) (Ab × Λ) K) (c : Matrix (Ab × Λ) (Λ × Ab) K)
    (hc : ∀ p q, c p q = conj (ci q p))
    (cap : Matrix Ab A K) (cup : Matrix C Cb K)
    (hP : ∀ x g yb h, ∑ xb, cap xb x * ci (g, xb) (yb, h) = ∑ y, cap yb y * cl (y, g) (h, x))
    (hcap : ∀ a a', ∑ yb, cap yb a * conj (cap yb a') = if a = a' then 1 else 0)
    (hcup : ∀ z z', ∑ zb, cup z zb * conj (cup z' zb) = if z = z' then 1 else 0)
    (G : Λ → A → B → C → Λ → A → B → C → K) (g g' : Λ) (y y' : B) :
    (∑ xb, ∑ x, ∑ z, ∑ zb, ∑ xb', ∑ x', ∑ z', ∑ y₁, ∑ s, ∑ s',
        cap xb x * cup z zb * (ci (g, xb) (y₁, s) * G s x y z s' x' y' z' * c (y₁, s') (g', xb')) *
          conj (cap xb' x' * cup z' zb)) =
      ∑ x, ∑ x', ∑ z, ∑ s, ∑ s', ∑ a, cl (a, g) (s, x) * G s x y z s' x' y' z * conj (cl (a, g') (s', x')) := by
  classical
  rw [← partialTrace_eq_bend_abstract conj cl ci c hc cap cup hP hcap hcup G g g' y y']
  simp only [Finset.mul_sum, Finset.sum_mul, map_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (show (Ab × A × C × Cb × Ab × A × C × Ab × Λ × Λ) ≃
      (A × A × C × C × Λ × Λ × Ab × Ab × Cb × Ab) from
    ⟨fun t => (t.2.1, t.2.2.2.2.2.1, t.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2,
        t.2.2.2.2.2.2.2.1, t.2.2.2.2.1, t.2.2.2.1, t.1),
      fun u => (u.2.2.2.2.2.2.2.2.2, u.1, u.2.2.1, u.2.2.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.1, u.2.1, u.2.2.2.1,
        u.2.2.2.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1),
      fun t => rfl, fun u => rfl⟩) _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]
  ring

omit [DecidableEq A] [DecidableEq C] in
/-- **The bent operator in coordinates**: caps acting as the identity on the reference around a map with its reference
passed across `l^v`, expanded in the coordinates of the bent word. -/
theorem bend_entries_abstract [Fintype B] [DecidableEq B] [DecidableEq Λ] [DecidableEq Cb]
    (cap : Matrix Ab A K) (cup : Matrix C Cb K) (ci : Matrix (Λ × Ab) (Ab × Λ) K) (c : Matrix (Ab × Λ) (Λ × Ab) K)
    (G : Λ → A → B → C → Λ → A → B → C → K)
    (Cc : Λ → B → Λ → Ab × ((A × B) × C) × Cb → K)
    (hC : ∀ g y h t, Cc g y h t =
      if g = h then cap t.1 t.2.1.1.1 * (if t.2.1.1.2 = y then 1 else 0) * cup t.2.1.2 t.2.2 else 0)
    (S : Λ → Ab × ((A × B) × C) × Cb → Λ → Ab × ((A × B) × C) × Cb → K)
    (hS : ∀ g t g' t', S g t g' t' = ∑ y₁, ∑ s, ∑ s', ci (g, t.1) (y₁, s) *
      (G s t.2.1.1.1 t.2.1.1.2 t.2.1.2 s' t'.2.1.1.1 t'.2.1.1.2 t'.2.1.2 * if t.2.2 = t'.2.2 then 1 else 0) *
        c (y₁, s') (g', t'.1))
    (g g' : Λ) (y y' : B) :
    (∑ h', ∑ t', (∑ h, ∑ t, Cc g y h t * S h t h' t') * conj (Cc g' y' h' t')) =
      ∑ xb, ∑ x, ∑ z, ∑ zb, ∑ xb', ∑ x', ∑ z', ∑ y₁, ∑ s, ∑ s',
        cap xb x * cup z zb * (ci (g, xb) (y₁, s) * G s x y z s' x' y' z' * c (y₁, s') (g', xb')) *
          conj (cap xb' x' * cup z' zb) := by
  classical
  simp only [hC, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, apply_ite conj, map_zero, mul_ite, mul_zero]
  simp only [Fintype.sum_prod_type]
  simp only [hS, mul_one, zero_mul, mul_zero, ite_mul, mul_ite, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (show (Ab × A × C × Cb × Ab × A × C × Ab × Λ × Λ) ≃
      (Ab × A × C × Cb × Ab × A × C × Ab × Λ × Λ) from
    ⟨fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.1, t.1, t.2.1, t.2.2.1, t.2.2.2.2.2.2.2.1,
        t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2),
      fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.1, t.1, t.2.1, t.2.2.1, t.2.2.2.2.2.2.2.1,
        t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2),
      fun t => rfl, fun t => rfl⟩) _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]

end Abstract

end SymPlGH.Evaluation.Odd.Record
