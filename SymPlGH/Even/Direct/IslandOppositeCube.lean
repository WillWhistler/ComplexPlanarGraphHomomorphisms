module

public import SymPlGH.Even.Direct.IslandSwap

/-!
# The candidate of an island is natural for the opposite strand, from the source cube

Theorem 14.1 (the crossing `s_1` of the two shores is unitary), Theorem 14.1
(the source cube), Lemma 14.22. The coefficients of the crossing `s_1` over a Hadamard
matrix form a unitary in both readings (`crossingEntry_unit_out`, `crossingEntry_unit_in`). With the source
cube of `Y` at the crossing `s_1` on both ends (a word based at the source one), the opposite strand moves past
the own blocks of a state natural for it with the coefficients `islandKappa` (`oppositeSwap_of_cube`), and the
candidate of the completion is natural for the opposite strand when the chart carries these coefficients
(`islandCandidate_natural_opposite_of_cube`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q : ℕ} {H : Matrix (Fin q) (Fin q) K}

omit [StarRing K] in
/-- The natural entry of `H` at values is the entry. -/
theorem natEntry_fin_fin (a b : Fin q) : natEntry H a.val b.val = H a b := by
  simp [natEntry]

/-- Every entry of a Hadamard matrix has modulus one. -/
theorem hadamard_entry_norm (hH : H.IsHadamard) (a b : Fin q) : star (H a b) * H a b = 1 :=
  Unitary.star_mul_self_of_mem (hH.apply_mem a b)

/-- Every entry of a Hadamard matrix has modulus one. -/
theorem hadamard_entry_norm' (hH : H.IsHadamard) (a b : Fin q) : H a b * star (H a b) = 1 :=
  Unitary.mul_star_self_of_mem (hH.apply_mem a b)

/-- The rows of a Hadamard matrix are orthogonal with squared norm `q`. -/
theorem hadamard_rows (hH : H.IsHadamard) (k k' : Fin q) :
    ∑ w : Fin q, star (H k w) * H k' w = if k = k' then (q : K) else 0 := by
  have e := congrFun (congrFun hH.mul_conjTranspose k') k
  rw [Matrix.mul_apply] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [Finset.sum_congr rfl fun w _ => mul_comm _ _, e, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
  by_cases h : k = k'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The columns of a Hadamard matrix are orthogonal with squared norm `q`. -/
theorem hadamard_cols (hH : H.IsHadamard) (v v' : Fin q) :
    ∑ z : Fin q, star (H z v) * H z v' = if v = v' then (q : K) else 0 := by
  have e := congrFun (congrFun hH.conjTranspose_mul v) v'
  rw [Matrix.mul_apply] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [e, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
  by_cases h : v = v'
  · subst h; simp
  · simp [h]

/-- **The crossing is unitary, read from its outputs** (Theorem 14.1): `Σ_(z,w) conj s_1(z, w; v, k) s_1(z, w; v', k') =
[v = v'][k = k']`. -/
theorem crossingEntry_unit_out (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (v k v' k' : Fin q) :
    ∑ z : Fin q, ∑ w : Fin q, star (crossingEntry H z.val w.val v.val k.val) * crossingEntry H z.val w.val v'.val k'.val =
      if v = v' ∧ k = k' then 1 else 0 := by
  simp only [crossingEntry, natEntry_fin_fin, star_mul', star_star, star_inv₀, star_natCast]
  have pt : ∀ z w : Fin q, (q : K)⁻¹ * star (H k w) * H z w * H k v * star (H z v) *
      ((q : K)⁻¹ * H k' w * star (H z w) * star (H k' v') * H z v') =
      (q : K)⁻¹ * (q : K)⁻¹ * (H k v * star (H k' v')) * (star (H k w) * H k' w) * (star (H z v) * H z v') *
        (H z w * star (H z w)) := fun z w => by ring
  simp only [pt, hadamard_entry_norm' hH, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hadamard_rows hH, hadamard_cols hH]
  by_cases hv : v = v' <;> by_cases hk : k = k'
  · subst hv; subst hk
    simp only [and_self, ite_true]
    rw [hadamard_entry_norm' hH]
    field_simp
  all_goals simp [hv, hk]

/-- **The crossing is unitary, read from its inputs** (Theorem 14.1): `Σ_(y,x) conj s_1(f, c; y, x) s_1(f', c'; y, x) =
[f = f'][c = c']`. -/
theorem crossingEntry_unit_in (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (f c f' c' : Fin q) :
    ∑ y : Fin q, ∑ x : Fin q, star (crossingEntry H f.val c.val y.val x.val) * crossingEntry H f'.val c'.val y.val x.val =
      if f = f' ∧ c = c' then 1 else 0 := by
  simp only [crossingEntry, natEntry_fin_fin, star_mul', star_star, star_inv₀, star_natCast]
  have pt : ∀ y x : Fin q, (q : K)⁻¹ * star (H x c) * H f c * H x y * star (H f y) *
      ((q : K)⁻¹ * H x c' * star (H f' c') * star (H x y) * H f' y) =
      (q : K)⁻¹ * (q : K)⁻¹ * (H f c * star (H f' c')) * (star (H x c) * H x c') * (star (H f y) * H f' y) *
        (H x y * star (H x y)) := fun y x => by ring
  simp only [pt, hadamard_entry_norm' hH, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hadamard_rows hH, hadamard_cols hH]
  by_cases hf : f = f' <;> by_cases hc : c = c'
  · subst hf; subst hc
    simp only [and_self, ite_true]
    rw [hadamard_entry_norm' hH]
    field_simp
  all_goals simp [hf, hc]

variable (T : ReplayTable K) (X : T.FoldedExtraction)

/-- **The opposite strand moves past the own blocks of a state natural for it** (Lemmas 14.7 and 14.22), from the
source cube of `Y` with unitary crossing coefficients. -/
theorem oppositeSwap_of_cube (s : Bool) (Y : Word) (ψ : List ℕ → K) (σa σb : ℕ → ℕ → ℕ → ℕ → K)
    (cube : WordCube T.old.dim T.q (T.pass false) (T.pass true) Y σa σb)
    (unitA : ∀ f c f' c' : Fin T.q, ∑ y₀ : Fin T.q, ∑ x₀ : Fin T.q,
      star (σa f.val c.val y₀.val x₀.val) * σa f'.val c'.val y₀.val x₀.val = if f = f' ∧ c = c' then 1 else 0)
    (unitB : ∀ v k v' k' : Fin T.q, ∑ z : Fin T.q, ∑ w : Fin T.q,
      star (σb z.val w.val v.val k.val) * σb z.val w.val v'.val k'.val = if v = v' ∧ k = k' then 1 else 0)
    (nat : IsNaturalState T.old.dim T.q (T.pass (!s)) Y ψ) :
    OppositeSwap T s Y ψ (islandKappa (q := T.q) σa σb s) := by
  intro i j x z hi hj hx hz y' vy'
  cases s
  · simpa [islandKappa] using oppositeSwap_left σa σb cube unitB ψ nat i j x z hi hj hx hz y' vy'
  · simpa [islandKappa] using oppositeSwap_right σa σb cube unitA ψ nat i j x z hi hj hx hz y' vy'

/-- **The candidate of an island is natural for the opposite strand** (Lemmas 14.20 and 14.22): for a word `Y`
based at the source one (the cube `s_1 → s_1`), a state natural for the opposite strand, and a chart carrying
the coefficients `islandKappa` of the crossing to the opposite passage of its current. -/
theorem islandCandidate_natural_opposite_of_cube (s : Bool) (chart : ℕ → ℕ) (σ : K) (ω : ℕ) (Y : Word)
    (ψ : List ℕ → K) (hH : T.H.IsHadamard)
    (cube : WordCube T.old.dim T.q (T.pass false) (T.pass true) Y (crossingEntry T.H) (crossingEntry T.H))
    (nat : IsNaturalState T.old.dim T.q (T.pass (!s)) Y ψ)
    (chartOpp : ChartOpposite T X s chart ω (islandKappa (q := T.q) (crossingEntry T.H) (crossingEntry T.H) s)) :
    IsNaturalMap T.old.dim T.q (T.pass (!s)) [(X.vacLetter ω, true)] Y
      (fun y t => islandCandidate T X s chart σ ω Y ψ (t.headD 0) y) :=
  islandCandidate_natural_opposite T X s chart σ ω Y ψ _
    (oppositeSwap_of_cube T s Y ψ _ _ cube (crossingEntry_unit_in hH T.q_nonzero)
      (crossingEntry_unit_out hH T.q_nonzero) nat) chartOpp

end SymPlGH.Record.Direct
