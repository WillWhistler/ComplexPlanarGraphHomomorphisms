module

public import SymPlGH.Even.Direct.CompressedNaturality
public import SymPlGH.Even.Direct.HostPassage

/-!
# The folded decoders of the vacua

See Section 14. For a current `N` of the bank of the shore
`s` with vacuum `ω`, the folded reader of `ω` through the own passage `h` of `A_s` is the decoder of the
inverse current: its entry at the input `a'` of the dual letter and the output colour `x` is
`Σ_a h^(N,true)_{x x}(a', a) ω(a)`, the block of the dual letter `(N, true)`, whose current carries the flagged
vacuum (Lemmas 14.13 and 14.20 at `L = I_N`). The constant decoder `1 ↦ η` of Lemma 14.20
reads `1` at every colour.

* `vacuumDecoderEntry`: the entry of the folded decoder.
* `vacuumDecoder_ownSquare`: its own root square in the state form, from the magic laws of the own passage
  through the dual letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {q : ℕ} {h : Blocks K}

section Unit

variable {H : Matrix (Fin q) (Fin q) K}

/-- **The opposite square of the constant decoder of the shore L** (Lemma 14.20, the unit flip of `s_1`):
`Σ_x s_1(f, c; y, x) = [c = y]`. -/
theorem crossingEntry_sum_input (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (f c y : ℕ) (hf : f < q) (hc : c < q)
    (hy : y < q) : ∑ x : Fin q, crossingEntry H f c y x.val = if c = y then 1 else 0 := by
  have col : ∑ x : Fin q, H x ⟨c, hc⟩ * star (H x ⟨y, hy⟩) = if c = y then (q : K) else 0 := by
    have e := congrFun (congrFun hH.conjTranspose_mul ⟨y, hy⟩) ⟨c, hc⟩
    rw [Matrix.mul_apply] at e
    simp only [Matrix.conjTranspose_apply] at e
    rw [Finset.sum_congr rfl fun x _ => mul_comm _ _, e, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    by_cases h : c = y
    · subst h; simp
    · have : (⟨y, hy⟩ : Fin q) ≠ ⟨c, hc⟩ := fun e => h (Fin.mk.inj e).symm
      simp [this, h]
  calc
    _ = (q : K)⁻¹ * star (H ⟨f, hf⟩ ⟨c, hc⟩) * H ⟨f, hf⟩ ⟨y, hy⟩ *
          ∑ x : Fin q, H x ⟨c, hc⟩ * star (H x ⟨y, hy⟩) := by
      simp only [crossingEntry, natEntry, hf, hc, hy, Fin.isLt, and_self, dite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [col]
      by_cases h : c = y
      · subst h
        simp only [ite_true]
        calc
          _ = (star (H ⟨f, hf⟩ ⟨c, hc⟩) * H ⟨f, hf⟩ ⟨c, hc⟩) * ((q : K)⁻¹ * q) := by ring
          _ = _ := by rw [Unitary.star_mul_self_of_mem (hH.apply_mem _ _), inv_mul_cancel₀ hq, one_mul]
      · simp [h]

/-- **The opposite square of the constant decoder of the shore R** (for Lemma 14.13):
`Σ_y conj(s_1(x, y; c, f)) = [f = x]`. -/
theorem crossingEntry_sum_output (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (x c f : ℕ) (hx : x < q) (hc : c < q)
    (hf : f < q) : ∑ y : Fin q, star (crossingEntry H x y.val c f) = if f = x then 1 else 0 := by
  have row : ∑ y : Fin q, H ⟨x, hx⟩ y * star (H ⟨f, hf⟩ y) = if f = x then (q : K) else 0 := by
    have e := congrFun (congrFun hH.mul_conjTranspose ⟨x, hx⟩) ⟨f, hf⟩
    rw [Matrix.mul_apply] at e
    simp only [Matrix.conjTranspose_apply] at e
    rw [e, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    by_cases h : f = x
    · subst h; simp
    · have : (⟨x, hx⟩ : Fin q) ≠ ⟨f, hf⟩ := fun e => h (Fin.mk.inj e).symm
      simp [this, h]
  calc
    _ = star ((q : K)⁻¹) * H ⟨f, hf⟩ ⟨c, hc⟩ * star (H ⟨x, hx⟩ ⟨c, hc⟩) *
          ∑ y : Fin q, H ⟨x, hx⟩ y * star (H ⟨f, hf⟩ y) := by
      simp only [crossingEntry, natEntry, hf, hc, hx, Fin.isLt, and_self, dite_true, Finset.mul_sum,
        star_mul', star_star]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [row]
      by_cases h : f = x
      · subst h
        simp only [ite_true, star_inv₀, star_natCast]
        calc
          _ = (H ⟨f, hf⟩ ⟨c, hc⟩ * star (H ⟨f, hf⟩ ⟨c, hc⟩)) * ((q : K)⁻¹ * q) := by ring
          _ = _ := by rw [Unitary.mul_star_self_of_mem (hH.apply_mem _ _), inv_mul_cancel₀ hq, one_mul]
      · simp [h]

end Unit

end SymPlGH.Record.Direct
