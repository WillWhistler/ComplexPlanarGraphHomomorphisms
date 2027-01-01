module

public import SymPlGH.Hardness.Sorted.ThreadAtomDrawing

/-!
# Thread: the threaded atom does not vanish when the gadget does not

Theorem 28.6 (`G_l ≠ 0`, so `T ≠ 0`), from the identity
of Theorem 29.2 at `δ = ε = 0`. The thread ends are tied
to `r₁` (crossing order: `λ_0 = λ_h = r₁`) or to `r₁` and `r₂` (parallel
order: `λ_0 = r₁`, `λ_h = r₂`), so the hubs carry the terminal labels at
every outer term (`ends_cross`, `ends_par`). At the copy sector the
compressed threaded tensor is `a^{h+1} n^h` times the compressed tensor of
`G` (`atomCross_pure`, `atomPar_pure`), and `a^{h+1} n^h ≠ 0`; so the drawn
(scaled) atom is nonzero at the cube colours `(x, x, y, x)` (crossing) or
`(x, x, y, y)` (parallel) as soon as `G_l(x, y) ≠ 0` and the scale is
nonzero (`atomCross_signature_ne_zero`, `atomPar_signature_ne_zero`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open PlanarHom.Boolean (Cube)

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]
  {O : OldRows ι} {h : ℕ} {H : History κ R h O.base}

/-- The ends of the thread in the crossing order: both hubs are `r₁`. -/
theorem ends_cross (hT : Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₁) (l : Fin k)
    (x y : Fin e → Bool) : Ends H (outerLo (κ := κ) R O l x y) (l, x) (l, x) :=
  ⟨hT, fun ω => by rw [h0]; exact lbl_outerLo_r₁ R O l x y ω,
    fun ω => by rw [hh]; exact lbl_outerLo_r₁ R O l x y ω⟩

/-- The ends of the thread in the parallel order: the hubs are `r₁`, `r₂`. -/
theorem ends_par (hT : Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₂) (l : Fin k)
    (x y : Fin e → Bool) : Ends H (outerLo (κ := κ) R O l x y) (l, x) (l, y) :=
  ⟨hT, fun ω => by rw [h0]; exact lbl_outerLo_r₁ R O l x y ω,
    fun ω => by rw [hh]; exact lbl_outerLo_r₂ R O l x y ω⟩

/-- For positive `a` and `k`, the thread constant `a ^ (h + 1) (k 2 ^ e) ^ h` is nonzero. -/
theorem thread_const_ne_zero (ha : 0 < a) (hk : 0 < k) :
    (a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ha.ne')) (pow_ne_zero _ ?_)
  exact_mod_cast (Nat.mul_pos hk (Nat.two_pow_pos e)).ne'

end SymPlGH.Hardness.Sorted.Pump
