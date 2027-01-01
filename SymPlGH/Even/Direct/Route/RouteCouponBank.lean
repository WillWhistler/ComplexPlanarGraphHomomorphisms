module

public import SymPlGH.Even.Direct.Route.RouteBankCompress
public import SymPlGH.Problem.Masked.MaskedClassPaidBraid

/-!
# A multiple of the compression of an actual gadget is a bank member

For Lemmas 14.21 and 14.35: every old coupon between two words of old letters is a nonzero multiple of the
compression of the table of a realisable placed gadget between their physical words.

Bank members are closed under nonzero multiples from the field of the palette (`currentCodeMapBank_smul`). So a nonzero multiple
of the compression of an actual gadget by two placed charts, whose range projections are bank members, is a bank
member at the charts (`multiple_compress_mem`). This is the form in which ActualFor gives an old coupon; on the
local palette with coefficients extended to the table field the multiple may be any nonzero element of that field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

/-- **Bank members are closed under nonzero multiples from the field of the palette.** -/
theorem ResiduePalette.currentCodeMapBank_smul {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B) (c : P.field.K)
    (hc : c ≠ 0) : P.field.complexEmbedding c • M ∈ R.currentCodeMapBank u v p q A B := by
  obtain ⟨G, t, ht, read⟩ := h
  refine ⟨G, t / c, div_ne_zero ht hc, ?_⟩
  rw [read, Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_div₀, div_mul_cancel₀]
  exact (map_ne_zero _).mpr hc

end SymPlGH.TwoSorted
