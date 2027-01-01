module

public import SymPlGH.Evaluation.Ordinary.ClassEvenLineCharge
public import SymPlGH.Evaluation.Ordinary.ClassCodePasses

/-!
# Commuting code charges of overlapping one-strand states

Lemma 17.8 (the code charges commute) and Lemma 17.3 (the four-cycle is natural for COPY). For
states `t`, `t'` of one strand the blocks of their
passages multiply pointwise: `W^t_y W^{t'}_y = W^{t·t'}_y` with `t·t'` the pointwise product
(`cableBlock_letter_mul`), so the blocks of `t` and of `t'` at the same index commute. If the blocks
of two families permute the code atoms by `σ` and `τ`, commute index by index, and their products
do not vanish on any atom, then `σ τ = τ σ` (`perm_commute_of_blocks`). For two states whose
pointwise product is nonzero the products of the blocks are the blocks of a nonzero state, which do
not vanish on any atom (`cableBlock_ne_zero_on_atom`); so their charges commute
(`charge_commute_of_overlap`). For the even lines this gives the commutation of `evenLineCharge r`
and `evenLineCharge s` when the moments of `r` and `s` overlap (`evenLineCharge_commute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped BigOperators

section Blocks

variable {n : ℕ} (C : CodeAtoms (Fin n))

end Blocks

section Letter

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

end Letter

section Nonzero

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
  (h : CableLaws c) (C : CodeAtoms (Fin n))

omit [DecidableEq Y] in
/-- The cable block of a scaled state is the scaled cable block. -/
theorem cableBlock_smul (k : ℂ) (t : Y → ℂ) (y : Y) :
    cableBlock c (fun x => k * t x) y = k • cableBlock c t y := by
  ext i j
  simp only [cableBlock, cableW, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Nonzero

section Overlap

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

end Overlap

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))

end Lift

end SymPlGH.Evaluation.Ordinary
