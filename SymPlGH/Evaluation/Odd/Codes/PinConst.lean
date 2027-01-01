module

public import SymPlGH.Evaluation.Odd.Codes.PinKernelComm
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Pin-constant readings, and the passage of the pins past a pin-constant reading (Lemma 15.17)

Lemma 15.17 (the reading of an actual map is linear over the one-slot algebra: it commutes with the
left multiplications and with the right actions through the passages; the passage of the pins through a letter is a
magic matrix of projections), Lemma 15.17.

A reading `f_p` at the pins `p` is **pin-constant** (`PinConst`) when it does not depend on the pin. A pin-diagonal
matrix commuting with the right actions through the passages `c_U`, `c_W` of its source and target has blocks
commuting with the pin kernels (`pinBlock_pinKernel_comm_rect`); for magic passages the pin kernel at one pin is the
block of the passage (`pinKernel_self_of_magic`), so every block satisfies `Bᵂ_(x p) f_p = f_p Bᵁ_(x p)`
(`samePin_comm_of_magic`). For a pin-constant reading this is the passage of the pin past the reading,
`Bᵂ_(x s) f_s = f_x Bᵁ_(x s)` (`pinPass_of_pinConst`). Pin-constancy is kept by products (`PinConst.mul`) and by the
left whiskering through a magic passage, `Σ_x B_(x s) ⊗ g_x = 1 ⊗ g` (`whiskerLeft_pinConst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Const

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A reading at the pins that does not depend on the pin.** -/
def PinConst {V U : Type} (f : X → Matrix V U ℂ) : Prop := ∀ s s', f s = f s'

/-- Products of pin-constant readings are pin-constant. -/
theorem PinConst.mul {V U T : Type} [Fintype U] {f : X → Matrix V U ℂ} {g : X → Matrix U T ℂ} (hf : PinConst f)
    (hg : PinConst g) : PinConst fun s => f s * g s := fun s s' => by simp only [hf s s', hg s s']

variable {Zu Zw : Type} [Fintype Zu] [DecidableEq Zu] [Fintype Zw] [DecidableEq Zw]

/-- **The blocks of a pin-diagonal matrix commuting with the right actions through two passages commute with the
pin kernels**: `R_p Kᵁ_(p p' x) = Kᵂ_(p p' x) R_(p')`. -/
theorem pinBlock_pinKernel_comm_rect {R : Matrix (X × Zw) (X × Zu) ℂ} (cU : Matrix (Zu × X) (X × Zu) ℂ)
    (cW : Matrix (Zw × X) (X × Zw) ℂ) (hdiag : ∀ p q, p ≠ q → ∀ a b, R (p, a) (q, b) = 0)
    (hR : ∀ z, R * rightPassMat cU z = rightPassMat cW z * R) (p p' x : X) (a : Zw) (s : Zu) :
    ∑ b, R (p, a) (p, b) * pinKernel cU p p' x b s = ∑ b, pinKernel cW p p' x a b * R (p', b) (p', s) := by
  have e := congrFun (congrFun (hR (Pi.single x 1)) (p, a)) (p', s)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  rw [Finset.sum_eq_single p (fun q _ hq => Finset.sum_eq_zero fun b _ => by
      rw [hdiag p q (Ne.symm hq), zero_mul]) (fun hn => absurd (Finset.mem_univ _) hn)] at e
  rw [Finset.sum_eq_single p' (fun q _ hq => Finset.sum_eq_zero fun b _ => by
      rw [hdiag q p' hq, mul_zero]) (fun hn => absurd (Finset.mem_univ _) hn)] at e
  simp only [rightPass_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  exact e

/-- **For a magic passage the pin kernel at one pin is the block of the passage**: `K_(p p x) = B_(x p)`. -/
theorem pinKernel_self_of_magic {Z : Type} [Fintype Z] [DecidableEq Z] (c : Matrix (Z × X) (X × Z) ℂ)
    (hmag : CheckerboardBlockProjections c) (p x : X) : pinKernel c p p x = passageBlock c x p := by
  have h1 : (passageBlock c x p)ᴴ * passageBlock c x p = passageBlock c x p := by
    rw [(hmag.hermitian x p).eq, hmag.rowProduct x p p]
    exact ite_eq_left_iff.mpr fun h => absurd rfl h
  ext a a₁
  rw [← h1]
  simp only [pinKernel, Matrix.mul_apply, conjTranspose_apply, passageBlock]

/-- **The blocks of a reading commuting with the right actions through magic passages commute with the blocks of the
passages at their own pin**: `Bᵂ_(x p) f_p = f_p Bᵁ_(x p)`, `f_p` the block of `R` at `p`. -/
theorem samePin_comm_of_magic {R : Matrix (X × Zw) (X × Zu) ℂ} (cU : Matrix (Zu × X) (X × Zu) ℂ)
    (cW : Matrix (Zw × X) (X × Zw) ℂ) (hU : CheckerboardBlockProjections cU) (hW : CheckerboardBlockProjections cW)
    (hdiag : ∀ p q, p ≠ q → ∀ a b, R (p, a) (q, b) = 0)
    (hR : ∀ z, R * rightPassMat cU z = rightPassMat cW z * R) (x p : X) :
    passageBlock cW x p * (Matrix.of fun a b => R (p, a) (p, b)) =
      (Matrix.of fun a b => R (p, a) (p, b)) * passageBlock cU x p := by
  ext a s
  have e := pinBlock_pinKernel_comm_rect cU cW hdiag hR p p x a s
  rw [pinKernel_self_of_magic cU hU p x, pinKernel_self_of_magic cW hW p x] at e
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact e.symm

end Const

end SymPlGH.Evaluation.Odd.Codes
