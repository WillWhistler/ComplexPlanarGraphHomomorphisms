module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The root of a code passes a restricted cable

Lemma 14.13: the cable of a passage through the matrix host
fixes `Ω = η η*` (the unit flips), commutes with the projection on the code (the restriction slides along
the atom chart), and the projection of `Ω` on the code is a nonzero multiple of the vacuum atom. Hence the
vacuum atom passes the restricted cable: every block of the restriction fixes or kills the root
coordinate.

* `restrictedCable_rootFlip`: the matrix statement.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition Matrix
open scoped Matrix

variable {X Atom D : Type} [Fintype X] [Fintype Atom] [DecidableEq Atom]
  [DecidableEq D]

/-- **The root passes the restricted cable** (Section 13): if the blocks of a cable `M` fix
`ω` (or kill it off the diagonal), the restriction `S` slides along an isometric chart `B`, the blocks of
`M` and of `S` are Hermitian, and `B* ω` is a nonzero multiple of the root coordinate, then every block of
`S` fixes the root coordinate on the diagonal and kills it off the diagonal. -/
theorem restrictedCable_rootFlip (M : Matrix (X × D) (D × X) ℂ) (S : Matrix (Atom × D) (D × Atom) ℂ)
    (B : Matrix X Atom ℂ) (iso : Bᴴ * B = 1)
    (slide : ∀ a b, passageBlock M a b * B = B * passageBlock S a b)
    (hermM : ∀ a b, (passageBlock M a b).IsHermitian) (hermS : ∀ a b, (passageBlock S a b).IsHermitian)
    (ω : X → ℂ) (fix : ∀ a b, passageBlock M a b *ᵥ ω = if a = b then ω else 0)
    (root : Atom) (c : ℂ) (cLive : c ≠ 0) (read : Bᴴ *ᵥ ω = c • Pi.single root 1) (a b : D) :
    passageBlock S a b *ᵥ Pi.single root 1 = if a = b then Pi.single root 1 else 0 := by
  let e : Atom → ℂ := Pi.single root 1
  have adj : Bᴴ * passageBlock M a b = passageBlock S a b * Bᴴ := by
    have h := congrArg Matrix.conjTranspose (slide a b)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hermM a b).eq, (hermS a b).eq] at h
  have be : e = c⁻¹ • (Bᴴ *ᵥ ω) := by
    rw [read, smul_smul, inv_mul_cancel₀ cLive, one_smul]
  have inner : passageBlock S a b *ᵥ (Bᴴ *ᵥ ω) = if a = b then Bᴴ *ᵥ ω else 0 := by
    rw [Matrix.mulVec_mulVec, ← adj, ← Matrix.mulVec_mulVec, fix]
    split_ifs <;> simp
  have onChart : B *ᵥ (passageBlock S a b *ᵥ e) = B *ᵥ (if a = b then e else 0) := by
    rw [be, Matrix.mulVec_smul, inner]
    split_ifs <;> simp
  have cancel := congrArg (fun v => Bᴴ *ᵥ v) onChart
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.one_mulVec] at cancel
  exact cancel

end SymPlGH.Record.Direct
