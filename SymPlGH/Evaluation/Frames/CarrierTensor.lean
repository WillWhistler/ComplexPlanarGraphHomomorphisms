module

public import SymPlGH.Evaluation.Frames.CodeFamily
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.ProbeHalfBraidRestriction

/-!
# The tensor product of two carriers (Lemma 13.19)

See Lemma 13.19 (crossings extend to words by cabling: a code passes a word of carriers
letter by letter) and Lemma 15.16 (`E = End(V) = V ⊗ Vᵛ` as a carrier of the old
reference).

For two carriers `X`, `Y` of a code family, every code passes `X × Y` by passing `X` and then `Y`
(`successiveCarrierPassage`); the passage is unitary and magic and keeps the half-braids
(`successiveCarrierPassage_unitary`, `CheckerboardBlockProjections.successiveCarrier`,
`ProbeHalfBraid.successiveCarrier`): `CodeFamily.Carrier.tensor`.

A subspace of a carrier, given by an isometry `J` whose range every block of every code passage
keeps, is a carrier with the compressed blocks `Jᴴ B J` (`CodeFamily.Carrier.restrict`): the
compressed blocks are again a magic array of projections, and the half-braids restrict
(`ProbeHalfBraid.restrict`). In the proof of Lemma 15.16: `Z_R` is such a subspace of `End(V)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The tensor product of two carriers**: every code passes `X` and then `Y`. -/
def tensor (P : F.Carrier X) (P' : F.Carrier Y) : F.Carrier (X × Y) where
  pass s := successiveCarrierPassage (P.pass s) (P'.pass s)
  unitary s := successiveCarrierPassage_unitary (P.pass s) (P'.pass s) (P.unitary s).1
    (P.unitary s).2 (P'.unitary s).1 (P'.unitary s).2
  magic s := (P.magic s).successiveCarrier (P'.magic s)
  braid s t := (P.braid s t).successiveCarrier (P'.braid s t)

/-- The passage of a tensor product of carriers at a sort is the successive passage of the two
    factors' passages. -/
theorem tensor_pass (P : F.Carrier X) (P' : F.Carrier Y) (s : σ) :
    (P.tensor P').pass s = successiveCarrierPassage (P.pass s) (P'.pass s) := rfl

section Restrict

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The compressed passage `Jᴴ B J` of a code through a subspace. -/
def restrictPass {U : Type} (p : Matrix (Y × U) (U × Y) ℂ) (J : Matrix Y Z ℂ) :
    Matrix (Z × U) (U × Z) ℂ :=
  fun a b => (Jᴴ * passageBlock p a.2 b.1 * J) a.1 b.2

/-- Each block of a restricted passage is the conjugate `Jᴴ * block * J` of the corresponding block
    of the original passage. -/
theorem passageBlock_restrictPass {U : Type} (p : Matrix (Y × U) (U × Y) ℂ) (J : Matrix Y Z ℂ)
    (a b : U) : passageBlock (restrictPass p J) a b = Jᴴ * passageBlock p a b * J := rfl

/-- Restricting a passage with checkerboard block projections along an isometry `J` whose range is
    invariant under the blocks again gives checkerboard block projections. -/
theorem restrictPass_magic {U : Type} [Fintype U] [DecidableEq U] {p : Matrix (Y × U) (U × Y) ℂ}
    (h : CheckerboardBlockProjections p) (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1)
    (inv : ∀ a b, passageBlock p a b * J = J * (Jᴴ * passageBlock p a b * J)) :
    CheckerboardBlockProjections (restrictPass p J) where
  hermitian a x := by
    rw [passageBlock_restrictPass]
    have := h.hermitian a x
    unfold Matrix.IsHermitian at this ⊢
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, this, Matrix.mul_assoc]
  rowProduct a x z := by
    simp only [passageBlock_restrictPass]
    rw [show Jᴴ * passageBlock p a x * J * (Jᴴ * passageBlock p a z * J) =
        Jᴴ * passageBlock p a x * (J * (Jᴴ * passageBlock p a z * J)) by
          simp only [Matrix.mul_assoc], ← inv, ← Matrix.mul_assoc (Jᴴ * passageBlock p a x),
      Matrix.mul_assoc Jᴴ, h.rowProduct]
    split_ifs <;> simp
  columnProduct x a c := by
    simp only [passageBlock_restrictPass]
    rw [show Jᴴ * passageBlock p a x * J * (Jᴴ * passageBlock p c x * J) =
        Jᴴ * passageBlock p a x * (J * (Jᴴ * passageBlock p c x * J)) by
          simp only [Matrix.mul_assoc], ← inv, ← Matrix.mul_assoc (Jᴴ * passageBlock p a x),
      Matrix.mul_assoc Jᴴ, h.columnProduct]
    split_ifs <;> simp
  rowSum a := by
    simp only [passageBlock_restrictPass]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.rowSum a, Matrix.mul_one, iso]
  columnSum x := by
    simp only [passageBlock_restrictPass]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.columnSum x, Matrix.mul_one, iso]

/-- **A subspace kept by every code passage is a carrier.** -/
def restrict (P : F.Carrier Y) (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1)
    (inv : ∀ s a b, passageBlock (P.pass s) a b * J = J * (Jᴴ * passageBlock (P.pass s) a b * J)) :
    F.Carrier Z where
  pass s := restrictPass (P.pass s) J
  unitary s := (restrictPass_magic (P.magic s) J iso (inv s)).unitary
  magic s := restrictPass_magic (P.magic s) J iso (inv s)
  braid s t := (P.braid s t).restrict J iso (inv s) (inv t)

/-- The passage of a restricted carrier at a sort is the restriction of the original passage along
    `J`. -/
theorem restrict_pass (P : F.Carrier Y) (J : Matrix Y Z ℂ) (iso inv) (s : σ) :
    (P.restrict J iso inv).pass s = restrictPass (P.pass s) J := rfl

end Restrict

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
