module

public import SymPlGH.Evaluation.Odd.Record.LiftedTopWords
public import SymPlGH.Even.Direct.Replay.ReplayOracleElim

/-!
# The list of a node with its twist at the lifts

Lemma 14.34.

At a right lift `ρ` the list of a node, read in the group of the members `G ⋊ H`, is its top label at `ρ` with its
twist (`eval_rootTerm_lifted`): an occurrence its variable with the twist of its words at its own right lift; a
composite the list of its second arm after the list of its first, the twist of the second arm acting on the top label
of the first; a tensor product the list of its first arm at the left lift of the output of the second arm before the
list of the second arm. The twists compose by `permTwist_comp` and `permTwist_tensor`, the top labels by `topCL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (φ : H →* MulAut R.Perms) {d : ℕ} (code : R.Perms ↪ Fin d) (inProgram outP : CExpr S → H)

/-- **The permutations of the words of a node compose** (Lemma 14.34): the input of the second arm of a composite is
the output of its first, a tensor product has the products of the permutations of its arms, and every node other than
an occurrence has the same permutation on its two sides. -/
def PermsL : CExpr S → Prop
  | .occ _ => True
  | .comp f g => PermsL f ∧ PermsL g ∧ inProgram (.comp f g) = inProgram f ∧ outP (.comp f g) = outP g ∧ inProgram g = outP f
  | .tensor f g => PermsL f ∧ PermsL g ∧ inProgram (.tensor f g) = inProgram g * inProgram f ∧ outP (.tensor f g) = outP g * outP f
  | c => inProgram c = outP c

/-- **The leaves of a node at a right lift**: every occurrence has as leaf its variable read off the tuple with the
twist of its words at its own right lift. -/
def LeavesL (leaf : ℕ → R.Perms ⋊[φ] H) : CExpr S → ℕ → List (Fin d) → H → Prop
  | .occ k, base, y, ρ => leaf base = SemidirectProduct.inl (topCL code (fun t g => φ t g) inProgram outP (.occ k) y ρ) *
      SemidirectProduct.inr (permTwist (inProgram (.occ k)) (outP (.occ k)) ρ)
  | .comp f g, base, y, ρ => LeavesL leaf f base (y.take (nVars f)) ρ ∧
      LeavesL leaf g (base + (CExpr.varKinds f).length) (y.drop (nVars f)) ρ
  | .tensor f g, base, y, ρ => LeavesL leaf f base (y.take (nVars f)) (permLift (outP g) ρ) ∧
      LeavesL leaf g (base + (CExpr.varKinds f).length) (y.drop (nVars f)) ρ
  | _, _, _, _ => True

/-- In the semidirect product, `(inl a * inr t) * (inl b * inr s)` is `inl (a * φ t b) * inr (t *
    s)`. -/
theorem inl_inr_mul (a b : R.Perms) (t s : H) :
    (SemidirectProduct.inl a * SemidirectProduct.inr t : R.Perms ⋊[φ] H) *
        (SemidirectProduct.inl b * SemidirectProduct.inr s) =
      SemidirectProduct.inl (a * φ t b) * SemidirectProduct.inr (t * s) := by
  ext <;> simp

/-- **The list of a node at a right lift is its top label with its twist** (Lemma 14.34). -/
theorem eval_rootTerm_lifted (leaf fr : ℕ → R.Perms ⋊[φ] H) :
    ∀ (c : CExpr S) (base : ℕ) (y : List (Fin d)) (ρ : H), PermsL inProgram outP c → LeavesL φ code inProgram outP leaf c base y ρ →
      (rootTerm c base).eval leaf fr =
        SemidirectProduct.inl (topCL code (fun t g => φ t g) inProgram outP c y ρ) *
          SemidirectProduct.inr (permTwist (inProgram c) (outP c) ρ)
  | .occ k, base, y, ρ, _, h => h
  | .comp f g, base, y, ρ, ⟨pf, pg, hin, hout, hj⟩, ⟨lf, lg⟩ => by
      simp only [rootTerm, AccTerm.eval]
      rw [eval_rootTerm_lifted leaf fr g _ _ ρ pg lg, eval_rootTerm_lifted leaf fr f base _ ρ pf lf, hin, hout, hj,
        permTwist_comp (inProgram f) (outP f) (outP g) ρ, inl_inr_mul]
      rfl
  | .tensor f g, base, y, ρ, ⟨pf, pg, hin, hout⟩, ⟨lf, lg⟩ => by
      simp only [rootTerm, AccTerm.eval]
      rw [eval_rootTerm_lifted leaf fr f base _ _ pf lf, eval_rootTerm_lifted leaf fr g _ _ ρ pg lg, hin, hout,
        permTwist_tensor, inl_inr_mul]
      rfl
  | .read _, _, _, ρ, h, _ => by simp [rootTerm, AccTerm.eval, topCL, show _ = _ from h, permTwist_self]
  | .select _, _, _, ρ, h, _ => by simp [rootTerm, AccTerm.eval, topCL, show _ = _ from h, permTwist_self]
  | .table _ _ _, _, _, ρ, h, _ => by simp [rootTerm, AccTerm.eval, topCL, show _ = _ from h, permTwist_self]
  | .identity _, _, _, ρ, h, _ => by simp [rootTerm, AccTerm.eval, topCL, show _ = _ from h, permTwist_self]
  | .cup _, _, _, ρ, h, _ => by simp [rootTerm, AccTerm.eval, topCL, show _ = _ from h, permTwist_self]
  | .cap _, _, _, ρ, h, _ => by simp [rootTerm, AccTerm.eval, topCL, show _ = _ from h, permTwist_self]

end Root

end SymPlGH.Record.Direct
