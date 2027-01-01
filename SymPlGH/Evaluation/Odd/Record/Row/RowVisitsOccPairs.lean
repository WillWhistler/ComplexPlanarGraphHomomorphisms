module

public import SymPlGH.Evaluation.Odd.Record.LiftedWalkPairs
public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes
public import SymPlGH.Evaluation.Odd.Record.UnionTabShiftP

/-!
# The pairs of the occurrence variables along the visits of the text

Lemmas 14.34 and 14.36, in the labelled frame of Lemma 13.27 (the stored list
of a component is the pair `(g, t)` of the semidirect product).

The arms of a visit read the parts of its tuple at the right lifts at which the pairs of the occurrence variables are
read (`OccPairsIn`): a composite at its own right lift, the left arm of a tensor product at the left lift of the output
of the right arm. So when the pairs of the occurrence variables of the root visit lie in a subgroup, so do those of
every visit reached from it (`RowVisits.occPairsIn`); with `topPair_mem` the pair of the top label of every reached
visit with its twist lies in the subgroup. At a word subdivision the change of lift of the left outer identity
(`stripTwistOf`) is the twist of the right arm (`stripTwistOf_permLift_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Visits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} {φ : H →* MulAut R.Perms}
  {Γ : Subgroup (R.Perms ⋊[φ] H)}

/-- **The pairs of the occurrence variables of every visit reached from a root lie in the subgroup when those of the
root do** (Lemma 13.27): the arms of a visit read the parts of its tuple at the lifts of `OccPairsIn`. -/
theorem RowVisits.occPairsIn {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (h : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (z : Z)
    (h₀ : OccPairsIn code inProgram outP Γ v₀.node (v₀.y z) v₀.ρ) : OccPairsIn code inProgram outP Γ v.node (v.y z) v.ρ := by
  induction h with
  | root => exact h₀
  | compL _ hn _ ih =>
      rw [hn] at ih
      exact ih.1
  | compR _ hn _ ih =>
      rw [hn] at ih
      exact ih.2
  | tensorL _ hn ih =>
      rw [hn] at ih
      exact ih.1
  | tensorR _ hn ih =>
      rw [hn] at ih
      exact ih.2

end Visits

section Twist

variable {H : Type} [Group H]

/-- **The change of lift at a left outer identity is the twist of the right arm** (Lemma 13.25): when the
input of the right arm `Cc ⊗ id w₂` has the inverse permutation `π⁻¹` of the node of the key, the change of lift from
the copy at the left lift `permLift p ρ` of the identity to the copy at the right lift `ρ` read backward is the twist
`permTwist` of the arm, `p` its output permutation. -/
theorem stripTwistOf_permLift_false (π p q ρ : H) (hq : q = π⁻¹) :
    stripTwistOf π (permLift p ρ) ρ false = permTwist q p ρ := by
  subst hq
  simp only [stripTwistOf, permLift, permTwist, Bool.false_eq_true, ite_false]
  group

end Twist

end SymPlGH.Evaluation.Odd.Record
