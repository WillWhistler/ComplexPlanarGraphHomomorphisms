module

public import SymPlGH.Evaluation.Frames.SlotLiteral
public import SymPlGH.Evaluation.Odd.Structure.OuterOpening
public import SymPlGH.Evaluation.Odd.Fine.PassesLiteral

/-!
# The positions of the joint old opening pass the carriers that pass their points (Section 15)

Lemma 15.16 (`z^L_l` commutes with `N`; `z_c` is central in `calA`; the point projections `z_c = z^L_l z^R_r` of
the joint old opening), Lemma 13.19 (opened points).

A position of the joint old opening is the left multiplication by the image `γ_i(x)` of a point `x`
of a code at a slot `i` (`F.compSlotImage`). If the passage of that code through a carrier passes the
point `x` literally (every block at input `x` is the delta of the output), and the position is
central, then its right action on the opened carrier is its left action
(`OuterOpening.position_passesCarrier`): the position commutes with the opened object. For the
carrier `D_L`, passed by `O_R` by the literal exchange (Theorem 15.11), this is M4: `z^R_j` is central
in `calA`; for `A_L` and the point of `O_L` it is Lemma 15.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.OuterOpening

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **A central position whose point the code passes literally commutes with the opened
carrier** (Lemma 15.16). -/
theorem position_passesCarrier (P : F.Carrier Y) (s : σ) (x : F.X s) (i : Fin (O.n + 2))
    (hx : ∀ x', passageBlock (P.pass s) x' x = if x' = x then 1 else 0)
    (central : ∀ T ∈ O.refAlg, frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) * T =
      T * frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i)) :
    PassesCarrier O.mul O.res.unitCol (O.pass P)
      (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i)) := by
  set z := F.compSlotImage O.sort O.res ⟨s, x⟩ i
  have hz : frobeniusLeftAction O.mul z ∈ O.refAlg :=
    frobeniusLeftAction_intertwines O.mul z O.laws.assoc
  have hzη : frobeniusLeftAction O.mul z * O.res.unitCol = z := leftAction_unit O.laws z
  have plit := O.res.passesLit_compSlotImage F P ⟨s, x⟩ i (F.fusedPass_literal_of_code P s x hx)
  refine passesCarrier_of_literal O.laws (O.pass_unitary P).1 (O.pass_mul P) hz central ?_
  intro y' t y₁
  rw [hzη]
  have h := congrFun (congrFun (plit (Matrix.of fun y (_ : Unit) => if y = y₁ then (1 : ℂ) else 0))
    (y', t)) ((), ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul,
    zero_mul] at h
  rw [← h]

end SymPlGH.Evaluation.Odd.OuterOpening
