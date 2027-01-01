module

public import SymPlGH.Paper.Section14PlusKeyGateNotation
public import SymPlGH.Paper.Section14PlusKeyGateTensor

/-! # Interchange and identity laws for the lifted gate calculus -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


theorem comp_assoc (a b c : GateValue C) (h : a.tgt = b.src) (k : b.tgt = c.src) :
    (a ≫ₗ b) ≫ₗ c = a ≫ₗ b ≫ₗ c := by
  rw [comp_eq (show (a ≫ₗ b).tgt = c.src by rw [tgt_comp h,k]),
    comp_eq (show a.tgt = (b ≫ₗ c).src by rw [src_comp k,h])]
  simp only [comp_eq h, comp_eq k]
  refine ext rfl rfl fun ρ => heq_of_eq ?_
  simp only [compOf, Matrix.mul_assoc]

@[simp] theorem ids_comp (a : GateValue C) : ids C a.src ≫ₗ a = a := by
  rw [comp_eq (show (ids C a.src).tgt = a.src from rfl)]
  refine ext rfl rfl fun ρ => heq_of_eq ?_
  change a.value ρ * castWord T rfl * (ids C a.src).value ρ = a.value ρ
  rw [ids_val, castWord_rfl]
  exact (Matrix.mul_one (a.value ρ * 1)).trans (Matrix.mul_one (a.value ρ))

@[simp] theorem comp_ids (a : GateValue C) : a ≫ₗ ids C a.tgt = a := by
  rw [comp_eq (show a.tgt = (ids C a.tgt).src from rfl)]
  refine ext rfl rfl fun ρ => heq_of_eq ?_
  change (ids C a.tgt).value ρ * castWord T rfl * a.value ρ = a.value ρ
  rw [ids_val, castWord_rfl]
  have hi : (1 : Matrix (R.Reg × WordIdx T.dim a.tgt) (R.Reg × WordIdx T.dim a.tgt) L.K) * 1 * a.value ρ = a.value ρ := by rw [Matrix.mul_one, Matrix.one_mul]
  exact hi

theorem castWord_sq (C : GateData T S) {u u' v v' : List (Fin n)} (h : u = v) (k : u' = v') (ρ : H) :
    GateSq T C.laws ρ (castWord T h) (castWord T k) (castWord T (congrArg₂ List.append h k)) := by
  subst v v'
  exact GateSq.id T C.laws ρ u u'

theorem tensor_comp (a b c d : GateValue C) (h : a.tgt = c.src) (k : b.tgt = d.src) :
    (a ⊠ₗ b) ≫ₗ (c ⊠ₗ d) = (a ≫ₗ c) ⊠ₗ (b ≫ₗ d) := by
  have hk : (a ⊠ₗ b).tgt = (c ⊠ₗ d).src := congrArg₂ List.append h k
  rw [comp_eq hk, comp_eq h, comp_eq k]
  refine ext rfl rfl fun ρ => heq_of_eq ?_
  have hab := tensor_sq a b ρ
  have hl : leftLift T.σ b.tgt ρ = leftLift T.σ d.tgt ρ := by
    unfold leftLift
    rw [k, d.perm]
  rw [hl] at hab
  exact (hab.mul ((castWord_sq C h k ρ).mul (tensor_sq c d ρ))).unique
    (tensor_sq (a.compOf c h) (b.compOf d k) ρ)


end GateValue
end SymPlGH.Paper.StepsDiscs
