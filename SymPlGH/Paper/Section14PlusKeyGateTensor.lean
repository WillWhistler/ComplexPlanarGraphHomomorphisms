module

public import SymPlGH.Paper.Section14PlusKeyGateData
public import SymPlGH.Paper.Section14PlusKeyGateUnit

/-! # Tensor products of gate values at all lifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

variable (C : GateData T S) {u v u' v' : List (Fin n)}

@[simp] theorem ids_src (u : List (Fin n)) : (ids C u).src = u := rfl
@[simp] theorem ids_tgt (u : List (Fin n)) : (ids C u).tgt = u := rfl

@[simp] theorem eval_src (e : Expr S u v) (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v) : (eval C e ℓ h hp).src = u := rfl

@[simp] theorem eval_tgt (e : Expr S u v) (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v) : (eval C e ℓ h hp).tgt = v := rfl

variable {C}

@[simp] theorem tensor_src (a b : GateValue C) : (a.tensor b).src = a.src ++ b.src := rfl
@[simp] theorem tensor_tgt (a b : GateValue C) : (a.tensor b).tgt = a.tgt ++ b.tgt := rfl

theorem tensor_assoc (a b c : GateValue C) :
    (a.tensor b).tensor c = a.tensor (b.tensor c) := by
  refine GateValue.ext (List.append_assoc _ _ _) (List.append_assoc _ _ _) (fun ρ => ?_)
  have h := a.tensor_sq (b.tensor c) ρ
  rw [show leftLift T.σ (b.tensor c).tgt ρ = leftLift T.σ b.tgt (leftLift T.σ c.tgt ρ)
      from leftLift_append T.σ b.tgt c.tgt ρ] at h
  exact GateSq.assoc (a.tensor_sq b (leftLift T.σ c.tgt ρ)) ((a.tensor b).tensor_sq c ρ)
    (b.tensor_sq c ρ) h c.perm

theorem ids_tensor_ids (C : GateData T S) (u v : List (Fin n)) :
    (ids C u).tensor (ids C v) = ids C (u ++ v) := by
  refine GateValue.ext rfl rfl (fun ρ => heq_of_eq ?_)
  have h := tensor_sq (ids C u) (ids C v) ρ
  rw [ids_val, ids_val] at h
  rw [ids_val]
  exact h.unique (GateSq.id T C.laws ρ u v)

theorem ids_nil_tensor (a : GateValue C) : (ids C []).tensor a = a := by
  refine GateValue.ext rfl rfl (fun ρ => ?_)
  have h := tensor_sq (ids C []) a ρ
  rw [ids_val] at h
  exact h.nil_left

theorem tensor_ids_nil (a : GateValue C) : a.tensor (ids C []) = a := by
  refine GateValue.ext (List.append_nil _) (List.append_nil _) (fun ρ => ?_)
  have h := tensor_sq a (ids C []) ρ
  rw [show leftLift T.σ (ids C []).tgt ρ = ρ from leftLift_nil T.σ ρ, ids_val] at h
  exact h.nil_right

/-- Evaluate a tensor as the product of its two evaluated arms, with the original labels. -/
theorem eval_tensor (C : GateData T S) (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms C.readers (.tensor f g)) (h : LabOne (.tensor f g) ℓ)
    (hf : wordPerm T.σ u = wordPerm T.σ v) (hg : wordPerm T.σ u' = wordPerm T.σ v') :
    eval C (.tensor f g) ℓ h (by rw [wordPerm_append, wordPerm_append, hf, hg]) =
      (eval C f ℓ.2.1 h.2.1 hf).tensor (eval C g ℓ.2.2 h.2.2 hg) := by
  refine GateValue.ext rfl rfl (fun ρ => heq_of_eq ?_)
  have hs := gateSq_unitL (hreaders := C.hr) C.ha C.ht ρ f g ℓ (C.consistent (.tensor f g) ℓ h ρ) h.2.2.top
    (by rw [nodeTwist_eq, hg, mul_inv_cancel, mul_one, inv_mul_cancel])
  exact hs.unique (tensor_sq (eval C f ℓ.2.1 h.2.1 hf) (eval C g ℓ.2.2 h.2.2 hg) ρ)


end GateValue
end SymPlGH.Paper.StepsDiscs
