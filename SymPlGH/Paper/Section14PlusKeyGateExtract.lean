module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusKeyGateNest
public import SymPlGH.Paper.Section14PlusKeyGateLab

/-! # Evaluation of the gate of a labelled wrap -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

variable (C : GateData T S)
variable {wP wP' Cw Lw Rd up vd : List (Fin n)}
  {eP : Expr S wP wP'} {cupE : Expr S [] Cw} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)}
  {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}

theorem wrapGateWordPerm (σ : Fin n → H) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (hp : wordPerm σ wP = wordPerm σ wP') (hc : wordPerm σ [] = wordPerm σ Cw)
    (hx : wordPerm σ (wP' ++ Lw) = wordPerm σ (Lw ++ up)) :
    wordPerm σ (wP ++ []) = wordPerm σ ((Lw ++ up) ++ Rd) := by
  calc
    _ = wordPerm σ (wP' ++ Cw) := by rw [wordPerm_append, wordPerm_append, hp, hc]
    _ = wordPerm σ ((wP' ++ Lw) ++ Rd) := congrArg (wordPerm σ) h₁.symm
    _ = _ := by rw [wordPerm_append, wordPerm_append σ (Lw ++ up), hx]

/-- Remove the middle cast and recover exactly the labelled port, cup and crossing. -/
theorem eval_wrapYGate (ℓ : Expr.Labels R.Perms C.readers (wrapYGate eP cupE (idsE Rd) chiE h₁))
    (h : LabOne _ ℓ)
    (hp : wordPerm T.σ wP = wordPerm T.σ wP') (hc : wordPerm T.σ [] = wordPerm T.σ Cw)
    (hx : wordPerm T.σ (wP' ++ Lw) = wordPerm T.σ (Lw ++ up)) :
    eval C _ ℓ h (wrapGateWordPerm T.σ h₁ hp hc hx) =
      wrapGate (eval C eP ℓ.2.1.2.1 h.2.1.2.1 hp) (eval C cupE ℓ.2.1.2.2 h.2.1.2.2 hc)
        (eval C chiE (castSourceLabInv h₁ _ ℓ.2.2).2.1 (one_castSource C h₁ _ _ h.2.2).2.1 hx) Rd := by
  have hp₁ : wordPerm T.σ (wP ++ []) = wordPerm T.σ (wP' ++ Cw) := by
    rw [wordPerm_append, wordPerm_append, hp, hc]
  have hp₂ := hp₁.symm.trans (wrapGateWordPerm T.σ h₁ hp hc hx)
  unfold wrapYGate wrapGate
  rw [eval_comp C _ _ ℓ h hp₁ hp₂, eval_castSource, eval_tensor C _ _ _ _ hp hc,
    eval_tensor C chiE (idsE Rd) _ _ hx rfl, eval_idsE]

theorem eval_bandCastOutLab {u v v' : List (Fin n)} (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C (bandCastOut hv e) (bandCastOutLab hv e ℓ) (bandCastOutLab_one hv e ℓ h)
        (hp.trans (congrArg (wordPerm T.σ) hv)) = eval C e ℓ h hp := by
  subst v'
  rfl

theorem eval_wrapYGateInLab {ed : Expr S up vd} (ρ : H)
    (μ : Expr.Labels R.Perms C.readers (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁))
    (hg : WrapGateOne μ)
    (hp : wordPerm T.σ wP = wordPerm T.σ wP') (hc : wordPerm T.σ [] = wordPerm T.σ Cw)
    (hx : wordPerm T.σ (wP' ++ Lw) = wordPerm T.σ (Lw ++ up)) :
    eval C _ (wrapYGateInLab T C.act ρ μ)
      (wrapYGateInLab_one T (RecordDatum.act_one_right C.laws C.ha) ρ μ hg)
      (wrapGateWordPerm T.σ h₁ hp hc hx) =
      wrapGate (eval C eP μ.2.1.2.1 hg.1.2.1 hp) (eval C cupE μ.2.1.2.2 hg.1.2.2 hc)
        (eval C chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 hg.2.2.1 hx) Rd := by
  rw [eval_wrapYGate C _ _ hp hc hx]
  refine congrArg (fun χ => wrapGate (eval C eP μ.2.1.2.1 hg.1.2.1 hp)
    (eval C cupE μ.2.1.2.2 hg.1.2.2 hc) χ Rd) ?_
  refine eval_congr C rfl rfl (HEq.refl _) (heq_of_eq ?_)
  exact congrArg (fun ℓ : Expr.Labels R.Perms C.readers (Expr.tensor chiE (idsE Rd)) => ℓ.2.1)
    (castSourceLabInv_castSourceLab h₁ _ (castSourceLabInv h₁ _ μ.2.2).2.1)

/-- Evaluate the regrouped, output-cast gate of the wrap at its original component labels.
The permutation of the unmatched part of the wrapped disc is unrestricted. -/
theorem eval_wrapYGateOutLab {ed : Expr S up vd} (ρ : H)
    (μ : Expr.Labels R.Perms C.readers (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁))
    (hg : WrapGateOne μ)
    (hp : wordPerm T.σ wP = wordPerm T.σ wP') (hc : wordPerm T.σ [] = wordPerm T.σ Cw)
    (hx : wordPerm T.σ (wP' ++ Lw) = wordPerm T.σ (Lw ++ up)) :
    eval C _ (wrapYGateOutLab T C.act ρ μ)
      (wrapYGateOutLab_one T (RecordDatum.act_one_right C.laws C.ha) ρ μ hg)
      ((wrapGateWordPerm T.σ h₁ hp hc hx).trans
        (congrArg (wordPerm T.σ) (List.append_assoc Lw up Rd))) =
      wrapGate (eval C eP μ.2.1.2.1 hg.1.2.1 hp) (eval C cupE μ.2.1.2.2 hg.1.2.2 hc)
        (eval C chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 hg.2.2.1 hx) Rd := by
  exact (eval_bandCastOutLab C (List.append_assoc Lw up Rd) _
    (wrapYGateInLab T C.act ρ μ) (wrapYGateInLab_one T (RecordDatum.act_one_right C.laws C.ha) ρ μ hg)
    (wrapGateWordPerm T.σ h₁ hp hc hx)).trans (eval_wrapYGateInLab C ρ μ hg hp hc hx)


end GateValue
end SymPlGH.Paper.StepsDiscs
