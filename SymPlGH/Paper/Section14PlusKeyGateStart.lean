module

public import SymPlGH.Paper.Section14PlusKeyGateRow
public import SymPlGH.Paper.Section14PlusKeyGateUnpack
public import SymPlGH.Paper.Section14PlusKeyGateExtract

/-! # Starting a crossing fold at the actual wrapped disc -/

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


open RecordDatum
variable {wP wP' Lw Rd Cw up vd : List (Fin n)}
  {eP : Expr S wP wP'} {cupE : Expr S [] Cw} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)}
  {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw} {ed : Expr S up vd}
  {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b}
variable (ML : MultLines M hsize)

set_option maxHeartbeats 1600000 in
theorem Rep.row_start (ρ : H)
    (μ : Expr.Labels R.Perms C.readers (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁))
    (hμ : Good C ρ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) μ)
    (hg : WrapGateOne μ)
    (hp : wordPerm T.σ wP = wordPerm T.σ wP') (hc : wordPerm T.σ [] = wordPerm T.σ Cw)
    (hx : wordPerm T.σ (wP' ++ Lw) = wordPerm T.σ (Lw ++ up))
    (F : Rep C (wP ++ []) (Lw ++ (up ++ Rd)))
    (h : F.toValue =
      wrapGate (eval C eP μ.2.1.2.1 hg.1.2.1 hp) (eval C cupE μ.2.1.2.2 hg.1.2.2 hc)
        (eval C chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 hg.2.2.1 hx) Rd)
    (t : TSel C.readers) (ht : t.letters = Lw ++ (vd ++ Rd)) (c : Fin M.blocks) :
    stationRow ML T C.mat C.A C.readers C.hr ρ _ μ t ht c =
      F.row ML ρ Lw Rd ed (wrapYInner μ) t ht c := by
  let G : Rep C (wP ++ []) (Lw ++ (up ++ Rd)) :=
    ⟨_,wrapYGateOutLab T C.act ρ μ,wrapYGateOutLab_one T (RecordDatum.act_one_right C.laws C.ha) ρ μ hg,
      (wrapGateWordPerm T.σ h₁ hp hc hx).trans (congrArg (wordPerm T.σ) (List.append_assoc Lw up Rd))⟩
  have hG : G.toValue = F.toValue := (eval_wrapYGateOutLab C ρ μ hg hp hc hx).trans h.symm
  refine Eq.trans ?_ (Rep.row_congr ML ρ Lw Rd ed (wrapYInner μ) (wrapYInner_consistent hμ) hG t ht c)
  exact stationRow_eq_of_heq_unitL ML ρ rfl _ _ _ _
    (heq_of_eq (unitL_wrapYE_unpack C.ha C.ht ρ μ hμ)) t ht c


end GateValue
end SymPlGH.Paper.StepsDiscs
