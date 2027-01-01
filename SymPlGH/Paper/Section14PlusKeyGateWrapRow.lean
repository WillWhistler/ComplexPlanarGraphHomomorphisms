module

public import SymPlGH.Paper.Section14PlusKeyGateStart
public import SymPlGH.Paper.Section14PlusKeyGateAt

/-! # The row of the original wrapped disc from a crossing fold -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

open RecordDatum
variable {C : GateData T S}
  {wP wP' Lw Rd Cw up vd : List (Fin n)} {eP : Expr S wP wP'} {cupE : Expr S [] Cw}
  {chiE : Expr S (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd}
  {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw} {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b}
  (ML : MultLines M hsize) {α : Type} (next : α → H × Fin M.blocks → H × Fin M.blocks)
  (Ω : α → H × Fin M.blocks → M.PRow →ₗ[L.K] M.PRow)

set_option maxHeartbeats 1600000 in
/-- Start at the three gates of the original wrap and compose the maps of the
successive letters. The port word is recovered from the evaluated gate. -/
theorem PeelsAt.wrap_row {p : List (Fin n)} {xs : List α} (ρ : H)
    (μ : Expr.Labels R.Perms C.readers (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁))
    (hμ : Good C ρ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) μ)
    (hg : WrapGateOne μ)
    (hp : wordPerm T.σ wP = wordPerm T.σ wP') (hc : wordPerm T.σ [] = wordPerm T.σ Cw)
    (hx : wordPerm T.σ (wP' ++ Lw) = wordPerm T.σ (Lw ++ up))
    (tL tR t : TSel C.readers)
    (hL : tL.letters = Lw) (hR : TSel.letters tR.reverse = Rd) (ht : t.letters = vd)
    (c : Fin M.blocks)
    (hl : ∀ x ∈ T.selWord C.readers C.hr (bandFront tL t tR)
        (leftLift T.σ (Lw ++ (vd ++ Rd)) ρ), M.isLine x.1)
    (hch : BandChain T C.readers C.hr tR ρ c)
    (h : PeelsAt ML next Ω up vd (Expr.top ed (wrapYInner μ)) ρ p tL tR
      (wrapGate (eval C eP μ.2.1.2.1 hg.1.2.1 hp) (eval C cupE μ.2.1.2.2 hg.1.2.2 hc)
        (eval C chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 hg.2.2.1 hx) Rd) xs) :
    stationRow ML T C.mat C.A C.readers C.hr ρ _ μ (bandFront tL t tR)
        ((letters_front tL tR t ht).trans (by rw [hL, hR])) c =
      linComp (threadMaps next Ω xs (ρ,c))
        (stationRow ML T C.mat C.A C.readers C.hr (bandInLift T C.readers tR ρ)
          ed (wrapYInner μ) t ht (bandInStation T C.readers C.hr tR ρ c)) := by
  subst Lw Rd
  have hs : p = wP ++ [] := by
    refine h.boundary.1.symm.trans ?_
    unfold wrapGate
    rw [src_comp (by exact h₁.symm)]
    rfl
  subst p
  let F := present _ h.boundary.1 h.boundary.2
  have hF := present_toValue _ h.boundary.1 h.boundary.2
  exact (Rep.row_start ML ρ μ hμ hg hp hc hx F hF _ (letters_front tL tR t ht) c).trans
    (h.row ed (wrapYInner μ) t ht F hF c (wrapYInner_consistent hμ) hl hch)


end GateValue
end SymPlGH.Paper.StepsDiscs
