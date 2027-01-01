module

public import SymPlGH.Paper.Section14PlusKeyGateReal

public import SymPlGH.Paper.Section14WrapCrossLetterStep

/-! # One letter at a time, with a bounded representative for the inner gate -/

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
variable {u v w p l r : List (Fin n)} {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b}
variable (ML : MultLines M hsize)

abbrev Rep.row (ρ : H) (l r : List (Fin n)) (F : Rep C p (l ++ (u ++ r))) (X : Expr S u w)
    (ξ : Expr.Labels R.Perms C.readers X) (t : TSel C.readers) (ht : t.letters = l ++ (w ++ r))
    (c : Fin M.blocks) :=
  stationRow ML T C.mat C.A C.readers C.hr ρ (outside l r F.expr X)
    (outLab C ρ l r F.expr X F.lab ξ) t ht c

set_option maxHeartbeats 1600000 in
theorem Rep.row_step (ρ : H) {b e : List (Fin n)} (fa da : Fin n)
    (hl : l = [fa] ++ b) (hr : r = e ++ [da])
    (F : Rep C p (l ++ (u ++ r))) (G : Rep C p ([fa] ++ (v ++ [da])))
    (g : Rep C v (b ++ (u ++ e))) (X : Expr S u w) (ξ : Expr.Labels R.Perms C.readers X)
    (hX : Good C (leftLift T.σ r ρ) X ξ)
    (h : F.toValue = G.toValue ≫ₗ ids C [fa] ⊠ₗ g.toValue ⊠ₗ ids C [da])
    (i : Fin (C.readers fa)) (j : Fin (C.readers da)) (t : TSel C.readers) (ht : t.letters = b ++ (w ++ e))
    (hw : TSel.letters ([⟨fa, i⟩] ++ (t ++ [⟨da, j⟩])) = l ++ (w ++ r))
    (hs : ∀ x ∈ T.selWord C.readers C.hr ([⟨fa, i⟩] ++ (t ++ [⟨da, j⟩]))
        (leftLift T.σ ([fa] ++ ((b ++ (w ++ e)) ++ [da])) ρ), M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T C.readers C.hr (leftLift T.σ [da] ρ) da j] c = some c₂) :
    F.row ML ρ l r X ξ _ hw c =
      wrapMap ML T C.mat C.A C.readers C.hr
        (ML.lmatM (T.typedVal C.laws C.mat C.A C.readers C.hr (leftLift T.σ p ρ * 1) ρ G.expr G.lab 1 1))
        ρ (leftLift T.σ ((b ++ (w ++ e)) ++ [da]) ρ) (Expr.top X ξ) fa da v i j c c₂
        (g.row ML (leftLift T.σ [da] ρ) b e X ξ t ht c₂) := by
  have hx : Good C (leftLift T.σ e (leftLift T.σ [da] ρ)) X ξ := by
    rw [← leftLift_append, ← hr]
    exact hX
  have hU := outside_nest C ρ hl hr F.expr G.expr g.expr X F.lab G.lab g.lab ξ
    F.one G.one g.one F.perm G.perm g.perm hX h
  have hg := outLab_good C (leftLift T.σ [da] ρ) b e g.expr X g.one hx
  have hc := outLab_good C ρ [fa] [da] G.expr _ G.one hg
  rw [← outLab_top C (leftLift T.σ [da] ρ) b e g.expr X ξ g.one]
  exact stationRow_letter_step ML C.ha C.ht ρ fa da _ _ _ _ _ hc (by simp [hl,hr]) hU
    i j t ht hw hs c c₂ hc₂


theorem Rep.row_nil (ρ : H) (F : Rep C p ([] ++ (u ++ []))) (X : Expr S u w)
    (ξ : Expr.Labels R.Perms C.readers X) (hX : Good C (leftLift T.σ [] ρ) X ξ)
    (h : F.toValue = ids C u) (t : TSel C.readers) (ht : t.letters = w) (c : Fin M.blocks) :
    F.row ML ρ [] [] X ξ t (by simpa using ht) c =
      stationRow ML T C.mat C.A C.readers C.hr ρ X ξ t ht c := by
  have he : p = u := congrArg GateValue.src h
  subst p
  have hh := outside_nil C ρ F.expr X F.lab ξ F.one F.perm hX h
  exact stationRow_eq_of_heq_unitL ML ρ (by simp) _ _ _ _ hh t _ c

theorem Rep.row_congr (ρ : H) (l r : List (Fin n)) {F F' : Rep C p (l ++ (u ++ r))} (X : Expr S u w)
    (ξ : Expr.Labels R.Perms C.readers X) (hX : Good C (leftLift T.σ r ρ) X ξ) (h : F.toValue = F'.toValue)
    (t : TSel C.readers) (ht : t.letters = l ++ (w ++ r)) (c : Fin M.blocks) :
    F.row ML ρ l r X ξ t ht c = F'.row ML ρ l r X ξ t ht c := by
  have hv : C.atLift ρ F.expr F.lab = C.atLift ρ F'.expr F'.lab := eq_of_heq (heq_value h ρ)
  have hc := outLab_good C ρ l r F.expr X F.one hX
  have hc' := outLab_good C ρ l r F'.expr X F'.one hX
  refine stationRow_eq_of_heq_unitL ML ρ rfl _ _ _ _ (heq_of_eq ?_) t ht c
  rw [T.unitL_comp C.ha ρ _ _ _ hc, T.unitL_comp C.ha ρ _ _ _ hc']
  exact congrArg (fun v => C.atLift ρ (.tensor (.id l) (.tensor X (.id r))) (LiftedLetters.sandLab l r X ξ) * v) hv


end GateValue
end SymPlGH.Paper.StepsDiscs
