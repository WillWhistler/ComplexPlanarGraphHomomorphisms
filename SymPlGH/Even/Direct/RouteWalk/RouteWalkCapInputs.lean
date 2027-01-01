module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitsFlow
public import SymPlGH.Even.Direct.TD.TDOracleCapShapes

/-!
# The inputs of the read caps reached by the walk are their oracle words

See Lemmas 14.36 and 14.37, read in the labelled frame of Lemma 13.25.

Where the flow condition of the walk at the root asks the input condition at the caps (`InputCT`) on an oracle, every
cap reached from the root has its input at the oracle word of the cap (`rowVisits_inputCT_of_flowIL`). The flow
condition passes from the root to the cap (`EvenProg.rowVisits_cap_of_flowIL`), and the input condition reads the
oracle only at the offset of the cap (`inputCT_cap_of_eq`). That offset lies below the word nodes of the root
(`EvenProg.rowVisits_cap_off_lt`), so the condition passes to every oracle with the same values there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Caps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {readers : Fin R₀.letters → ℕ} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {ws : WordProgram}
  {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) →
    List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers RT.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R₀.signature.coupons → Bool} {isIslandC : CExpr R₀.signature → Bool} {z : Z}
  {C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin R₀.letters → H}

/-- **The input of every read cap reached by the walk is its oracle word** (Section 12): where the flow condition
of the walk holds at the root, and it asks at every cap the input condition on the oracle `Or`, the input selection of
every cap reached from the root satisfies the input condition on every oracle `Or'` agreeing with `Or` below the word
nodes of the root. -/
theorem rowVisits_inputCT_of_flowIL (PT : DecoProgram) (DT : DecoReading RT) (trLabel : ℕ)
    (tm : (AL z).Sel → DecoSel RT RT.Perms) {Or Or' Ir Ir' : ℕ → DecoSel RT RT.Perms}
    (hinC : ∀ f g, inProgram (.comp f g) = inProgram f) (hinT : ∀ f g, inProgram (.tensor f g) = inProgram g * inProgram f)
    (hact1 : ∀ t, act t 1 = 1)
    (take_move : ∀ k g l σ, (AL z).take k ((AL z).move g l σ) = (AL z).move g l ((AL z).take k σ))
    (drop_move : ∀ k g l σ, (AL z).drop k ((AL z).move g l σ) =
      (AL z).move g (wordPerm lift ((((AL z).den σ).take k).map Sigma.fst) * l) ((AL z).drop k σ))
    (move_move_lift : ∀ a b l l' σ, (AL z).move a l' ((AL z).move b l σ) = (AL z).move (a * act (l'⁻¹ * l) b) l' σ)
    (hact' : ∀ g, act 1 g = g)
    (hrel : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H)
      (σ : (AL z).Sel), isIslandC (.comp f g) = false → occReadNode carries f g = false →
      EvenProg.FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift (.comp f g) y off ρ h t σ →
      (AL z).move 1 (permLift (inProgram g) ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ
        ((AL z).move h (permLift (inProgram f) ρ) σ)) =
        outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ ((AL z).move h (permLift (inProgram f) ρ) σ))
    {v₀ : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d} {h₀ : RT.Perms} {s₀ : H} {σ₀ : (AL z).Sel}
    (hmv₀ : (AL z).move h₀ (permLift (inProgram v₀.node) v₀.ρ) σ₀ = v₀.σ z)
    (hfl₀ : EvenProg.FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (v₀.y z) v₀.off
      v₀.ρ h₀ s₀ σ₀)
    (hC : ∀ w y' off ρ h t σ, C (.cap w) y' off ρ h t σ →
      InputCT (R₀ := R₀) PT DT trLabel Or Ir (.cap w) off 1 (tm ((AL z).move h (permLift (inProgram (.cap w)) ρ) σ)))
    (hOr : ∀ off, off < v₀.off + nWord v₀.node → Or off = Or' off)
    {v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v) {w : ℕ × Bool} (hn : v.node = .cap w) :
    InputCT (R₀ := R₀) PT DT trLabel Or' Ir' (.cap w) v.off 1 (tm (v.σ z)) := by
  have h := EvenProg.rowVisits_cap_of_flowIL hinC hinT hact1 take_move drop_move move_move_lift hact' hrel hmv₀ hfl₀
    (fun w off _ σ => InputCT (R₀ := R₀) PT DT trLabel Or Ir (.cap w) off 1 (tm σ)) hC hv hn
  exact inputCT_cap_of_eq PT DT trLabel w v.off 1 _ (hOr v.off (EvenProg.rowVisits_cap_off_lt hv hn)) h

end Caps

end SymPlGH.Record.Direct
