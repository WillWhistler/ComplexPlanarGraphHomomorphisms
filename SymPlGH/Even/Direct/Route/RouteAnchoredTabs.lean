module

public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive

/-!
# Anchored turn slots for two table clauses agreeing at the table nodes

Lemma 14.34, in the labelled frame of Lemma 14.24.

The carried positions, the strand compatibility and the anchoring of an expression at the lifts read the table clause
and the table output only at the table nodes of the expression. So two clauses and outputs agreeing there give the same
carried positions, the same compatibility and the same anchoring (`flowCL_congr_tab`, `strandCompatibleCL_congr_tab`,
`anchoredCL_congr_tab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tabs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC tabC' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- The table clauses and outputs agree at a table node. -/
def TabsAgree (l : ℕ) (s t : ℕ × Bool) : Prop :=
  (∀ ρ τ σ, tabC' l s t ρ τ σ ↔ tabC l s t ρ τ σ) ∧ ∀ ρ τ σ, tabF' l s t ρ τ σ = tabF l s t ρ τ σ

/-- **The carried positions for two table outputs agreeing at the table nodes are equal.** -/
theorem flowCL_congr_tab : ∀ (c : CExpr R₀.signature), c.TablesAll (TabsAgree tabC tabC' tabF tabF') →
    ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF' ρ c y t σ =
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t σ
  | .comp f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL, flowCL_congr_tab f h.1, flowCL_congr_tab g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL, flowCL_congr_tab f h.1, flowCL_congr_tab g h.2]
  | .table _ _ _, h, ρ, y, t, σ => h.2 ρ t σ
  | .occ _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _ => rfl

/-- **The strand compatibility for two table clauses and outputs agreeing at the table nodes is the same.** -/
theorem strandCompatibleCL_congr_tab : ∀ (c : CExpr R₀.signature), c.TablesAll (TabsAgree tabC tabC' tabF tabF') →
    ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC' tabF' ρ c y t σ ↔
        T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ
  | .comp f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL,
        flowCL_congr_tab T hreaders code act inProgram outP X ws letterCup couponOutL tabC tabC' tabF tabF' f h.1,
        strandCompatibleCL_congr_tab f h.1, strandCompatibleCL_congr_tab g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL, strandCompatibleCL_congr_tab f h.1,
        strandCompatibleCL_congr_tab g h.2]
  | .table _ _ _, h, ρ, y, t, σ => h.1 ρ t σ
  | .occ _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _, _ => Iff.rfl

/-- **Anchored turn slots for one table clause and output are anchored for a second agreeing at the table nodes.** -/
theorem anchoredCL_congr_tab (intl : ℕ → Word → Word → List ℕ) (ρ : H) (c : CExpr R₀.signature)
    (h : c.TablesAll (TabsAgree tabC tabC' tabF tabF'))
    (hA : T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ c) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC' tabF' intl ρ c := by
  intro y t t' ht ht' hy hc hc' hi
  rw [strandCompatibleCL_congr_tab T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabC' tabF
    tabF' c h] at hc hc'
  exact hA y t t' ht ht' hy hc hc' hi

end Tabs

end SymPlGH.Record.Direct
