module

public import SymPlGH.Even.Direct.AnchoredMapAddr
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAnchor

/-!
# Ports moved to a second word program keep the strands and the anchoring at the lifts

See Section 14, read in its labelled frame.

An expression whose ports are moved to ports of a second word program carrying the same words, with tables read
through the moved ports and permutations of the words of its nodes unchanged, carries the same positions at the lifts
(`flowCL_mapAddr`), reads every strand at its carried position exactly when the expression does
(`strandCompatibleCL_mapAddr`), and has anchored turn slots at a lift exactly when the expression has
(`anchoredCL_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section MovedL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP inP' outP' : CExpr R₀.signature → H}
  (X : CompressedExpansion R₀.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  {tabC tabC' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {ws ws' : WordProgram} (f : ℕ × Bool → ℕ × Bool)

/-- **Moving the ports to ports carrying the same words keeps the carried positions at the lifts**, the tables being
read through the moved ports and the permutations of the words of the nodes unchanged. -/
theorem flowCL_mapAddr (htabF : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved ws ws' f →
      tabF' l (f s) (f t) = tabF l s t)
    (hin : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → inP' (g.mapAddr f) = inProgram g)
    (hout : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → outP' (g.mapAddr f) = outP g) :
    ∀ (c : CExpr R₀.signature), c.PortsMoved ws ws' f →
      ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.flowCL hreaders code act inP' outP' X ws' letterCup couponOutL tabF' ρ (c.mapAddr f) y t σ =
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t σ
  | .occ _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _ => rfl
  | .table l s t', hc, ρ, _, τ, σ => by simp only [CExpr.mapAddr, LiftedLetters.flowCL, htabF l s t' hc]
  | .identity _, _, _, _, _, _ => rfl
  | .cup q, hc, _, _, _, _ => by
      have hq : portWordAt ws' (f q) = portWordAt ws q := hc
      simp only [CExpr.mapAddr, LiftedLetters.flowCL]
      rw [hq]
  | .cap _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _ => rfl
  | .comp g h, hc, ρ, y, t, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.flowCL, nVars_mapAddr,
        wordCoords_mapAddr X (turnCoords X letterCup ws) (turnCoords X letterCup ws')
          (fun e he => turnCoords_mapAddr X letterCup e he) g hc.1,
        flowCL_mapAddr htabF hin hout g hc.1, flowCL_mapAddr htabF hin hout h hc.2]
  | .tensor g h, hc, ρ, y, t, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.flowCL, nVars_mapAddr, hin g hc.1, hout h hc.2, inLen_mapAddr g hc.1,
        wordCoords_mapAddr X (turnCoords X letterCup ws) (turnCoords X letterCup ws')
          (fun e he => turnCoords_mapAddr X letterCup e he) g hc.1,
        topCL_mapAddr code act hin hout h hc.2,
        flowCL_mapAddr htabF hin hout g hc.1, flowCL_mapAddr htabF hin hout h hc.2]

/-- **Moving the ports to ports carrying the same words keeps the compatibility of the labels with the strands at the
lifts**, the tables being read through the moved ports and the permutations of the words of the nodes unchanged. -/
theorem strandCompatibleCL_mapAddr (htabC : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved ws ws' f →
      tabC' l (f s) (f t) = tabC l s t)
    (htabF : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved ws ws' f →
      tabF' l (f s) (f t) = tabF l s t)
    (hin : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → inP' (g.mapAddr f) = inProgram g)
    (hout : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → outP' (g.mapAddr f) = outP g) :
    ∀ (c : CExpr R₀.signature), c.PortsMoved ws ws' f →
      ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.StrandCompatibleCL hreaders code act inP' outP' X ws' letterCup couponOutL carries tabC' tabF' ρ (c.mapAddr f)
          y t σ ↔
        T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ
  | .occ _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _ => Iff.rfl
  | .table l s t', hc, ρ, _, τ, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.StrandCompatibleCL, htabC l s t' hc]
  | .identity _, _, _, _, _, _ => Iff.rfl
  | .cup q, hc, _, _, _, _ => by
      have hq : portWordAt ws' (f q) = portWordAt ws q := hc
      simp only [CExpr.mapAddr, LiftedLetters.StrandCompatibleCL]
      rw [hq]
  | .cap q, hc, _, _, _, _ => by
      have hq : portWordAt ws' (f q) = portWordAt ws q := hc
      have ht : turnCoords X letterCup ws' (.cap (f q)) = turnCoords X letterCup ws (.cap q) :=
        turnCoords_mapAddr X letterCup (.cap q) hc
      simp only [CExpr.mapAddr, LiftedLetters.StrandCompatibleCL]
      rw [ht, hq]
  | .select _, _, _, _, _, _ => Iff.rfl
  | .comp g h, hc, ρ, y, t, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.StrandCompatibleCL, occReadNode_mapAddr carries f,
        occReadLeg_mapAddr carries f, nVars_mapAddr, nTurns_mapAddr X letterCup g hc.1,
        flowCL_mapAddr T hreaders code act X letterCup couponOutL f htabF hin hout g hc.1,
        strandCompatibleCL_mapAddr htabC htabF hin hout g hc.1, strandCompatibleCL_mapAddr htabC htabF hin hout h hc.2]
  | .tensor g h, hc, ρ, y, t, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.StrandCompatibleCL, nVars_mapAddr, nTurns_mapAddr X letterCup g hc.1,
        hin g hc.1, hout h hc.2, inLen_mapAddr g hc.1, topCL_mapAddr code act hin hout h hc.2,
        strandCompatibleCL_mapAddr htabC htabF hin hout g hc.1, strandCompatibleCL_mapAddr htabC htabF hin hout h hc.2]

/-- **Moving the ports to ports carrying the same words keeps the anchoring of the turn slots at a lift** (Section 14),
the tables being read through the moved ports and the permutations of the words of the nodes unchanged. -/
theorem anchoredCL_mapAddr (htabC : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved ws ws' f →
      tabC' l (f s) (f t) = tabC l s t)
    (htabF : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved ws ws' f →
      tabF' l (f s) (f t) = tabF l s t)
    (hin : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → inP' (g.mapAddr f) = inProgram g)
    (hout : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → outP' (g.mapAddr f) = outP g)
    (intl : ℕ → Word → Word → List ℕ) (ρ : H) (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) :
    T.AnchoredCL hreaders code act inP' outP' X ws' letterCup couponOutL carries tabC' tabF' intl ρ (c.mapAddr f) ↔
      T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ c := by
  simp only [LiftedLetters.AnchoredCL, wordCoords_mapAddr X (turnCoords X letterCup ws) (turnCoords X letterCup ws')
      (fun e he => turnCoords_mapAddr X letterCup e he) c hc, readsRange_mapAddr f,
    strandCompatibleCL_mapAddr T hreaders code act X letterCup couponOutL carries f htabC htabF hin hout c hc,
    internalIdx_mapAddr X letterCup f intl c hc]

end MovedL

end SymPlGH.Record.Direct
