module

public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ

/-!
# A live labelling puts its text in `Z_*`

Lemma 14.34 (the record vanishes off the domain `Z_*`), Lemma 14.34, read in the labelled
frame. A labelling consistent at a lift, reading a tuple `y` at the coordinates of
the variables with a nonzero lifted record, reads at the turn coordinates a turn tuple compatible with `y`, so `y` lies
in `Z_*` at that lift (`zStarCL_of_liftRecord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readsSlots wordCup readCup
  wordCapAt dualLetter)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **A live labelling puts its text in `Z_*`** (Lemma 14.34): a labelling
consistent at the lift `ρ`, reading `y` with a nonzero lifted record, reads at the turn coordinates a turn tuple
compatible with `y` at `ρ`. -/
theorem zStarCL_of_liftRecord
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    {c : CExpr R₀.signature} (ho : CExpr.OccReadS carries c) (hbl : CExpr.SumBlindC X ws carries isStrip sm c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (y : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hne : Expr.readRoot RT.comul RT.root RT.reading
      (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
        (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0) :
    T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y := by
  have hb := wordCoords_lt ws (turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX) c h
  exact ⟨_, List.length_map _, compatible_of_liftRecord I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP ho hbl h ρ
    ℓ _ _ hc hy (agrees_turnTupleG code hr ℓ _ hb) hne⟩

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
