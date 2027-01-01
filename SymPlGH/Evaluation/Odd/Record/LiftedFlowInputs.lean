module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandCompat

/-!
# The decorated input words of the transport tables at the lifts

Lemma 14.34 (the decorated input words of the transports), read in the
labelled frame of Section 14. `FlowInputsL inp trLabel ρ c y t σ` says that at every transport
node of `c` (label `trLabel`), at its offset among the word nodes, the carried positions at the lifts at its input
(`LiftedLetters.flowCL`) are `inp off`. The recursion mirrors `flowCL`: a composite passes the carried positions of its
first arm to its second at the right lift, a tensor product reads its first arm at the left lift of the output of the
second, on its part of the input moved by the top label of the second at the lifts of that part (`FlowInputs` read at
the lifts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter dualLetter)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount)

/-- **The carried positions at the lifts at the input of every transport node are the given decorated words**
(Lemma 14.34 in the labelled frame of Section 14), the transport node at offset `off` reading `inp off`. -/
def FlowInputsL : H → CExpr R₀.signature → List (Fin d) → List (Fin d) → ℕ → TSel R₀.readerCount → Prop
  | ρ, .comp f g, y, t, off, σ =>
      if occReadNode carries f g then True
      else FlowInputsL ρ f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) off σ ∧
        FlowInputsL ρ g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (off + nWord f)
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f (y.take (nVars f))
            (t.take (nTurns X ws letterCup f)) σ)
  | ρ, .tensor f g, y, t, off, σ =>
      FlowInputsL (permLift (outP g) ρ) f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) off
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
        FlowInputsL ρ g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (off + nWord f) (σ.drop (inLen ws f))
  | _, .table l _ _, _, _, off, σ => l = trLabel → σ = inp off
  | _, _, _, _, _, _ => True

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
