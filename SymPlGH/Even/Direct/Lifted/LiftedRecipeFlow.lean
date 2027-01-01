module

public import SymPlGH.Even.Direct.Lifted.LiftedFlowAt
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip

/-!
# The flow through a recipe at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

At a right lift `ρ` a recipe carries its source, read word by word at the lifts (`sideDenL`), to its target under the
members of `memOut` (`passFlowL`): a composite through its arms at `ρ`, the target of the first arm being the source of
the second; a tensor product through its second arm at `ρ` and its first arm at the left lift of the output of the
second, its part of the source moved by the top label of the second arm from the left lift of the source of the second
arm (Lemma 14.34); every atom by its own flow at its right lift (`RecipeFlowsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section RecipeFlow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT)

/-- The untyped letters of a list of words in their orientations. -/
def sideLetters (qs : List (ℕ × Bool)) : List (Fin R₀.letters) := (qs.flatMap (portWordAt ws)).map X.letterOf

/-- The side letters of a concatenation are the concatenated side letters. -/
theorem sideLetters_append (qs qs' : List (ℕ × Bool)) :
    sideLetters X ws (qs ++ qs') = sideLetters X ws qs ++ sideLetters X ws qs' := by
  simp [sideLetters, List.flatMap_append]

/-- **The flow of a recipe at a right lift is that of its atoms** (Lemmas 14.34 and 14.37 at the lifts): every atom
carries its source to its target at its right lift, at the text tuple `y` from its variable offset and the turn tuple
read from the oracle `O` at its word-node offset; at every composite the target of the first arm, read at the right
lift, is the source of the second; at every tensor product the output of the second arm has the permutation of its
target words, the turn tuple of the first arm has one label per turn slot, and the move by the top label of the second
arm carries words agreeing with the part of the source of the first arm read before the source of the second arm to
words agreeing with the source of the first arm read at its own right lift. -/
def RecipeFlowsL : H → Recipe → ℕ → ℕ → List AccTerm → Prop
  | ρ, .comp f g, offW, offV, ms =>
      RecipeFlowsL ρ f offW offV ms ∧
        RecipeFlowsL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ∧
        (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW).length =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) ∧
        sideLetters X ws (tgtPorts ra f) = sideLetters X ws (srcPorts ra g) ∧
        sideDenL mr P outP pl segs ρ (tgtPorts ra f) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ev =
          sideDenL mr P outP pl segs ρ (srcPorts ra g) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ev
  | ρ, .tensor f g, offW, offV, ms =>
      RecipeFlowsL (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV
          (armIn NT ws ra cutsAt segs f g offV ms) ∧
        RecipeFlowsL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length) ∧
        (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW).length =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) ∧
        rowPermL outP id (tgtPorts ra g) = outP (recipeC NT ws ra cutsAt g) ∧
        inLen ws (recipeC NT ws ra cutsAt f) = (sideLetters X ws (srcPorts ra f)).length ∧
        (memOut NT ws ra cutsAt segs cw cv f offW offV (armIn NT ws ra cutsAt segs f g offV ms)).length =
          ((tgtPorts ra f).flatMap (portSegsAt segs id)).length ∧
        (sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
          (ms.take (f.segSrc segs ra).length) ev).length = (sideLetters X ws (srcPorts ra f)).length ∧
        ∀ τ : TSel R₀.readerCount, SelAgreeL sm (sideLetters X ws (srcPorts ra f)) τ
            (sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
              (ms.take (f.segSrc segs ra).length) ev) →
          SelAgreeL sm (sideLetters X ws (srcPorts ra f))
            (T.moveSel R₀.readerCount hreaders
              (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
                ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ)
              (permLift (inProgram (recipeC NT ws ra cutsAt f)) (permLift (outP (recipeC NT ws ra cutsAt g)) ρ)) τ)
            (sideDenL mr P outP pl segs (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f)
              (armIn NT ws ra cutsAt segs f g offV ms) ev)
  | ρ, r, offW, offV, ms =>
      FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (recipeC NT ws ra cutsAt r)
        ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)))
        (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) offW)
        (sideLetters X ws (srcPorts ra r)) (sideLetters X ws (tgtPorts ra r))
        (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev)
        (sideDenL mr P outP pl segs ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segs cw cv r offW offV ms) ev)

/-- A composite has the variables of its two factors. -/
theorem nVars_comp_eq {n : ℕ} {S : CouponSignature n} (f g : CExpr S) :
    nVars (CExpr.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

/-- A tensor has the variables of its two factors. -/
theorem nVars_tensor_eq {n : ℕ} {S : CouponSignature n} (f g : CExpr S) :
    nVars (CExpr.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

end RecipeFlow

end SymPlGH.Record.Direct
