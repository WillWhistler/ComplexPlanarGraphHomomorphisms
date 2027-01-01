module

public import SymPlGH.Even.Direct.Lifted.LiftedReadTrees

/-!
# The carried positions of a recipe at the lifts

Lemma 14.34, read at the lifts.

At a right lift `ρ` the readers of a recipe carry the positions of the letters of its words, every word read from its
own left lift (`passCarriedLL`): an atom reads its words at the right lift of the atom, a composite its arms at `ρ`, a
tensor product its first arm at the left lift of the output of its second arm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section CarriedL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)

/-- **The carried positions of a recipe but the returns of its circles at a right lift, with the lifts of their
letters**: an occurrence reads its source and target from the lifts of their words at the right lift of the occurrence,
a table of list `1` the readers of its read inputs and fresh outputs alike, a cap the letters of its cuts in the word
half; a composite its arms at the right lift, a tensor product its first arm at the left lift of the output of the
second. -/
def passCarriedLL : H → Recipe → ℕ → ℕ → List AccTerm → List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × mr.Lift)
  | ρ, .coupon l s t, offW, offV, ms =>
      if NT.listOne l then
        (match inReadOf NT ws l (ra s) (ra t) with
          | some _ => mr.freshCarriedL P (pl ρ (ra s, false)) offV (segs (ra s)) ms (segInFresh NT segs l (ra s) (ra t))
          | none => []) ++
        mr.freshCarriedL P (pl ρ (ra t, false)) (offV + inVars NT ws l (ra s) (ra t)) (segs (ra t))
          (cw (offW + inWords NT ws l (ra s) (ra t))) (segFresh NT segs l (ra s) (ra t))
      else match NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | some k => mr.carriedAtL P (pl ρ (ra s, false)) offV (segs (ra s)) ms ++
            match decoderLeg NT ws l (ra t) k with
            | some _ => mr.carriedAtL P (pl ρ (ra t, false)) (offV + (R₀.signature.input k).length + 1)
                (segs (ra t)).dropLast (cv offV)
            | none => mr.carriedAtL P (pl ρ (ra t, false)) (offV + (R₀.signature.input k).length + 1) (segs (ra t))
                (cv offV)
        | none => []
  | _, .identity _, _, _, _ => []
  | _, .cup _, _, _, _ => []
  | ρ, .cap w, _, offV, ms => (cutsAt w).zipIdx.map fun ci =>
      (((ms.drop (segs (ra w)).length).getD ci.1.1 .one,
        (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
        offV + ci.2),
        mr.after (pl ρ (ra w, false)) (((segDecoWord P ((segs (ra w)).take ci.1.1)).map Prod.fst).map mr.lo))
  | ρ, .comp f g, offW, offV, ms =>
      passCarriedLL ρ f offW offV ms ++
        passCarriedLL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      passCarriedLL (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV
          (armIn NT ws ra cutsAt segs f g offV ms) ++
        passCarriedLL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

end CarriedL

end SymPlGH.Record.Direct
