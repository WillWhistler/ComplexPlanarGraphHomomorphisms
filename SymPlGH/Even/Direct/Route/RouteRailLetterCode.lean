module

public import SymPlGH.Even.Direct.Route.RouteKeyGatesLeft
public import SymPlGH.Even.Direct.Route.RouteKeyGatesBank

/-!
# The passages of the dual rails carry the readers of the letters of the route

Lemma 14.24 (the reader squares are applied at each travelling argument, bent for the reverse orientation; the
primary actions: the carriers at the `A` and `B` gates, the currents, pads and field currents by right multiplication
by `Q_s`), Section 13.

Every key of the table has the reader square at the gates of both strands, in both orientations: the carriers
(`routeKeyGateSquare_tag`) and the bank keys (`routeKeyGateSquare_bank`). So the passage of the dual rail of every
shore through every letter of the route, at every right lift, carries the code reader of the letter to the code
reader passed through the rail (`routeTD_rail_letterCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The passages of the dual rails carry the readers of the letters** (Section 13 and Lemma 14.24):
the passage of the dual rail of every shore through every letter at every right lift carries the code reader of the
letter to the code reader passed through the rail. -/
theorem routeTD_rail_letterCode (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (routeTD X R).LetterCode
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
        ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) :=
  routeTD_rail_letterCode_of_bankSquares X R (routeKeyGateSquare_bank X R) sh z ρ

end SymPlGH.Record.Direct
