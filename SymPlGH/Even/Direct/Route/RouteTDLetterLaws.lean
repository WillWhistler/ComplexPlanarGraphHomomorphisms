module

public import SymPlGH.Even.Direct.Route.RouteTransportNodes
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Evaluation.Odd.Record.LetterTurnLines
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The laws of the cups and caps of the letters of the typed datum of the route

Section 14 and Lemmas 14.23 and 14.32, read at the lifts of the route (Lemma 14.24).

The laws of the read caps and cups of the letters of the typed datum of the route and of its Morita lines, as one
proposition (`RouteTDLetterLaws`): the read caps and cups are forced, the genuine cups and caps are represented by the
identity pairings, the read cap of a letter vanishes off the diagonal, the genuine cup of the dual of a line letter is a
line expression, and a line letter and its dual have the same readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)

set_option maxHeartbeats 300000 in
/-- **The laws of the cups and caps of the letters of the typed datum of the route** (Section 14 and
Lemmas 14.23 and 14.32): the read caps and cups of the letters are forced, the genuine cups and caps
are the identity pairings, the read
cap of a letter vanishes off the diagonal, the genuine cup of the dual of a line letter is a line expression, and a line
letter and its dual have the same readers. -/
structure RouteTDLetterLaws : Prop where
  hF' : ∀ a, Forced ((routeTD X 𝐑).datum 𝐟 𝐜) (routeTD_laws X 𝐑)
    (letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜))
      a)
  hFcup : ∀ a, Forced ((routeTD X 𝐑).datum 𝐟 𝐜) (routeTD_laws X 𝐑)
    (letterCupOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜))
      a)
  cups : ∀ a, MapRep ((routeTD X 𝐑).datum 𝐟 𝐜).letterDim ((routeTD X 𝐑).datum 𝐟 𝐜).signatureMat
    (letterCupOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a)
      (cupRep 1)
  caps : ∀ a, MapRep ((routeTD X 𝐑).datum 𝐟 𝐜).letterDim ((routeTD X 𝐑).datum 𝐟 𝐜).signatureMat
    (letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a)
      (capRep 1)
  hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT (routeTD_laws X 𝐑) (routeTD X 𝐑).lo
    (letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)))
      hF' [a] p = 0
  hcupL : ∀ a : Letter, (routeML X).isLine ((routeTD X 𝐑).lo a) →
    LineExpr (routeML X) (letterCupOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (dualLetter a))
  hcount : ∀ a : Letter, (routeML X).isLine ((routeTD X 𝐑).lo a) →
    ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount ((routeTD X 𝐑).lo (dualLetter a)) = ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount
      ((routeTD X 𝐑).lo a)

end Route

end SymPlGH.Record.Direct
