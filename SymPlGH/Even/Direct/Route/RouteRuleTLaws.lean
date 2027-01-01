module

public import SymPlGH.Even.Direct.Route.RouteTurnDiag
public import SymPlGH.Even.Direct.Route.RouteBentDeco
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Evaluation.Odd.Record.LetterTurnLines
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The cups, caps and lines of the letters of the typed datum of the route

Theorem 14.1 (the genuine cups and caps are the identity pairings), Section 14 (Section 14:
a genuine cup intertwines `Θ_i` with its mate, Section 14), Lemma 13.23 (Section 13: after the selection of
positions every letter is a partial Morita line).

At the typed datum of the route and its Morita lines (`routeML`):

* the genuine cups and caps of the letters are represented by the identity pairings (`routeTD_cups`, `routeTD_caps`);
* the read cap of a letter vanishes off the diagonal (`routeTD_readCapT_letter`);
* the genuine cup of the dual of a line letter is a line expression (`routeTD_lineExpr_cupDual`), and a letter and its
  dual have the same readers (`routeTD_readerCount_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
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

/-- **The genuine cups of the letters of the typed datum of the route are the identity pairings** (Theorem 14.1). -/
theorem routeTD_cups : ∀ a, MapRep ((routeTD X 𝐑).datum 𝐟 𝐜).letterDim ((routeTD X 𝐑).datum 𝐟 𝐜).signatureMat
    (letterCupOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a)
      (cupRep 1) :=
  fun a => mapRep_letterCupOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo
    ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((routeTD X 𝐑).cupsGenuine (routeTD_rangeSection X 𝐑)) a

/-- **The genuine caps of the letters of the typed datum of the route are the identity pairings** (Theorem 14.1). -/
theorem routeTD_caps : ∀ a, MapRep ((routeTD X 𝐑).datum 𝐟 𝐜).letterDim ((routeTD X 𝐑).datum 𝐟 𝐜).signatureMat
    (letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a)
      (capRep 1) :=
  fun a => mapRep_letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo
    ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((routeTD X 𝐑).capsGenuine (routeTD_rangeSection X 𝐑)) a

set_option maxHeartbeats 240000 in
/-- **The read cap of a letter of the typed datum of the route vanishes off the diagonal** (Section 14): read
at two different positions, the transported readers of the cap word kill the genuine cap. -/
theorem routeTD_readCapT_letter (hF' : ∀ a, Forced ((routeTD X 𝐑).datum 𝐟 𝐜) (routeTD_laws X 𝐑)
      (letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜))
        a)) :
    ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT (routeTD_laws X 𝐑) (routeTD X 𝐑).lo
      (letterCapOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)))
        hF' [a] p = 0 :=
  fun a p hp => (routeTD X 𝐑).readCapT_letter_route (routeTD_rangeSection X 𝐑) (routeLetters X).conj_emb
    (routeTD_laws X 𝐑) a p hp

set_option maxHeartbeats 460000 in
/-- **The genuine cup of the dual of a line letter of the typed datum of the route is a line expression**
(Lemma 13.23): the lines of the typed datum are closed under the dual. -/
theorem routeTD_lineExpr_cupDual : ∀ a : Letter, (routeML X).isLine ((routeTD X 𝐑).lo a) →
    LineExpr (routeML X) (letterCupOf (R := (routeTD X 𝐑).datum 𝐟 𝐜) (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (dualLetter a)) :=
  fun a ha => (lineExpr_letterCupOf_of_dual (M := routeML X) (routeTD X 𝐑).lo
    ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (fun b hb => routeTD_isLine_dual_of (routeML X) (routeML_isLine X) b hb) a ha).2

/-- **A letter of the typed datum of the route and its dual have the same readers**: they have the same sort. -/
theorem routeTD_readerCount_dual : ∀ a : Letter, (routeML X).isLine ((routeTD X 𝐑).lo a) →
    ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount ((routeTD X 𝐑).lo (dualLetter a)) = ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount
      ((routeTD X 𝐑).lo a) :=
  fun a _ => congrArg ((routeTD X 𝐑).datum 𝐟 𝐜).slots (letterSort_lo_dual (routeTD X 𝐑) 𝐟 𝐜 a)

end Route

end SymPlGH.Record.Direct
