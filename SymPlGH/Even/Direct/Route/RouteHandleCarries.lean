module

public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteTypedCopy
public import SymPlGH.Even.Direct.Route.RouteMoritaLines

/-!
# The carrying coupons of the typed datum of the route at the letters of the word handle

Lemmas 14.24 and 14.37.

The lines of the route are the typed letters of the old letters (`routeTD_isLine_iff`), and the rails are no old
letters (`routeStrand_names`): a line letter is no summed letter (`routeTD_line_typedSm`). So the genuine cups of the
line letters carry no position (`routeTD_cup_noCarry`, from `typedCarries_cup`), and the genuine caps carry positions
(`typedCarries_cap`): the hypotheses on the carrying coupons of the word handle at the typed datum of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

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
/-- The typed core of the route. -/
local notation "𝐓𝐃" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The permutations of the letters of the route. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The typed coupons of the route. -/
local notation "𝐡𝐓𝐂" => routeTypedCouponsOf X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)

/-- **A line letter of the typed datum of the route is no summed letter** (Lemma 14.37): its untyped letter is an
old letter, and the rails are no old letters. -/
theorem routeTD_line_typedSm (b : Fin ((𝐓𝐃).datum 𝐟 𝐜).letters) (hb : (routeML X).isLine b) :
    typedSm (𝛋) (ClassVariant D DL DR C) b = false := by
  rw [routeML_isLine] at hb
  have hold := (routeTD_isLine_iff X (routeTyping X) b).mp hb
  unfold typedSm
  rw [decide_eq_false_iff_not]
  intro hr
  have hs : ∃ sh, (untypedOfTyped (V := ClassVariant D DL DR C) (κ := 𝛋) b).1 =
      (routeTable X (routeTyping X)).L.strand sh := by
    rcases (mem_routeRailLetters X (routeTyping X)).mp hr with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  obtain ⟨sh, e⟩ := hs
  exact (routeStrand_names X (routeTyping X) sh).2 (e ▸ hold)

/-- **The genuine cups of the line letters of the typed datum of the route carry no position.** -/
theorem routeTD_cup_noCarry (b : Fin ((𝐓𝐃).datum 𝐟 𝐜).letters) (hb : (routeML X).isLine b) :
    typedCarries (𝐓𝐃) 𝐟 𝐜 (𝐇) (𝐡𝐓𝐂) (datumCup ((𝐓𝐃).datum 𝐟 𝐜) b) = false := by
  rw [typedCarries_cup]
  exact routeTD_line_typedSm X b hb

/-- **The genuine caps of the typed datum of the route carry positions.** -/
theorem routeTD_cap_carry (b : Fin ((𝐓𝐃).datum 𝐟 𝐜).letters) :
    typedCarries (𝐓𝐃) 𝐟 𝐜 (𝐇) (𝐡𝐓𝐂) (datumCap ((𝐓𝐃).datum 𝐟 𝐜) b) = true :=
  typedCarries_cap _ _ _ _ _ b

end Route

end SymPlGH.Record.Direct
