module

public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteRailLetterCode
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.Route.RouteTypedCopy
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips

/-!
# The data of the island cores of the route and the hypotheses of their native facts

Lemmas 14.24, 14.34 and 14.37.

The native facts of the visits of an island core (`RouteIslandC.routeCoreNative_islandZ_mapSig`) take, beside the data
of the island cores, the coupon image of the typed coupons, the mate law of the twists, the entries of the two data in
the field of the route with its conjugation, the strip gates as the gates of the data, the leg ports of the two shores,
the strands among the names and of permutation one, the gate data and the code readers of the passages of the dual
rails, their entries, and the dimensions of the datum letters of the names. At the data of the island cores of the
route (`routeIslandC`) each of these holds: the good letters are the old letters (`routeIslandC_good`), the gates are
the strip gates (`routeIslandC_gate`), and the others are facts of the route (`routeZ_hI`, `routeZ_hc`, `routeZ_hne`,
`routeZ_hA`, `routeZ_hrail`, `routeZ_data`, `routeZ_hcode`, `routeZ_rotTable`, `routeZ_hdim`; the mate law
`tablePerm_dual`, the entries `routeTD_rangeSection` and `routeDatum_rangeSection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (R : RouteTyping)

/-- **The coupon image of the typed coupons of the route reads the typed coupons** (the hypothesis `hI`). -/
theorem routeZ_hI :
    (routeCouponImage (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
        (routeTypedCouponsOf X R) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X R)
        (routeTD_rangeSection X R) (RingHom.id (routeLetters X).K.K) (fun _ => rfl)).coupon =
      routeTypedCoupon (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
        (routeTypedCouponsOf X R) :=
  rfl

/-- **The conjugation of the field of the route is the complex conjugation** under its complex embedding (the
hypothesis `hc`). -/
theorem routeZ_hc : ∀ x, (routeLetters X).K.complexEmbedding (starRingEnd (routeLetters X).K.K x) =
    starRingEnd ℂ ((routeLetters X).K.complexEmbedding x) :=
  fun x => (routeLetters X).star_emb x

/-- **The strands of the two shores of the route are names** (the hypothesis `hA`). -/
theorem routeZ_hA : ∀ sh, (routeTable X R).L.strand sh ∈ (routeKeyData X R).names :=
  fun sh => (routeStrand_names X R sh).1

/-- **The rails of the route have permutation one** (the hypothesis `hrail`). -/
theorem routeZ_hrail : ∀ sh, tablePerm D DL DR C X.fixed X.finite ((routeTable X R).L.strand sh, true) = 1 :=
  fun sh => tablePerm_of_not_old X (routeStrand_names X R sh).2 true

/-- **The leg ports of the two shores of the route differ** (the hypothesis `hne`). -/
theorem routeZ_hne :
    legW (routeDatumAt X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeTable X R)
        false ≠
      legW (routeDatumAt X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeTable X R)
        true :=
  legW_ne (routeStrands_ne X R) (routeZ_hA X R)

/-- **The passages of the dual rails of the route have gate data** (the hypothesis `data`). -/
theorem routeZ_data : ∀ sh z ρ t,
    (routeTD X R).SwapGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ))
      ((routeDatumAt X R).couponTable (routeRotIdx X R sh z)) :=
  fun sh z ρ t => routeTD_rotSwapGateData X R sh z ρ t

/-- **The passages of the dual rails of the route carry the code readers of the letters** (the hypothesis
`hcode`). -/
theorem routeZ_hcode : ∀ sh z (ρ : Equiv.Perm (ClassVariant D DL DR C)),
    (routeTD X R).LetterCode
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
        ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) :=
  fun sh z ρ => routeTD_rail_letterCode X R sh z ρ

/-- **The passages of the dual rails of the route have the entries of the table** (the hypothesis `rotTable`). -/
theorem routeZ_rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ (routeKeyData X R).names → ∀ o i,
    (routeDatumAt X R).couponTable (routeRotIdx X R sh z) o i = rotRailEntry (routeTable X R) sh z o i :=
  fun sh z hz o i => routeRotTable X R sh z hz o i

/-- **The datum letters of the names of the route have the dimensions of their names** (the hypothesis `hdim`). -/
theorem routeZ_hdim : ∀ a : Letter, a.1 ∈ (routeKeyData X R).names →
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letterDim
      (loD (routeDatumAt X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) a) =
        (routeTable X R).alphabet.dim a.1 :=
  fun _ ha => (routeDatumAt X R).letterDim_lo ha

end Route

end SymPlGH.Record.Direct
