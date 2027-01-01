module

public import SymPlGH.Even.Direct.Typed.TypedRouteTableLinks
public import SymPlGH.Even.Direct.Route.RouteTablesL

/-!
# The links of the tables of a compiled expression of the route at every lift

Section 13 and Lemma 14.37.

A compiled expression of the route whose table nodes have entries satisfies the links of its tables at every lift
(`tablesOKL_routeEntries`): every entry is untwisted and off the strips, and its typed image has the origins and links
of the route at every right lift (`entryLinks_typedRouteEntry`), the leaves on letters that are not rail letters and
the transports on running currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section RouteTables



variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : ∀ sh, T.L.strand sh ∈ κ.names)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hrail : ∀ x ∈ κ.railLetters, s x = 1)
  (hAσ : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1) (lab : IslandShape → ℕ)
  {clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h))}
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (coreOf : ℕ → Option CoreKind)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)


local notation "routeEntriesX" => C.routeExpansion f conj rail (H.routeCoreTable f conj nodup chartAt
  (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
  (H.clAtOf f conj lab) rail transportLabel stripAt coreOf)

include hI hfT hc hA hB1 hcupN hcapN natural hcs hct hm₀ mate hrail hAσ clU in
/-- **The tables of a compiled expression of the route satisfy their links at every lift** (Sections 13 and 14): when
every table node has an entry, the leaves read no rail letter and the transports read running currents through words
at whose letters the typed letter transports are natural. -/
theorem tablesOKL_routeEntries {d : ℕ} (tNot : ∀ s, transportLabel ∉ T.charts s) (hco : coreOf transportLabel = none)
    (hU : ∀ l u v e', H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e' →
      Expr.Untwisted (routeLifted TD f conj s).σ e')
    (keepsT : TransportKeepsS (typedCouponOut TD f conj hpos) (stateLo TD s) (stateCl TD s cur m₀)
      (stateTp TD H s hTC f conj cur m₀))
    {Q : Letter → Prop}
    (naturalT : ∀ x, Q x → ∀ N, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x N))
    (hreadersC : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) =
      (C.datum f conj).readerCount a)
    {couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel (C.datum f conj).readerCount → TSel (C.datum f conj).readerCount}
    (hcoL : ∀ ρ k g (tu : TSel (C.datum f conj).readerCount), TSel.letters tu = (C.datum f conj).signature.input k →
      typedCouponOut TD f conj hpos (I.coupon ρ k) g ((routeLifted TD f conj s).selWord (C.datum f conj).readerCount
        hreadersC tu (leftLift (routeLifted TD f conj s).σ ((C.datum f conj).signature.input k) ρ)) =
        (routeLifted TD f conj s).selWord (C.datum f conj).readerCount hreadersC (couponOutL ρ k g tu)
          (leftLift (routeLifted TD f conj s).σ ((C.datum f conj).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (C.datum f conj).readerCount),
      TSel.letters tu = (C.datum f conj).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (C.datum f conj).signature.output k)
    (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr (C.datum f conj).signature [] [C.lo a, C.lo (dualLetter a)])
    (c : CExpr (C.datum f conj).signature)
    (hent : ∀ x ∈ CExpr.tableNodesT c, ∃ e, H.routeCoreTable f conj nodup chartAt
      (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt coreOf x.1 (portWordAt ws x.2.1) (portWordAt ws x.2.2) = some e)
    (hZ : ∀ x ∈ CExpr.tableNodesT c, ∀ sh, coreOf x.1 = some (.dl sh) →
      ∀ y ∈ portWordAt ws x.2.2, canonLetter κ.names y ∉ κ.railLetters)
    (hcur : ∀ x ∈ CExpr.tableNodesT c, x.1 = transportLabel → ∀ (Y : Word) (N : ℕ),
      portWordAt ws x.2.1 = Y ++ [(N, false)] → cur N)
    (hQ : ∀ x ∈ CExpr.tableNodesT c, x.1 = transportLabel → ∀ (Y : Word) (N : ℕ),
      portWordAt ws x.2.1 = Y ++ [(N, false)] → ∀ y ∈ Y, Q y) :
    LiftedLetters.TablesOKL routeEntriesX ws letterCup (d := d)
      ((routeLifted TD f conj s).liftTabC I laws hreadersC routeEntriesX ws (fun _ => false)
        (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC))
      ((routeLifted TD f conj s).liftTabF I laws hreadersC routeEntriesX ws couponOutL)
      (routeTabOrig transportLabel coreOf ws) (routeTabSteps transportLabel coreOf ws) c :=
  LiftedLetters.tablesOKL_of_entryLinks (d := d) (routeLifted TD f conj s) I laws hreadersC routeEntriesX ws letterCup
    (fun _ => false)
    (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC) couponOutL (routeTabOrig transportLabel coreOf ws)
    (routeTabSteps transportLabel coreOf ws) hcoL couponLettersL c fun x hx => by
      obtain ⟨e, he⟩ := hent x hx
      exact ⟨rfl, e, he, hU _ _ _ _ he, fun ρ => entryLinks_typedRouteEntry (clU := clU) H hI hpos hfT hc
        (C.datum f conj).readerCount hreadersC rotIn rotOut hA hB1 hcupN hcapN natural nodup line ℓ₀ mate hrail hAσ
        lab chartAt rail transportLabel stripAt coreOf hcs hct hm₀ tNot hco hU keepsT naturalT ws x.1 x.2.1 x.2.2 he
        (hZ x hx) (hcur x hx) (hQ x hx) ρ⟩

end RouteTables

end SymPlGH.Record.Direct
