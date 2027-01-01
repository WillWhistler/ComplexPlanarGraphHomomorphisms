module

public import SymPlGH.Even.Direct.Route.RouteRuleTRoute
public import SymPlGH.Even.Direct.Route.RouteTransportVisitPremises
public import SymPlGH.Even.Direct.Route.RouteTransportNodes
public import SymPlGH.Even.Direct.Route.RouteTDLetterLaws
public import SymPlGH.Even.Direct.Route.RouteTransportSourceLines

/-!
# The rule of the transports of the walk at the typed datum of the route

See Lemma 14.36 (at a fixed local node over the bent strip), Lemma 14.37 and Lemma 14.13,
read at the lifts of the route (Lemma 13.25).

The rule of the transports (`routeRuleT`) at the typed datum of the route (`routeRuleT_route`): the states are those of
the bank currents of the route (`RouteCurTD`, `routeM₀`), whose canonical names are themselves (`routeCurTD_canon`);
the transport entries of the table side are transport reads of guarded words of old letters and a bank current
(`routeTableSide_transportTableRead`, `routeTableSide_transport_cur`, `routeTableSide_transport_old`); the letter
transports of the old letters are natural (`routeTD_natural_stateTp`); and the gates, the identities and the banks of
the word subdivisions are read off probe tables covering the local matrices of the gates, the probe rows of the
identities and the probe rows at short inputs (`routeTransportRows_hgateE`, `routeTransportRows_hidE`,
`routeTransportRows_hSB`).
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

attribute [local instance] Classical.propDecidable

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

set_option maxHeartbeats 800000 in
/-- **The rule of the transports of the walk of a text at the typed datum of the route** (Lemmas 14.36 and 14.37;
`routeRuleT` at the states of the bank currents of the route): at every transport node visited by the walk, the
support at a column is the set of the tuples of the domain at which the column is reached at the lift, the last leg of
the input is a slot of the end letter, the direction of the bent strip is a representative, and the read table passes
there, when the probe tables cover the local matrices of the gates (`hcovG`), the probe rows of the identities
(`hcovI`) and the probe rows at short inputs (`hprowB`). -/
theorem routeRuleT_route {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
    {ET : EvenTables (routeML X) (routeML_size_pos X) Λ val} {d : ℕ}
    (code : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms ↪ Fin d) (hr : ∀ a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a ≤ d)
    {couponOut : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).signature.coupons → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms →
      SelWord ((routeTD X 𝐑).datum 𝐟 𝐜) → SelWord ((routeTD X 𝐑).datum 𝐟 𝐜)}
    (I : (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑))
    (Lw : RouteTDLetterLaws X)
    (W : WordLines (routeML X))
    (couponLetters : ∀ k g (su : SelWord ((routeTD X 𝐑).datum 𝐟 𝐜)), su.letters = ((routeTD X 𝐑).datum 𝐟
      𝐜).signature.input k →
      (couponOut k g su).letters = ((routeTD X 𝐑).datum 𝐟 𝐜).signature.output k)
    (hpos : ∀ a, 0 < ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a)
    (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val)
    {Rd : ReadTables Pt ET}
    (LB : LedgerOps Λ)
    (hcovG : ∀ E, (∃ i, (routeGateFam (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X)) i = E) →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2)
        (h : (routeTDatum X).Perms), ∃ a, Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1)
    (hcovI : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : Pt.Entry, Pt.Represents e ((routeMLs X).prow
        (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hprowB : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP Pt.rep ((routeMLs X).prow e ℓ h sv ev c))

    (hreadT : ∀ (x : Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a)) (c' :
      Fin (routeML X).blocks)
      (r : Fin Pt.n), InLines ET.rep ((routeML X).readRow (routeML_size_pos X) [x] rfl c' (Pt.rep r)))
    (hred : SymPlGH.Evaluation.Odd.Record.ReducedFamily (routeLetters X).K.K Pt.rep)
    {readers : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).letters → ℕ}
    {hreaders : ∀ l a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l a) =
      readers a}
    {un : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters → Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).letters}
    {hun : ∀ x, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l a) = a)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((routeTD X 𝐑).datum 𝐟 𝐜).Reg ((routeTD X 𝐑).datum 𝐟 𝐜).Reg
      (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms}
    (hA : TwistLaws ((routeTD X 𝐑).datum 𝐟 𝐜) A act)
    (hact : ∀ g, act 1 g = g)
    (hrL : ∀ a, readers a ≤ d)
    (Asel : SelAlg ((routeTD X 𝐑).datum 𝐟 𝐜))
    {q : ℕ}
    (hq : ((routeTD X 𝐑).datum 𝐟 𝐜).slotWidth ≤ q)
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ t, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).slots t))}
    {Φ : Finset ((routeTD X 𝐑).datum 𝐟 𝐜).sorts}
    {words : List GroupWordNode}
    {op : Fin q → Fin q → Fin q → Fin q}
    {hop : TwistOperation (((routeTD X 𝐑).datum 𝐟 𝐜).sortFrame hq Φ) op}
    {carries : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.coupons → Bool}
    {island : CExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature → Bool}
    {Context : Type}
    (RW : Context → RouteWalkAt (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeTD_laws X 𝐑) (routeDatumAt X 𝐑) A act readers
      hreaders hq code hr hrL (routeML X) τ
      ((routeDatumAt X 𝐑).routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table) Asel Φ words op hop
      (couponOutLOf (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) readers hreaders un hun I couponOut) carries island)
    (hposR : ∀ a, 0 < readers a)
    (hτ : SlotTwist (routeLiftedU (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeDatumAt X 𝐑)) A act readers hreaders τ)
    (hΦall : ∀ x, ((routeTD X 𝐑).datum 𝐟 𝐜).letterSort x ∈ Φ)
    (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLettersL : ∀ ρ k g (tu : TSel readers), tu.letters = ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.input k →
      (couponOutLOf (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) readers hreaders un hun I couponOut ρ k g
        tu).letters =
        ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.output k)
    (hact1 : ∀ t, act t 1 = 1)
    {r : ℕ}
    (hs : Fintype.card (Σ a : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).letters, Fin (readers a)) ≤ r)
    (dl : Fin r) :
    ∀ x (v₁ : RowVisit ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (Equiv.Perm (ClassVariant D DL DR C))
        (RouteTuples (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeTD_laws X 𝐑) (routeDatumAt X 𝐑) hq ((routeDatumAt X
          𝐑).routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table) (RW x).ws (RW x).hE)
        (fun z => ((RW x).AL z).Sel) d) t,
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries island (RW x).root v₁ t →
      ∀ {p p' : ℕ × Bool}, v₁.node = .table (routeTable X 𝐑).transportLabel p p' → ∀ col z,
        v₁.suppAt W (routeLiftedU (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeDatumAt X 𝐑)) readers hreaders (routeMat
          (routeDatumAt X 𝐑) 𝐟 𝐜) A act
            (couponOutLOf (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) readers hreaders un hun I couponOut)
              (routeML_size_pos X) code hr hrL
            ((routeDatumAt X 𝐑).routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table) (RW x).ws (RW x).wp Asel
              (RW x).O (RW x).AL (RW x).D col z ↔
          (RW x).D z ∧ (routeLiftedU (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeDatumAt X 𝐑)).Reached (routeML X) v₁.ρ col ∧
            ∃ (a : Fin (readers (tableEndLetter (routeDatumAt X 𝐑).lo (RW x).ws v₁.node))) (b : Fin Pt.n),
              lastValue hs dl (((RW x).AL z).den (v₁.σ z)) =
                slotLegCode hs ⟨tableEndLetter (routeDatumAt X 𝐑).lo (RW x).ws v₁.node, a⟩ ∧
              routeTransportDirv (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeCur_tr X 𝐑) (routeM₀_mem X) (tablePerm_dual D DL DR C X.fixed X.finite) (routeMLs X) Pt readers
                  hreaders (RW x).ws (RW x).AL
                (RW x).HoutL v₁ col z = b.castSucc ∧
              OkvLast (routeLiftedU (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeDatumAt X 𝐑)) readers hreaders (routeML
                X).blocks Pt.n
                (fun s' col' b' => ∃ μ, Rd.rd s' col' b' = some (some μ))
                (tableEndLetter (routeDatumAt X 𝐑).lo (RW x).ws v₁.node) v₁.ρ col a b :=
  routeRuleT (TD := routeTD X 𝐑) (H := 𝐇) (s := routePerm X) (hTC := routeTypedCouponsOf X 𝐑) (f := 𝐟) (conj := 𝐜)
    (hcs := routeCur_perm X 𝐑) (hct := routeCur_tr X 𝐑) (hm₀ := routeM₀_mem X) (hcanon := routeCurTD_canon X) (mate :=
    tablePerm_dual D DL DR C X.fixed X.finite) (I := I) (hI := hI) (htable := routeTableSide_transportTableRead X)
    (hcurT := routeTableSide_transport_cur X) (Q := fun y : Letter => y.1 ∈ (routeTable X 𝐑).oldLetters) (hQT :=
    routeTableSide_transport_old X) (code := code) (hr := hr) (ML := routeMLs X) (natural := fun x hx M =>
    routeTD_natural_stateTp X 𝐑 (routeTD_rangeSection X 𝐑) (routeTD_laws X 𝐑) (routeM₀_mem X) x hx M) (gateE :=
    routeGateET X LB Pt) (idE := routeIdET X LB Pt) (hgateE := routeTransportRows_hgateE X Pt LB hcovG) (hidE :=
    routeTransportRows_hidE X Pt LB hcovI) (hSB := routeTransportRows_hSB X Pt hprowB) (hF' := Lw.hF') (W := W)
    (couponLetters := couponLetters) (hFcup := Lw.hFcup) (cups := Lw.cups) (caps := Lw.caps) (hletterT := Lw.hletterT)
    (hcupL := Lw.hcupL) (hcount := Lw.hcount) (hf := routeTD_rangeSection X 𝐑) (hc := fun x => (routeLetters
    X).conj_emb x) (hpos := hpos) (hrow := routeML_row X) (Pt := Pt) (Rd := Rd) (hreadT := hreadT) (hred := hred)
    (readers := readers) (hreaders := hreaders) (un := un) (hun := hun) (hunlo := hunlo) (A := A) (act := act) (hA :=
    hA) (hact := hact) (hrL := hrL) (Asel := Asel) (q := q) (hq := hq) (τ := τ) (Φ := Φ) (words := words) (op := op)
    (hop := hop) (carries := carries) (island := island) (Context := Context) (RW := RW) (hposR := hposR) (hτ := hτ)
    (hΦall := hΦall) (hτΦ := hτΦ) (couponLettersL := couponLettersL) (hact1 := hact1) (hcurL := routeML_cur_isLine X)
    (hYL := routeML_transportSource_isLine X) (r := r) (hs := hs) (dl := dl)

end Route

end SymPlGH.Record.Direct
